import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s39635 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 130852286480398) (lf 57349)) (node (lf 15772016811) (lf 1080971125838446656) (lf 9003056024455457079316) (lf 15772016811)) (node (lf 1495254455082893324) (lf 9298113863140357341214) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 8855486620552901755048) (lf 112162266251316) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9887797121270128132100) (lf 3285391) (lf 1130537657895387172) (lf 9887797121270128132100)) (node (lf 16308953267) (lf 16913031292) (lf 1153049061109858372) (lf 16308953267)) (node (lf 9003002018649834406036) (lf 918826688195428392) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144046262788374758) (lf 9371864829330008408128) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 963870386419851398) (lf 774708756708950046) (lf 1044943975603830854) (lf 963870386419851398)) (node (lf 1400987) (lf 7379517370382741323804) (lf 1400987) (lf 1400987)) (node (lf 1728667) (lf 864785691690139692) (lf 1728667) (lf 1728667)) (node (lf 140204310323415) (lf 1135024762163740750) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 125906229469349) (lf 1008900880973791267) (lf 140747554865160) (lf 125906229469349)) (node (lf 97926681115943859833552900) (lf 7527046288075924013086) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 9298023799943902789678) (lf 1925315) (lf 1925315)) (node (lf 3227907) (lf 107756703145992) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3293511) (lf 1044920335634071572) (lf 1204363)) (node (lf 129753983303844) (lf 112163272900684) (lf 1153040261929697302) (lf 129753983303844)) (node (lf 12322920480632667160590) (lf 9372080983420424912926) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 68726792478797) (lf 123157382692916) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12013707411) (lf 3219847) (lf 1071947981182058534) (lf 12013707411)) (node (lf 1098981675319574692) (lf 9371657643955939688476) (lf 8707908156658962727000) (lf 1098981675319574692)) (node (lf 135804250415315) (lf 8855401018067335692328) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303419363565) (lf 138551351017536) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 221195) (lf 963877533244899358) (lf 1130533263338471512) (lf 221195)) (node (lf 12685058221) (lf 9371810766343270563868) (lf 12685058221) (lf 12685058221)) (node (lf 6510338127) (lf 9371864818334892130348) (lf 6510338127) (lf 6510338127)) (node (lf 2056427) (lf 9371954912317672259668) (lf 2056427) (lf 2056427))) (node (node (lf 96218610196615) (lf 900815587818102830) (lf 972885277557686280) (lf 96218610196615)) (node (lf 98531217821735768226848834) (lf 8264925058224903012382) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6778560549) (lf 1135002771931119662) (lf 6778560549) (lf 6778560549)) (node (lf 3178765) (lf 138005084798984) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 882787994900324374) (lf 11074183301)) (node (lf 91277957943850287122169870) (lf 131954482479182) (lf 1044926379994775590) (lf 91277957943850287122169870)) (node (lf 14430150867) (lf 6715398561528040243240) (lf 14430150867) (lf 14430150867)) (node (lf 139104396091621) (lf 900819986267308086) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136283283) (lf 107214597963811) (lf 129752774836272) (lf 117110136283283)) (node (lf 1107989974220161174) (lf 6641602571436743295004) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002144061472918) (lf 7527055302971760164908) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880275) (lf 9298239987019668127816) (lf 16577880275) (lf 16577880275))) (node (node (lf 10551960982613777399822) (lf 900812295390167080) (lf 1108013062084804712) (lf 10551960982613777399822)) (node (lf 12953575607) (lf 1144000075715428380) (lf 12953575607) (lf 12953575607)) (node (lf 193520556818520) (lf 123156845821996) (lf 193520556818520) (lf 193520556818520)) (node (lf 69826975227999) (lf 138553498501216) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 2751782949) (lf 900827139937992756) (lf 1108015258624950280) (lf 2751782949)) (node (lf 40136939708425) (lf 7084369466302363254814) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 9372026949020989390894) (lf 7986864231) (lf 7986864231)) (node (lf 3408159) (lf 16844718092) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 747687708499165220) (lf 11208417415)) (node (lf 62126769446957) (lf 1144031966183538774) (lf 1062968266563715120) (lf 62126769446957)) (node (lf 12544308436063486509076) (lf 9371756729744811786280) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 69826572574799) (lf 8855401025763917086774) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5838725143) (lf 918841536836894748) (lf 1044942876092203076) (lf 5838725143)) (node (lf 516139) (lf 783712102304301084) (lf 516139) (lf 516139)) (node (lf 123159866687688) (lf 8264952087519248678956) (lf 123159866687688) (lf 123159866687688)) (node (lf 1135041812513849524) (lf 123158993305676) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 319523) (lf 783720896249823267) (lf 1108016360619688046) (lf 319523)) (node (lf 565315) (lf 9372080982320913285148) (lf 565315) (lf 565315)) (node (lf 827459) (lf 9297969756748374245422) (lf 827459) (lf 827459)) (node (lf 141304359002305) (lf 138005084799003) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 7046832169) (lf 900827140072210486) (lf 118753161773070) (lf 7046832169)) (node (lf 14564270277) (lf 8855337962174994251806) (lf 14564270277) (lf 14564270277)) (node (lf 1908841) (lf 864790089736650804) (lf 1908841) (lf 1908841)) (node (lf 3457325) (lf 17181925388) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548871) (lf 3506497) (lf 17181925390) (lf 548871)) (node (lf 59926672416805) (lf 1135014321366990912) (lf 738672805482364950) (lf 59926672416805)) (node (lf 14832738501) (lf 117658348077086) (lf 14832738501) (lf 14832738501)) (node (lf 7449976939) (lf 1008905279020580916) (lf 7449976939) (lf 7449976939))) (node (node (lf 43432789794823) (lf 3482023) (lf 91269867372582) (lf 43432789794823)) (node (lf 64324987412517) (lf 6198817663272125448220) (lf 1153052359644790852) (lf 64324987412517)) (node (lf 1761367) (lf 9371864816135868874792) (lf 1761367) (lf 1761367)) (node (lf 1144046262788341934) (lf 1135012667535769664) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 188425) (lf 878300893987373086) (lf 1071965573368102982) (lf 188425)) (node (lf 4362575925) (lf 8264961085922410414108) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 8855301941074556616748) (lf 15101305045) (lf 15101305045)) (node (lf 1144050111280365782) (lf 1135030259721961550) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 125906229436549) (lf 11543085091) (lf 1062939679260966920) (lf 125906229436549)) (node (lf 117111747289221) (lf 8855211861385427648542) (lf 117111747289221) (lf 117111747289221)) (node (lf 1597603) (lf 7822320302841473335342) (lf 1597603) (lf 1597603)) (node (lf 3350935) (lf 108862053597192) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 1071941933398343700) (lf 7158066364012550996100)) (node (lf 1433647) (lf 1008918477656555596) (lf 891802890870849572) (lf 1433647)) (node (lf 1679561) (lf 7084324435803647606824) (lf 1679561) (lf 1679561)) (node (lf 62129722466349) (lf 9298239976024551850036) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 1107976778201088038) (lf 7748434236364146507923)) (node (lf 1098981675319459988) (lf 6715371533333206204444) (lf 9076861052532334362712) (lf 1098981675319459988)) (node (lf 122610110881943) (lf 123156577386536) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248952559) (lf 112163608428616) (lf 17248952559) (lf 17248952559))) (node (node (lf 1269899) (lf 10603749406) (lf 1108004265991782488) (lf 1269899)) (node (lf 16980091053) (lf 918820091125661724) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 1080958476085739564) (lf 8523604055) (lf 8523604055)) (node (lf 1711436586065756220) (lf 138552693194836) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 127004935774343) (lf 954858784151855150) (lf 140750642249736) (lf 127004935774343)) (node (lf 98531217821735768159698950) (lf 9371729702649489375262) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241445) (lf 116559910174766) (lf 15638241445) (lf 15638241445)) (node (lf 3211535) (lf 17181925384) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3391835) (lf 1130512368188047382) (lf 1105927)) (node (lf 1071961176664260774) (lf 139646433083459) (lf 9002983976757023670310) (lf 1071961176664260774)) (node (lf 14430134419) (lf 7822203205952626606120) (lf 14430134419) (lf 14430134419)) (node (lf 132507057627309) (lf 8265060179407863906358) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136283269) (lf 878288799225069596) (lf 134150821412912) (lf 117110136283269)) (node (lf 450613) (lf 774704903049543708) (lf 450613) (lf 450613)) (node (lf 5973401685) (lf 8264925065921484406828) (lf 5973401685) (lf 5973401685)) (node (lf 68727329169461) (lf 1008918473160114252) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 999903581552459926) (lf 1008898681950502947) (lf 1071986464089030764) (lf 999903581552459926)) (node (lf 12819292319) (lf 8855401011470265925660) (lf 12819292319) (lf 12819292319)) (node (lf 23623114840) (lf 9298239971626505338924) (lf 23623114840) (lf 23623114840)) (node (lf 14093884496544365527102) (lf 139654083887216) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 26940786663433) (lf 98961281540148) (lf 17180262412) (lf 26940786663433)) (node (lf 57730333745221) (lf 7896026205547059920926) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 7084369478396991160372) (lf 7986798631) (lf 7986798631)) (node (lf 3522847) (lf 118757658394636) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4899282953) (lf 3309923) (lf 1130511269615927332) (lf 4899282953)) (node (lf 11216124826914795126824) (lf 15033172035) (lf 1108015258624950320) (lf 11216124826914795126824)) (node (lf 117112149942421) (lf 9371765736944066543656) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826438324271) (lf 123157516910646) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 47832447049751) (lf 954870333855924252) (lf 1071964473856475204) (lf 47832447049751)) (node (lf 1564861) (lf 95667980976156) (lf 1564861) (lf 1564861)) (node (lf 12765696389844098957338) (lf 9371756731943835041836) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 2023543) (lf 9298239989218691383372) (lf 2023543) (lf 2023543))) (node (node (lf 1368227) (lf 810742495423397932) (lf 1108019659154571380) (lf 1368227)) (node (lf 1614019) (lf 7379454321087469649950) (lf 1614019) (lf 1614019)) (node (lf 942147) (lf 8264961095818015064110) (lf 942147) (lf 942147)) (node (lf 141304224686305) (lf 10401988616) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 11342758052) (lf 12214255651) (lf 1044953867785797646) (lf 11342758052)) (node (lf 1044953874296258756) (lf 8855355976573503766558) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282160193960349040680) (lf 105565196386356) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211569) (lf 91269867290638) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 85222083657748) (lf 1138821)) (node (lf 90673421184014633310388236) (lf 963880284506996808) (lf 1062931982679670806) (lf 90673421184014633310388236)) (node (lf 1062970472097464516) (lf 123155906297886) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726091) (lf 1144013269854961716) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961593097067773902854) (lf 3277173) (lf 891803996086911014) (lf 9961593097067773902854)) (node (lf 7852171285) (lf 7084261378811794538524) (lf 1153040265150922822) (lf 7852171285)) (node (lf 65426781003847) (lf 1080956277062484008) (lf 65426781003847) (lf 65426781003847)) (node (lf 62129856946225) (lf 9298113881832055013440) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5972860937) (lf 878307491057238046) (lf 1107994370387132486) (lf 5972860937)) (node (lf 4094074909) (lf 7379562406379015110684) (lf 4094074909) (lf 4094074909)) (node (lf 16980353237) (lf 900814488709169196) (lf 16980353237) (lf 16980353237)) (node (lf 1144050110474928310) (lf 1144046255204073550) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 8412526040113556504708) (lf 1144021519279570988) (lf 1044926379994693640) (lf 8412526040113556504708)) (node (lf 7822338331541218279556) (lf 6641611579735509680158) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 109962840309806) (lf 7852597349) (lf 7852597349)) (node (lf 3514795) (lf 138003205521416) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 3408207) (lf 1130538756333289492) (lf 2483101701)) (node (lf 61026184060967) (lf 13691805772) (lf 8707745998485074772004) (lf 61026184060967)) (node (lf 1974473) (lf 7822194198753371848744) (lf 1974473) (lf 1974473)) (node (lf 68726792233005) (lf 9372080995515052818484) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1946329093) (lf 3359103) (lf 107762541953072) (lf 1946329093)) (node (lf 7986405399) (lf 756690504540028956) (lf 9076861061328427384936) (lf 7986405399)) (node (lf 135804116164807) (lf 9298239969427482083368) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248952553) (lf 8855392028460266979400) (lf 17248952553) (lf 17248952553))) (node (node (lf 1279055281468424204) (lf 774711505823563816) (lf 140751984877656) (lf 1279055281468424204)) (node (lf 4362592303) (lf 9298077833243826683932) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 8265096202707324796972) (lf 8523603999) (lf 8523603999)) (node (lf 141304224719037) (lf 131955757547606) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 127005875298439) (lf 1080971124630487086) (lf 140750776483848) (lf 127005875298439)) (node (lf 1035945575462789314) (lf 810734799580200990) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 117659421818926) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 137998641561612) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3539291) (lf 1062934734277804054) (lf 4764803079)) (node (lf 1071961176664260774) (lf 14227767363) (lf 891820483057057840) (lf 1071961176664260774)) (node (lf 64327135158293) (lf 95668786282536) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104127393965) (lf 1080963973643878454) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 954862087049461892) (lf 783712100156727324) (lf 17181138992) (lf 954862087049461892)) (node (lf 4362510377) (lf 94568469331996) (lf 4362510377) (lf 4362510377)) (node (lf 6510288981) (lf 9371729710346070769708) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576181) (lf 1144026463994495052) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1581215) (lf 11274616867) (lf 1108015258624950299) (lf 1581215)) (node (lf 17114325151) (lf 8855446047466539712540) (lf 17114325151) (lf 17114325151)) (node (lf 141302345474265) (lf 9372080991117006307372) (lf 141302345474265) (lf 141302345474265)) (node (lf 140204310388959) (lf 10402881548) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 57727112241161) (lf 963869282075574307) (lf 140753326931980) (lf 57727112241161)) (node (lf 12101460469257547055112) (lf 9297978755151535980574) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15638257863) (lf 7822239241346715402292) (lf 15638257863) (lf 15638257863)) (node (lf 3309861) (lf 129752774836236) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13624500363) (lf 3228009) (lf 1130522264732368932) (lf 13624500363)) (node (lf 1466419) (lf 16107044931) (lf 8560181070686570725444) (lf 1466419)) (node (lf 134704738771141) (lf 900812289685913640) (lf 134704738771141) (lf 134704738771141)) (node (lf 110620845065368920025317422) (lf 138550679928886) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 100615985488007) (lf 1080971123422527516) (lf 1107993270875504708) (lf 100615985488007)) (node (lf 2056381) (lf 7084360458003596869660) (lf 2056381) (lf 2056381)) (node (lf 2056413) (lf 7896026213243641315372) (lf 2056413) (lf 2056413)) (node (lf 69826975162423) (lf 9372081008709192351820) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 29140078370853) (lf 918828887084204067) (lf 140754334695542) (lf 29140078370853)) (node (lf 1613893) (lf 8855193846986918133790) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 9371765740242601426990) (lf 1990885) (lf 1990885)) (node (lf 1157564759124213952) (lf 85222217662472) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 15570641062) (lf 1135014320695902262) (lf 140753461166094) (lf 15570641062)) (node (lf 15772262603) (lf 963857187447881758) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960214593576) (lf 7896107282434980642868) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3277107) (lf 107762541953038) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 891797948303196180) (lf 1138823)) (node (lf 130303739125925) (lf 13423370312) (lf 7969885235038023893014) (lf 130303739125925)) (node (lf 52232104501263) (lf 9298239963929923944478) (lf 52232104501263) (lf 52232104501263)) (node (lf 15772246187) (lf 117659824472116) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570207763) (lf 3277175) (lf 1044926383417786406) (lf 5570207763)) (node (lf 134702322573461) (lf 8264852999531353325596) (lf 9003074066341757288518) (lf 134702322573461)) (node (lf 103366625961301253300994070) (lf 8855392010868080934952) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1657386792662171696) (lf 9371909865326282195008) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1269787) (lf 918841536971112478) (lf 140754334302278) (lf 1269787)) (node (lf 8389107741) (lf 7896071240443822080028) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 7822338316140471222316) (lf 16980353181) (lf 16980353181)) (node (lf 1040507) (lf 8855401042256591503444) (lf 1040507) (lf 1040507))) (node (node (lf 88859811084653856798556166) (lf 878301994572759086) (lf 118753161773064) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 7527055295275178770462) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 963865983540903982) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 138004547862536) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3293523) (lf 747682760361295894) (lf 4630618117)) (node (lf 61026049810447) (lf 116561319460942) (lf 1153040262869221412) (lf 61026049810447)) (node (lf 5839167571) (lf 94569274638376) (lf 5839167571) (lf 5839167571)) (node (lf 132507057873069) (lf 8265006136212335362102) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 29139004465157) (lf 3473791) (lf 118757658394672) (lf 29139004465157)) (node (lf 100617327796375) (lf 92369446043676) (lf 1153052362329145452) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 6641611587432091074604) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852679251) (lf 9298122893429356281928) (lf 7852679251) (lf 7852679251))) (node (node (lf 990895282651873428) (lf 783718698635870248) (lf 1071984265065775208) (lf 990895282651873428)) (node (lf 8523341879) (lf 1008892084881047580) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 8855401020266358947884) (lf 14967038111) (lf 14967038111)) (node (lf 9445872513900345000124) (lf 139652339056726) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8486322021408760414342) (lf 1135014320159031342) (lf 1062977062656868360) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 8855247890182446678046) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944167) (lf 123156980039726) (lf 7449944167) (lf 7449944167)) (node (lf 3473693) (lf 137999715434508) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617434119) (lf 3440993) (lf 1107970730551590934) (lf 2617434119)) (node (lf 62125695688745) (lf 1080981571400237142) (lf 972886377069330480) (lf 62125695688745)) (node (lf 64327135043605) (lf 7379508369780556333096) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298240007368015970476) (lf 8855392018564662329398) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 2080563219) (lf 864776894858919964) (lf 1130512371275055172) (lf 2080563219)) (node (lf 516157) (lf 6715398554930970476572) (lf 516157) (lf 516157)) (node (lf 119311441764553) (lf 7527082324569524437036) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664330421) (lf 9371900864724097204300) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1843357) (lf 1134999476013858856) (lf 140753327317100) (lf 1843357)) (node (lf 17248559295) (lf 9298239962830412316700) (lf 17248559295) (lf 17248559295)) (node (lf 1843417) (lf 7896017207143898185774) (lf 1843417) (lf 1843417)) (node (lf 9445881521099197104318) (lf 138003205521435) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 2751766537) (lf 12080144436) (lf 972859988789870606) (lf 2751766537)) (node (lf 128106595147973) (lf 8855301933377975222302) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 100067638165556) (lf 16040911015) (lf 16040911015)) (node (lf 3227943) (lf 134150821412876) (lf 3227943) (lf 3227943)))) (node (node (node (lf 42334217674757) (lf 3195245) (lf 1130533259848810532) (lf 42334217674757)) (node (lf 12282405043) (lf 1144046255204073507) (lf 8560262135479863541828) (lf 12282405043)) (node (lf 121510330671253) (lf 8855337967672552390696) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192058031) (lf 109964048269376) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 819742003734659206) (lf 1134992876326379548) (lf 140750642700356) (lf 819742003734659206)) (node (lf 2056383) (lf 98966515908636) (lf 2056383) (lf 2056383)) (node (lf 2056415) (lf 9297978762848117375020) (lf 2056415) (lf 2056415)) (node (lf 113039213249465437307715638) (lf 1135023662652096590) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 99517413531813) (lf 94568939372588) (lf 891794094777597960) (lf 99517413531813)) (node (lf 97926681115943860034904130) (lf 6420241643651337650206) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990887) (lf 7822284274044454305838) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 91269867290632) (lf 3162371) (lf 3162371))) (node (node (lf 11745468587) (lf 107215269249088) (lf 1098959680723877908) (lf 11745468587)) (node (lf 42336231399437) (lf 1134993975838097438) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108474212521) (lf 7822338320538517733428) (lf 128108474212521) (lf 128108474212521)) (node (lf 3391803) (lf 127553751547918) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 138004682096654) (lf 155653)) (node (lf 8633859947400709554314) (lf 12886237248) (lf 9003074038853966594068) (lf 8633859947400709554314)) (node (lf 13758980293) (lf 9371900839435329765406) (lf 13758980293) (lf 13758980293)) (node (lf 1049465172316979368) (lf 9298077846437966217268) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 25840603750411) (lf 3375473) (lf 1130538757407031332) (lf 25840603750411)) (node (lf 16308920467) (lf 17046683715) (lf 9003074065242245660740) (lf 16308920467)) (node (lf 9002984002601856041108) (lf 8265060171711282511912) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9372026984762366017710) (lf 963875879145553984) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1543675913) (lf 878296495940796446) (lf 1130531063107223622) (lf 1543675913)) (node (lf 2056363) (lf 819740899323330588) (lf 2056363) (lf 2056363)) (node (lf 2056395) (lf 7822284272944942678060) (lf 2056395) (lf 2056395)) (node (lf 140204310323383) (lf 1144031961552699470) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 125905424130181) (lf 1008900885470511148) (lf 747687700647411720) (lf 125905424130181)) (node (lf 117111747322053) (lf 774706002561171486) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 9371810776238875213870) (lf 1925283) (lf 1925283)) (node (lf 3260675) (lf 107762541953032) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3342663) (lf 1130531059751780372) (lf 1597579)) (node (lf 129754989961386) (lf 954875276826345539) (lf 9076861016248450646038) (lf 129754989961386)) (node (lf 12322920488879339945998) (lf 6420241649148895789096) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727060930661) (lf 9298167918430513791028) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14161191059) (lf 3375485) (lf 1130534359494672422) (lf 14161191059)) (node (lf 1098981675319574676) (lf 6346436651858344083484) (lf 8781695132953935151192) (lf 1098981675319574676)) (node (lf 119311441748119) (lf 117659019165736) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175194349) (lf 139650862661696) (lf 16175194349) (lf 16175194349))) (node (node (lf 1286299) (lf 1008893184392585246) (lf 1071975468972752984) (lf 1286299)) (node (lf 12685058205) (lf 7896107269240841109532) (lf 12685058205) (lf 12685058205)) (node (lf 8523620447) (lf 954857684640317484) (lf 8523620447) (lf 8523620447)) (node (lf 2072701) (lf 131955623329876) (lf 2072701) (lf 2072701))) (node (node (lf 127005338443943) (lf 900827139535339566) (lf 1044942872669356040) (lf 127005338443943)) (node (lf 98530627489893313900199942) (lf 8855220868584682405918) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906709733) (lf 1144009971320078382) (lf 15906709733) (lf 15906709733)) (node (lf 3195149) (lf 135250333057032) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 882790749182656534) (lf 13221666949)) (node (lf 131403384971431) (lf 639043) (lf 140748628820006) (lf 131403384971431)) (node (lf 16309199059) (lf 7379481348182792060968) (lf 16309199059) (lf 16309199059)) (node (lf 132507057823917) (lf 8855337975369133785142) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516339626117) (lf 117660831105059) (lf 138004547862576) (lf 99516339626117)) (node (lf 1107986125593821334) (lf 6715389547731715719196) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798001593970114710) (lf 783720898397323308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880243) (lf 9372026963314640552008) (lf 16577880243) (lf 16577880243))) (node (node (lf 86441664369572064459407374) (lf 918826693899681832) (lf 1130538761970434152) (lf 86441664369572064459407374)) (node (lf 12953575599) (lf 8265096193911231774748) (lf 12953575599) (lf 12953575599)) (node (lf 193520556818520) (lf 9298167914032467279916) (lf 193520556818520) (lf 193520556818520)) (node (lf 69826975227967) (lf 139653010145376) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 22542605918217) (lf 918833285130780707) (lf 140753326931976) (lf 22542605918217)) (node (lf 57730333745223) (lf 7379517371482252951582) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927751) (lf 138550143057966) (lf 7449927751) (lf 7449927751)) (node (lf 3440927) (lf 107762541953036) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 90170355744804) (lf 13355901063)) (node (lf 62126769446953) (lf 1080987063388209187) (lf 1071975465952673840) (lf 62126769446953)) (node (lf 134704738771155) (lf 7379517376979811090472) (lf 134704738771155) (lf 134704738771155)) (node (lf 69826572574767) (lf 117659958689846) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5838921751) (lf 85767142006812) (lf 1130531062973005892) (lf 5838921751)) (node (lf 516123) (lf 7895990175650529263644) (lf 516123) (lf 516123)) (node (lf 123159866671304) (lf 8855247897879028072492) (lf 123159866671304) (lf 123159866671304)) (node (lf 1103514964915290292) (lf 9298167931624653324364) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 352291) (lf 783720904101576748) (lf 1130538762373087342) (lf 352291)) (node (lf 581699) (lf 6346436652957855711262) (lf 581699) (lf 581699)) (node (lf 827427) (lf 9371756733043346669614) (lf 827427) (lf 827427)) (node (lf 141304358904033) (lf 17181925403) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 57727649128457) (lf 100060793061411) (lf 17180262414) (lf 57727649128457)) (node (lf 15638012101) (lf 109961766567966) (lf 15638012101) (lf 15638012101)) (node (lf 57731139051561) (lf 7896071253637961613364) (lf 57731139051561) (lf 57731139051561)) (node (lf 3359023) (lf 85222083428366) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 548875) (lf 3522881) (lf 738675560972320788) (lf 548875)) (node (lf 59926672416781) (lf 1144021520621748288) (lf 747680004737122326) (lf 59926672416781)) (node (lf 15906480325) (lf 9298122870339612098590) (lf 15906480325) (lf 15906480325)) (node (lf 7315742795) (lf 1080962874132250676) (lf 7315742795) (lf 7315742795))) (node (node (lf 43433863536647) (lf 3178869) (lf 137999849750566) (lf 43433863536647)) (node (lf 64324987412501) (lf 6346391615862070296604) (lf 1153056757691367492) (lf 64324987412501)) (node (lf 48934106587207) (lf 954855485617061928) (lf 48934106587207) (lf 48934106587207)) (node (lf 1144045712696983726) (lf 1144019866924728384) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5972877321) (lf 819741998096760862) (lf 1130534361642156102) (lf 5972877321)) (node (lf 4362575917) (lf 100066027552796) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 105564659515436) (lf 16980386013) (lf 16980386013)) (node (lf 1144050111280365750) (lf 1144037459110920270) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 8412526040113757855906) (lf 11543273516) (lf 140748494503944) (lf 8412526040113757855906)) (node (lf 125907840311429) (lf 94568603549726) (lf 125907840311429) (lf 125907840311429)) (node (lf 8929278100447367282850) (lf 7896107279136445759534) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3416479) (lf 138001997414408) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1089541) (lf 3457357) (lf 1130534358286712852) (lf 1089541)) (node (lf 26941189349391) (lf 1008918479804039244) (lf 972867685371478052) (lf 26941189349391)) (node (lf 1843405) (lf 7379472340983537303592) (lf 1843405) (lf 1843405)) (node (lf 68726792429645) (lf 9372026952319524274228) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1220629) (lf 3473789) (lf 1130538757541249062) (lf 1220629)) (node (lf 1499191) (lf 7084306414808068325404) (lf 1153051261475323992) (lf 1499191)) (node (lf 135804250415303) (lf 9298167911833444024360) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303419347177) (lf 1080973869248528456) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1286173) (lf 13087522846) (lf 1130538760896692312) (lf 1286173)) (node (lf 16980091037) (lf 8265060165114212745244) (lf 16980091037) (lf 16980091037)) (node (lf 6376054815) (lf 11543363628) (lf 6376054815) (lf 6376054815)) (node (lf 1711436586065690684) (lf 139652204838996) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 100617059360903) (lf 954870335063883822) (lf 972886377069330440) (lf 100617059360903)) (node (lf 127008023060679) (lf 6715425577628246376478) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613413) (lf 9371900848231422787630) (lf 16443613413) (lf 16443613413)) (node (lf 3244303) (lf 10401988620) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1006706695) (lf 3440987) (lf 1130522263792844822) (lf 1006706695)) (node (lf 130853629149350) (lf 139651063988302) (lf 1153040263003439142) (lf 130853629149350)) (node (lf 16309182611) (lf 7895990182247599030312) (lf 16309182611) (lf 16309182611)) (node (lf 139104127590605) (lf 112162400469046) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 810733704834072708) (lf 756690501989851164) (lf 138005084799024) (lf 810733704834072708)) (node (lf 4362526761) (lf 7895981168451274506268) (lf 4362526761) (lf 4362526761)) (node (lf 6510288983) (lf 8855220876281263800364) (lf 6510288983) (lf 6510288983)) (node (lf 13724936101522781798484) (lf 1080976068271784012) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1302685) (lf 1008913530189774888) (lf 1130534364192292972) (lf 1302685)) (node (lf 17114325175) (lf 117658213859356) (lf 17114325175) (lf 17114325175)) (node (lf 15101321433) (lf 9372026947921477763116) (lf 15101321433) (lf 15101321433)) (node (lf 141304358953199) (lf 9372081028500401651824) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 57727649128487) (lf 107214463942708) (lf 140750642249740) (lf 57727649128487)) (node (lf 48933166948361) (lf 8264961087021922041886) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 7379517383576880857140) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 138003205521420) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205152082650513412) (lf 3342691) (lf 891802896575283236) (lf 9740205152082650513412)) (node (lf 11216124835161333678124) (lf 15033983072) (lf 140753326932016) (lf 11216124835161333678124)) (node (lf 134704470319253) (lf 7896071247040891846696) (lf 134704470319253) (lf 134704470319253)) (node (lf 69826438291535) (lf 9298167919530025418806) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 100615985488019) (lf 963877533110681628) (lf 1130534361507938372) (lf 100615985488019)) (node (lf 1548467) (lf 9297942725255005323292) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 7084369473998944649260) (lf 1827037) (lf 1827037)) (node (lf 69826975260759) (lf 9372026965513663807564) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1400995) (lf 878300894926897196) (lf 140753864188020) (lf 1400995)) (node (lf 1630403) (lf 756691604051656734) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 8855256906177794457646) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224686273) (lf 16844439560) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 127554691580068) (lf 12215148598) (lf 1071975465952673806) (lf 127554691580068)) (node (lf 1663051) (lf 112160789856286) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 9298023803242437673012) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244337) (lf 137999849668622) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 882786895388696596) (lf 1204357)) (node (lf 90673421238059478307651596) (lf 1080973869248479267) (lf 1071939182068629526) (lf 90673421238059478307651596)) (node (lf 61028197556295) (lf 9298167906335885885470) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726059) (lf 8265096207105371308084) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961593105863866925062) (lf 3162487) (lf 1130512369261789222) (lf 9961593105863866925062)) (node (lf 64324987297813) (lf 7526983236581629083676) (lf 8707908146763358076998) (lf 64324987297813)) (node (lf 65426781003799) (lf 11274928168) (lf 65426781003799) (lf 65426781003799)) (node (lf 62129856913457) (lf 8855401031261475225664) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 729109) (lf 900806791724818462) (lf 1130538759688732742) (lf 729109)) (node (lf 8389107765) (lf 7527136358968959959068) (lf 8389107765) (lf 8389107765)) (node (lf 14832803997) (lf 7896107278036934131756) (lf 14832803997) (lf 14832803997)) (node (lf 9372058511608756486326) (lf 16912449614) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1368103) (lf 810743593928343587) (lf 140748628738056) (lf 1368103)) (node (lf 8412634141899923931268) (lf 6715398556030482104350) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 9371846805035894243374) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 127553751547912) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3457359) (lf 140754333892628) (lf 4630585349)) (node (lf 34637904994319) (lf 1135019269370642508) (lf 1153029267752779812) (lf 34637904994319)) (node (lf 1974497) (lf 7895981175048344272936) (lf 1974497) (lf 1974497)) (node (lf 110016824881924623630630956) (lf 7527136373262611120182) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3557007381) (lf 3383707) (lf 138001863180336) (lf 3557007381)) (node (lf 65424633258007) (lf 7895963154052764991516) (lf 1153051262549065832) (lf 65424633258007)) (node (lf 135804116164759) (lf 9372026945722454507560) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153054011731837160) (lf 116561655005256) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12684861589) (lf 774711499381112872) (lf 140754334449752) (lf 12684861589)) (node (lf 4362592287) (lf 9371864809538799108124) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 8855392013067104190508) (lf 15101321431) (lf 15101321431)) (node (lf 141304224653533) (lf 9298239994716249522262) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6715398561535624495238) (lf 11677319203) (lf 1044953867785797640) (lf 6715398561535624495238)) (node (lf 963880284776317062) (lf 7822230222052832739358) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 9298122879135705120814) (lf 16443547813) (lf 16443547813)) (node (lf 3375389) (lf 85222217662476) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543626759) (lf 3318163) (lf 1130533258909286422) (lf 1543626759)) (node (lf 35737416622125) (lf 14228676692) (lf 972885277557686320) (lf 35737416622125)) (node (lf 64327403610181) (lf 9297942731852075089960) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298240007368016167116) (lf 12214452278) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7822230220957683957892) (lf 878297595318222876) (lf 17181925424) (lf 7822230220957683957892)) (node (lf 532533) (lf 9297933718055750565916) (lf 532533) (lf 532533)) (node (lf 5973385289) (lf 6715425585324827770924) (lf 5973385289) (lf 5973385289)) (node (lf 134706483601589) (lf 8265096220299510841420) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1843359) (lf 11275624488) (lf 1108015261108060268) (lf 1843359)) (node (lf 9371810785588483047582) (lf 123155772080156) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101305049) (lf 7379508373079091216430) (lf 15101305049) (lf 15101305049)) (node (lf 9445881521099734106334) (lf 137998641618964) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3288670245) (lf 1008913530995081268) (lf 1071938082556772366) (lf 3288670245)) (node (lf 12101532535098123517960) (lf 864777995108745246) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15638257831) (lf 7896026217641687826484) (lf 15638257831) (lf 15638257831)) (node (lf 3326245) (lf 138004547862540) (lf 3326245) (lf 3326245)))) (node (node (node (lf 111062084173963) (lf 3260777) (lf 1044925283906158628) (lf 111062084173963)) (node (lf 3691421747) (lf 16107724912) (lf 8707755023276515573828) (lf 3691421747)) (node (lf 119311307415701) (lf 7822320299542938452008) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203907735787) (lf 139650191573046) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 118208171532423) (lf 10940022812) (lf 1130538759554515012) (lf 118208171532423)) (node (lf 1564851) (lf 7527082315773431414812) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 8264961094718503436332) (lf 1810587) (lf 1810587)) (node (lf 69826975031351) (lf 1008922871206674510) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88253503491431971867082756) (lf 918828892922937388) (lf 107756703039496) (lf 88253503491431971867082756)) (node (lf 46734412161093) (lf 92369580261406) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 7379562416274619760686) (lf 1876163) (lf 1876163)) (node (lf 9482770506746634698944) (lf 137998775795720) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 15570641060) (lf 1144021519950659638) (lf 7969669061156398088212) (lf 15570641060)) (node (lf 13758980235) (lf 1008893184392675358) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404841) (lf 109963242962996) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326259) (lf 138001863180302) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1130512368053829652) (lf 1204359)) (node (lf 130304812884133) (lf 1135017070347386952) (lf 8707754997987748134934) (lf 130304812884133)) (node (lf 61028197523471) (lf 9372026940224896368670) (lf 61028197523471) (lf 61028197523471)) (node (lf 9224444023324234301610) (lf 9298122882434240004148) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5570224147) (lf 3309943) (lf 1130531060959739942) (lf 5570224147)) (node (lf 103915996881045) (lf 8855148809891132719132) (lf 9076861042636729712710) (lf 103915996881045)) (node (lf 103367511432038939215151126) (lf 116559507521576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1657386792662138928) (lf 123158187999296) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 237595) (lf 107212987547678) (lf 1044953871208480856) (lf 237595)) (node (lf 12953559221) (lf 8855301932278463594524) (lf 12953559221) (lf 12953559221)) (node (lf 9298167940976408625308) (lf 8265060173910305767468) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2072827) (lf 117661971955796) (lf 2072827) (lf 2072827))) (node (node (lf 88859811120682653817520134) (lf 878307492130979886) (lf 127550328537096) (lf 88859811120682653817520134)) (node (lf 47834058006599) (lf 783713201815928862) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693605) (lf 1008901980485697582) (lf 7315693605) (lf 7315693605)) (node (lf 3227913) (lf 130852286480392) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3342675) (lf 1130494776001740822) (lf 2483200005)) (node (lf 34637770711055) (lf 117653516173347) (lf 9076861023945032040484) (lf 34637770711055)) (node (lf 5704933395) (lf 9297933724652820332584) (lf 5704933395) (lf 5704933395)) (node (lf 139104127639757) (lf 8855301946572114755638) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46732801187861) (lf 3506559) (lf 138003205521456) (lf 46732801187861)) (node (lf 135801968320663) (lf 9297915703657241051164) (lf 9076897092324469669996) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 6715398563727063498796) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986896979) (lf 9371909869724328706120) (lf 7986896979) (lf 7986896979))) (node (node (lf 1302559) (lf 878297596123529256) (lf 1130534363923857512) (lf 1302559)) (node (lf 4228243487) (lf 1080949679992717340) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 117659287601196) (lf 17114587295) (lf 17114587295)) (node (lf 9445872513899808129212) (lf 131956428636256) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8486322024707295297670) (lf 1144021519413788718) (lf 1071984262045827080) (lf 8486322024707295297670)) (node (lf 1646665) (lf 98966650126366) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 9298167915131978907694) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 91269867290636) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764917767) (lf 3473761) (lf 1130538756467507222) (lf 4764917767)) (node (lf 62126769446959) (lf 14362001475) (lf 1044943972181000240) (lf 62126769446959)) (node (lf 12544308436063486623812) (lf 8264952085320225423400) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9298226494919463764140) (lf 116560447045686) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3691175955) (lf 878307490923020316) (lf 972885277557686299) (lf 3691175955)) (node (lf 499755) (lf 7084333436405832597532) (lf 499755) (lf 499755)) (node (lf 123709622493385) (lf 810742496161595436) (lf 123709622493385) (lf 123709622493385)) (node (lf 134705544077493) (lf 8855401037858544992332) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1843393) (lf 1135014319756378152) (lf 140754334613612) (lf 1843393)) (node (lf 17248559293) (lf 9372026939125384740892) (lf 17248559293) (lf 17248559293)) (node (lf 17248821465) (lf 8264952088618760306734) (lf 17248821465) (lf 17248821465)) (node (lf 9408965512754617893054) (lf 138004279394331) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7046766629) (lf 13087703092) (lf 1071939182068416526) (lf 7046766629)) (node (lf 14564270279) (lf 105563719991326) (lf 14564270279) (lf 14564270279)) (node (lf 16577781959) (lf 9297978767246163886132) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 138005084798988) (lf 3309863) (lf 3309863)))) (node (node (node (lf 42334217805837) (lf 3244397) (lf 1071946881670430756) (lf 42334217805837)) (node (lf 12148170899) (lf 1144046259834699888) (lf 8707836088069808390212) (lf 12148170899)) (node (lf 134704470204565) (lf 109962437656616) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203907735727) (lf 7896125303430559924288) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 963857191810515078) (lf 1135014318951071772) (lf 140754334285892) (lf 963857191810515078)) (node (lf 1466539) (lf 9297969746852769595420) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 9371765739143089799212) (lf 1826971) (lf 1826971)) (node (lf 140204310421719) (lf 1144030862041055310) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 95119098552453) (lf 107213927071788) (lf 972858889278226440) (lf 95119098552453)) (node (lf 97926090784102505085681668) (lf 6641602572536254922782) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892547) (lf 7896071250339426730030) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 137999849668616) (lf 3187075) (lf 3187075))) (node (node (lf 11611234443) (lf 954870336271843392) (lf 140747420860436) (lf 11611234443)) (node (lf 59928551710733) (lf 1144001175227056158) (lf 59928551710733) (lf 59928551710733)) (node (lf 132506789159081) (lf 7896125296833490157620) (lf 132506789159081) (lf 132506789159081)) (node (lf 3440955) (lf 138004279394318) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 134150821412878) (lf 286725)) (node (lf 1417261) (lf 12885450816) (lf 9076861015148939018260) (lf 1417261)) (node (lf 15906480331) (lf 8265105202209998159902) (lf 15906480331) (lf 15906480331)) (node (lf 1080992019110232232) (lf 9371864822732938641460) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 43432789794827) (lf 3408241) (lf 140748495478820) (lf 43432789794827)) (node (lf 8929043885775664726162) (lf 17047249022) (lf 9076861041537218084932) (lf 8929043885775664726162)) (node (lf 9003002017000365523092) (lf 112161460944936) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1080995317913796782) (lf 1080969471202017344) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 188437) (lf 878297595452440606) (lf 1062958374113345606) (lf 188437)) (node (lf 2056347) (lf 7822239228152575868956) (lf 2056347) (lf 2056347)) (node (lf 1663131) (lf 7896071249239915102252) (lf 1663131) (lf 1663131)) (node (lf 140204310192311) (lf 1080987063388209230) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99517413499013) (lf 1008913530458210348) (lf 90163174998024) (lf 99517413499013)) (node (lf 117111478853765) (lf 7895981169550786134046) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 7527172397661583638574) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 138001863180296) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3457353) (lf 1062934734143586324) (lf 1335443)) (node (lf 1062952877763674276) (lf 954875284275494988) (lf 1153052356557783062) (lf 1062952877763674276)) (node (lf 12322920488879339913230) (lf 6641602578033813061672) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727060930637) (lf 9371954894725486215220) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013723795) (lf 3391869) (lf 1098969578946330662) (lf 12013723795)) (node (lf 1098977826827436180) (lf 6420223628153316507676) (lf 1153049062452035672) (lf 1098977826827436180)) (node (lf 122610110881991) (lf 9298122875837170237480) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303419363561) (lf 9372081002112122585152) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1302683) (lf 1008913529518686238) (lf 1130534362850115672) (lf 1302683)) (node (lf 16980091061) (lf 8855337961075482624028) (lf 16980091061) (lf 16980091061)) (node (lf 6510338079) (lf 963864884029276204) (lf 6510338079) (lf 6510338079)) (node (lf 68727329366077) (lf 9298239993616737894484) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 100616656707719) (lf 918841538044854318) (lf 1062957271447273480) (lf 100616656707719)) (node (lf 98531217785703672605851654) (lf 95668115193886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 7896161322331974303790) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 138005219033096) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3539287) (lf 1130511268676403222) (lf 13221798021)) (node (lf 131404458746023) (lf 1597518) (lf 8560181054193896308774) (lf 131404458746023)) (node (lf 14295916691) (lf 7527055300772736909352) (lf 14295916691) (lf 14295916691)) (node (lf 139104396091597) (lf 109963377180726) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117108525670533) (lf 131954482479139) (lf 130852286480432) (lf 117108525670533)) (node (lf 1107989974220062870) (lf 7084324429206577840156) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777753) (lf 7822203208151649861676) (lf 1777753) (lf 1777753)) (node (lf 9224480056519836713138) (lf 138551887888456) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14966579351) (lf 918841537642201128) (lf 140753058881640) (lf 14966579351)) (node (lf 17114341567) (lf 8855392004271011168284) (lf 17114341567) (lf 17114341567)) (node (lf 193520556818520) (lf 9371954890327439704108) (lf 193520556818520) (lf 193520556818520)) (node (lf 14093884496544902529118) (lf 9372081019704308629600) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 57727112241189) (lf 918833285130903604) (lf 972859988789870604) (lf 57727112241189)) (node (lf 48933166964745) (lf 819741998834958366) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927719) (lf 139649654702126) (lf 7449927719) (lf 7449927719)) (node (lf 3473695) (lf 108862053597196) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 137999715532836) (lf 13356032135)) (node (lf 11215908654132681343016) (lf 1080987066810892384) (lf 140751984590896) (lf 11215908654132681343016)) (node (lf 119311307530389) (lf 100066832859176) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856700463) (lf 9298122883533751631926) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 30238650327059) (lf 107212853329948) (lf 1062957274601717828) (lf 30238650327059)) (node (lf 1007679) (lf 8264925057125391384604) (lf 1007679) (lf 1007679)) (node (lf 778323) (lf 98967589650476) (lf 778323) (lf 778323)) (node (lf 9298262528114529304756) (lf 9371954907919625748556) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 417827) (lf 783720897659125804) (lf 140753461534830) (lf 417827)) (node (lf 614467) (lf 6420223629252828135454) (lf 614467) (lf 614467)) (node (lf 843843) (lf 7379517380278345973806) (lf 843843) (lf 843843)) (node (lf 141304358904001) (lf 10401972232) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 7046766601) (lf 107214598160438) (lf 1062957271447273486) (lf 7046766601)) (node (lf 128107668906181) (lf 9371846796239801221150) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 8265006135112823734324) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506479) (lf 85222217662478) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 1130493676355878932) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 918844288233209928) (lf 8781397859094644441110) (lf 59926403915789)) (node (lf 15906611405) (lf 9371909846634584522782) (lf 15906611405) (lf 15906611405)) (node (lf 7449960523) (lf 12080234548) (lf 7449960523) (lf 7449960523))) (node (node (lf 43433863667727) (lf 3195253) (lf 882796796832153638) (lf 43433863667727)) (node (lf 3557072917) (lf 6420178592157042720796) (lf 8560262136579375169606) (lf 3557072917)) (node (lf 65426915254343) (lf 963862685006020648) (lf 65426915254343) (lf 65426915254343)) (node (lf 1974385) (lf 8855392024062220468288) (lf 1974385) (lf 1974385))) (node (node (lf 729111) (lf 878301993499017246) (lf 1098987171132375110) (lf 729111)) (node (lf 4362575901) (lf 9297978754052024352796) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 9298023798844391161900) (lf 15101304989) (lf 15101304989)) (node (lf 1144050111280234678) (lf 16107044942) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 8412490009117514285188) (lf 13087637548) (lf 91262686642184) (lf 8412490009117514285188)) (node (lf 125908377182341) (lf 9297933719155262193694) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 8265042160611307880494) (lf 1876069) (lf 1876069)) (node (lf 3449251) (lf 118753161601032) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 3490125) (lf 1098963531162615828) (lf 872488965)) (node (lf 61026184060971) (lf 1080976073842098252) (lf 1044925280483147812) (lf 61026184060971)) (node (lf 1974477) (lf 7527046293573482151976) (lf 1974477) (lf 1974477)) (node (lf 68726792429613) (lf 138550545711156) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1946329107) (lf 3506557) (lf 140748629696550) (lf 1946329107)) (node (lf 3691307031) (lf 7379454319987958022172) (lf 1153052360986968152) (lf 3691307031)) (node (lf 119311441649815) (lf 9371954888128416448552) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175177961) (lf 13422411848) (lf 16175177961) (lf 16175177961))) (node (node (lf 1279038238836817932) (lf 1135014319085289502) (lf 140751984590875) (lf 1279038238836817932)) (node (lf 1564735) (lf 8855355975473992138780) (lf 1564735) (lf 1564735)) (node (lf 8523604047) (lf 1135001672419491884) (lf 8523604047) (lf 8523604047)) (node (lf 14020088513050675347516) (lf 9372081013107238862932) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 127005875364007) (lf 963877534318641198) (lf 1044943972181000200) (lf 127005875364007)) (node (lf 118210990497927) (lf 7084360459103108497438) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676933) (lf 8265105211006091182126) (lf 15906676933) (lf 15906676933)) (node (lf 3293455) (lf 16844439564) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1543577607) (lf 3473755) (lf 1044920335768289302) (lf 1543577607)) (node (lf 130854635823274) (lf 1080980466318344259) (lf 9076861025044543668262) (lf 130854635823274)) (node (lf 8929188018558074372242) (lf 8264925063722461151272) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104127590573) (lf 954863182198456374) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954848892909928580) (lf 756694358065217564) (lf 135250333057072) (lf 954848892909928580)) (node (lf 532535) (lf 8264916049926136627228) (lf 532535) (lf 532535)) (node (lf 5973401673) (lf 95669054717996) (lf 5973401673) (lf 5973401673)) (node (lf 13724904574675183108148) (lf 13690847308) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12953313437) (lf 1080956277062172707) (lf 1099008061853302892) (lf 12953313437)) (node (lf 12819226783) (lf 9298122869240100470812) (lf 12819226783) (lf 12819226783)) (node (lf 17248821471) (lf 138550008840236) (lf 17248821471) (lf 17248821471)) (node (lf 141304358953183) (lf 139654889193596) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 2751782921) (lf 954862082686738484) (lf 140751984590860) (lf 2751782921)) (node (lf 57729259970569) (lf 8855256897381701435422) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 7527091336166825705524) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 127553751547916) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006739467) (lf 3178857) (lf 1130512369127571492) (lf 1006739467)) (node (lf 11216124835161333678120) (lf 1144037463741677664) (lf 140753461166128) (lf 11216124835161333678120)) (node (lf 134705007239381) (lf 105564391079976) (lf 134705007239381) (lf 134705007239381)) (node (lf 69826438291503) (lf 9371954895824997842998) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118208171532435) (lf 1008892084880957468) (lf 1098986071620747332) (lf 118208171532435)) (node (lf 1548459) (lf 9371729701549977747484) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 819749695416352812) (lf 1810643) (lf 1810643)) (node (lf 69826975260727) (lf 138552156323916) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1466531) (lf 878307491996762156) (lf 140754334679156) (lf 1466531)) (node (lf 1663171) (lf 7895963155152276619294) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 100067235512366) (lf 1892581) (lf 1892581)) (node (lf 1157564759124345056) (lf 85222083428360) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 127554691580068) (lf 12214362166) (lf 140751984590862) (lf 127554691580068)) (node (lf 5302231115) (lf 9298077834343338311710) (lf 5302231115) (lf 5302231115)) (node (lf 13282128667113555558440) (lf 9371810779537410097204) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3309873) (lf 10402267150) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 882790749048438804) (lf 1335429)) (node (lf 90673421238057828838834188) (lf 1080973874818842696) (lf 140747555078166) (lf 90673421238057828838834188)) (node (lf 43435743043599) (lf 9371954882630858309662) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943819) (lf 8265105214304626065460) (lf 16040943819) (lf 16040943819))) (node (node (lf 81605370723245044522893318) (lf 3211639) (lf 972868789379727398) (lf 81605370723245044522893318)) (node (lf 99517816152213) (lf 711654508266242076) (lf 8781695123058330501190) (lf 99517816152213)) (node (lf 65426780905495) (lf 1134999473396236328) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129722695729) (lf 117660629778496) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 729097) (lf 900827138461597726) (lf 140750777180230) (lf 729097)) (node (lf 4094009373) (lf 864776895597117468) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 109962706092076) (lf 16980353229) (lf 16980353229)) (node (lf 2056315) (lf 17046683726) (lf 2056315) (lf 2056315))) (node (node (lf 56628003266567) (lf 878300895061114926) (lf 107756703318024) (lf 56628003266567)) (node (lf 8412670170696942895236) (lf 7084333437505344225310) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 112161863598126) (lf 7047258149) (lf 7047258149)) (node (lf 3358983) (lf 138004279394312) (lf 3358983) (lf 3358983)))) (node (node (node (lf 1409392645) (lf 3162451) (lf 738675561106538518) (lf 1409392645)) (node (lf 61026184060943) (lf 1144026468625399884) (lf 8707755005684329529380) (lf 61026184060943)) (node (lf 131956429390024) (lf 8264916056523206393896) (lf 131956429390024) (lf 131956429390024)) (node (lf 110016382146554406048989228) (lf 864791189248278582) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5704491029) (lf 3408255) (lf 108862053597232) (lf 5704491029)) (node (lf 65424633159703) (lf 8264898035527627112476) (lf 1153052362060709992) (lf 65424633159703)) (node (lf 135804653068487) (lf 138549740404776) (lf 135804653068487) (lf 135804653068487)) (node (lf 1990771) (lf 8855401035659521736776) (lf 1990771) (lf 1990771))) (node (node (lf 14832345237) (lf 878296496611885096) (lf 1062977065811017832) (lf 14832345237)) (node (lf 8523358271) (lf 954848888547295260) (lf 8523358271) (lf 8523358271)) (node (lf 17114603743) (lf 116559775957036) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513900345131228) (lf 9372026971011221946454) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8486322024707362447522) (lf 11677491246) (lf 1062968266563715080) (lf 8486322024707362447522)) (node (lf 1035937878814244998) (lf 7896017198347805163550) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369543845) (lf 9371909855430677545006) (lf 15369543845) (lf 15369543845)) (node (lf 3391773) (lf 137998775795724) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617368583) (lf 3375457) (lf 1071941933532561430) (lf 2617368583)) (node (lf 62125695688749) (lf 1135023667417153620) (lf 1044942872669356080) (lf 62125695688749)) (node (lf 48933972254741) (lf 9371729708147047514152) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298240007368016167084) (lf 1135007169977630774) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 954862087519248516) (lf 810733698323603484) (lf 891820483057057819) (lf 954862087519248516)) (node (lf 434217) (lf 9371720694350722990108) (lf 434217) (lf 434217)) (node (lf 6510288969) (lf 7084360466799689891884) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461525) (lf 8855392030659290234956) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15101075615) (lf 13087604776) (lf 1108015258960576620) (lf 15101075615)) (node (lf 1581121) (lf 9371954881531346681884) (lf 1581121) (lf 1581121)) (node (lf 1843421) (lf 7527082325669036064814) (lf 1843421) (lf 1843421)) (node (lf 9445881521099734106302) (lf 137998775836694) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 26940786647049) (lf 1080962874132160564) (lf 747680004065902606) (lf 26940786647049)) (node (lf 13490512069) (lf 7822284265248361283614) (lf 13490512069) (lf 13490512069)) (node (lf 16577847527) (lf 8264961099116549947444) (lf 16577847527) (lf 16577847527)) (node (lf 3162407) (lf 130852286480396) (lf 3162407) (lf 3162407)))) (node (node (node (lf 42333143932939) (lf 3309929) (lf 1130531060825522212) (lf 42333143932939)) (node (lf 3691405331) (lf 1135039055815114787) (lf 8781541999571487998020) (lf 3691405331)) (node (lf 134704738771093) (lf 7896107275837910876200) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192090799) (lf 900825483825446976) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782210711) (lf 10469531676) (lf 140750642249755) (lf 118209782210711)) (node (lf 1564843) (lf 810733700068573212) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 8855256905078282829868) (lf 1827027) (lf 1827027)) (node (lf 13798732086116386390070) (lf 1080980466318344270) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 88255274378863047984037892) (lf 918841537910636588) (lf 130849265795080) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 9297915704756752678942) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876131) (lf 7527136368864564609070) (lf 1876131) (lf 1876131)) (node (lf 1157564758318907584) (lf 90170355646472) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1400875) (lf 900827140743299136) (lf 1153003977911222292) (lf 1400875)) (node (lf 1053954476615417994) (lf 1080950779504345118) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 128108608430249) (lf 9371846808334429126708) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424567) (lf 108862053597198) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 972862741596012564) (lf 1335431)) (node (lf 103365704237220) (lf 1144024269602144328) (lf 8707836062781040951318) (lf 103365704237220)) (node (lf 12322920488879339946054) (lf 138549069316126) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1941613) (lf 9371909858729212428340) (lf 1941613) (lf 1941613))) (node (node (lf 82814444134824463330082835) (lf 3449251) (lf 1062940781927301158) (lf 82814444134824463330082835)) (node (lf 134702322458773) (lf 86871887822876) (lf 1153051260267364422) (lf 134702322458773)) (node (lf 103367511432038939215052822) (lf 9298113868637915480104) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1657386792527921200) (lf 131954281152576) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 253979) (lf 954849988058832926) (lf 1130531064315183192) (lf 253979)) (node (lf 12953559213) (lf 105563585773596) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 8855355984270085161004) (lf 1826911) (lf 1826911)) (node (lf 2089211) (lf 9298122900026426048596) (lf 2089211) (lf 2089211))) (node (node (lf 88859811120685952352403462) (lf 900815587817930787) (lf 17180262408) (lf 88859811120685952352403462)) (node (lf 43435608825863) (lf 7822203200455068467230) (lf 43435608825863) (lf 43435608825863)) (node (lf 7852564549) (lf 1080959575597367342) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 138004682096648) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 85222217875478) (lf 4630683653)) (node (lf 61026049777679) (lf 117660831105102) (lf 1153051257985663012) (lf 61026049777679)) (node (lf 7718232147) (lf 9371720700947792756776) (lf 7718232147) (lf 7718232147)) (node (lf 139104127639725) (lf 105565330604086) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516339626131) (lf 3539327) (lf 127553751547952) (lf 99516339626131)) (node (lf 855784546461073558) (lf 9371702679952213475356) (lf 1153055660864077932) (lf 855784546461073558)) (node (lf 9076798002144061571222) (lf 7084333445201925619756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896691) (lf 123158724870216) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960965571011592206) (lf 819747494782369827) (lf 1099005862830047336) (lf 10551960965571011592206)) (node (lf 8523341871) (lf 10469621788) (lf 8523341871) (lf 8523341871)) (node (lf 1144037465621446814) (lf 9298122878036193493036) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9335178535360133824700) (lf 9298240000213807661152) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1384489) (lf 864790088797028387) (lf 140753058463752) (lf 1384489)) (node (lf 48933166964805) (lf 9297969747952281223198) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 9371954891426951331886) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 137999849668620) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 140747891458070) (lf 4765048839)) (node (lf 35737416605737) (lf 14362894422) (lf 140750776483888) (lf 35737416605737)) (node (lf 12544182333624451366932) (lf 98967321215016) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 9298240007367613317292) (lf 9298113876334496874550) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2080563207) (lf 900827138327379996) (lf 972885282054144068) (lf 2080563207)) (node (lf 499739) (lf 7379481341585722294300) (lf 499739) (lf 499739)) (node (lf 1008925627905638600) (lf 7822230229749414133804) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1135041812513980628) (lf 117661435084876) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 123158188507292) (lf 1144006672784883747) (lf 1099009161364930670) (lf 123158188507292)) (node (lf 140750441922748) (lf 138548935098396) (lf 140750441922748) (lf 140750441922748)) (node (lf 2105569) (lf 8855247898978539700270) (lf 2105569) (lf 2105569)) (node (lf 141304359002353) (lf 138004547862555) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 57727112224777) (lf 1144021519816441908) (lf 972868784883023886) (lf 57727112224777)) (node (lf 15638012103) (lf 9298023791147809767454) (lf 15638012103) (lf 15638012103)) (node (lf 16577781927) (lf 9371765743541136310324) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 135250333057036) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9887652997285959254020) (lf 3309933) (lf 1130534359360454692) (lf 9887652997285959254020)) (node (lf 16308936883) (lf 16912769148) (lf 1153040265016705092) (lf 16308936883)) (node (lf 9003002018649834406084) (lf 9298059825442386935848) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203773485231) (lf 112163071557696) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 963870386419851410) (lf 1144000075715338268) (lf 972886381565771846) (lf 963870386419851410)) (node (lf 1466523) (lf 9371756723147742019612) (lf 1466523) (lf 1466523)) (node (lf 1728715) (lf 7379562415175108132908) (lf 1728715) (lf 1728715)) (node (lf 140204310421687) (lf 1080981565829988430) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125905692598437) (lf 954870334929666092) (lf 140747420631048) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 6715389548831227346974) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 8855301942174068244526) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 10402267144) (lf 3195139) (lf 3195139))) (node (node (lf 15772000427) (lf 963875879145439267) (lf 9002983966861419020308) (lf 15772000427)) (node (lf 59928551661581) (lf 8855392005370522796062) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110461640) (lf 8265060178308352278580) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3506491) (lf 129752774836238) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90119) (lf 3473729) (lf 138005084798990) (lf 90119)) (node (lf 26941055082509) (lf 13087801408) (lf 1153051256911921172) (lf 26941055082509)) (node (lf 130305886871749) (lf 8855401012569777553438) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080992018976014504) (lf 963869282075787316) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 25840603750407) (lf 3457393) (lf 140754334023716) (lf 25840603750407)) (node (lf 1482805) (lf 1144052856904466556) (lf 1153051260133146692) (lf 1482805)) (node (lf 9003002018649834291348) (lf 9298077839840896450600) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1144046262788374702) (lf 12885540928) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 5972877333) (lf 810734798842003486) (lf 1130533262130511942) (lf 5972877333)) (node (lf 9224227824150015983770) (lf 7896026204447548293148) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9224371956932425629850) (lf 8265006130714777223212) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 135805189939383) (lf 15033172046) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 125906229502117) (lf 1080971124496269356) (lf 1044925280483049480) (lf 125906229502117)) (node (lf 125908377247941) (lf 8264916051025648255006) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 900815588220796974) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 108856348991496) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3162443) (lf 1130533258775068692) (lf 1597587)) (node (lf 129754989961380) (lf 963882483530252364) (lf 882795691481890852) (lf 129754989961380)) (node (lf 16174915785) (lf 6715389554328785485864) (lf 16174915785) (lf 16174915785)) (node (lf 68727060930605) (lf 131953475846196) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161207443) (lf 3416479) (lf 1130537658029604902) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 6641584557038233780252) (lf 8781713147352444665944) (lf 9002857884217955877012)) (node (lf 135804653084887) (lf 8855446054063609479208) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175194345) (lf 8265060189303468556360) (lf 16175194345) (lf 16175194345))) (node (node (lf 1269907) (lf 1080971123556745246) (lf 1130537661385048152) (lf 1269907)) (node (lf 12684992669) (lf 109961632350236) (lf 12684992669) (lf 12684992669)) (node (lf 6376054863) (lf 1008900880974069804) (lf 6376054863) (lf 6376054863)) (node (lf 1711436586065756268) (lf 9372026969911710318676) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 127005875314855) (lf 107214061289518) (lf 1071964470836232200) (lf 127005875314855)) (node (lf 98531217821732469624815622) (lf 9297942726354516951070) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 8265096203806836424750) (lf 15638241477) (lf 15638241477)) (node (lf 3162383) (lf 17181138952) (lf 3162383) (lf 3162383)))) (node (node (node (lf 107763146588293) (lf 3359067) (lf 891797948437413910) (lf 107763146588293)) (node (lf 104465350082726) (lf 138551552344142) (lf 8781623047872106397734) (lf 104465350082726)) (node (lf 16309215443) (lf 783718699374067752) (lf 16309215443) (lf 16309215443)) (node (lf 139104396091565) (lf 9371846809433940754486) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117110136348821) (lf 711654507528044572) (lf 138004682096688) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 7527046286976412385308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 7895990184446622285868) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007157) (lf 139651399532616) (lf 2007157) (lf 2007157))) (node (node (lf 14966841503) (lf 107213658636328) (lf 140754334580840) (lf 14966841503)) (node (lf 12819292335) (lf 8265105201110486532124) (lf 12819292335) (lf 12819292335)) (node (lf 23623114846) (lf 131952938975276) (lf 23623114846) (lf 23623114846)) (node (lf 14093884496544902398014) (lf 138554572243056) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3288670247) (lf 918841538447507508) (lf 129749620228108) (lf 3288670247)) (node (lf 57729259986953) (lf 7822239229252087496734) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 9372080992216517935150) (lf 7986798663) (lf 7986798663)) (node (lf 3490079) (lf 138001997414412) (lf 3490079) (lf 3490079)))) (node (node (node (lf 108862792450183) (lf 3260771) (lf 882795697320525860) (lf 108862792450183)) (node (lf 91882494649641645491191848) (lf 1080987068958376032) (lf 140753058463792) (lf 91882494649641645491191848)) (node (lf 134704470319301) (lf 9297978760649094119464) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826438324303) (lf 9371909859828724056118) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 47830836371475) (lf 954848888547205148) (lf 1130533261996294212) (lf 47830836371475)) (node (lf 94905178124558540946620442) (lf 8855220867485170778140) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778315) (lf 9297969755648862617644) (lf 778315) (lf 778315)) (node (lf 1135041811574325428) (lf 131955086458956) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1351843) (lf 878297596391964716) (lf 140754334629998) (lf 1351843)) (node (lf 680003) (lf 6715371534432717832222) (lf 680003) (lf 680003)) (node (lf 843811) (lf 7896026214343152943150) (lf 843811) (lf 843811)) (node (lf 141304358772929) (lf 16844423176) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 128104447402149) (lf 963877534855512118) (lf 140750642249742) (lf 128104447402149)) (node (lf 15638143177) (lf 7896125284738862252062) (lf 15638143177) (lf 15638143177)) (node (lf 13282160193960349040712) (lf 8855301945472603127860) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178801) (lf 90170355646478) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 747682760227078164) (lf 1106053)) (node (lf 90673421238059478307651620) (lf 954873085252239432) (lf 972859988790083606) (lf 90673421238059478307651620)) (node (lf 130306960629957) (lf 8855446048566051340318) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 1135006070466002996) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448981879698046982) (lf 3228021) (lf 1130511269750145062) (lf 9961448981879698046982)) (node (lf 7852171301) (lf 6641539521041959993372) (lf 8707836089169320017990) (lf 7852171301)) (node (lf 48934106488855) (lf 1008898681950814248) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856946281) (lf 116561118134336) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 172041) (lf 864777994370547742) (lf 1130537660177088582) (lf 172041)) (node (lf 8389140541) (lf 9371765730346996776988) (lf 8389140541) (lf 8389140541)) (node (lf 14832804045) (lf 7527172396562072010796) (lf 14832804045) (lf 14832804045)) (node (lf 1112522164304265398) (lf 1135039055815114830) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8412526037914533249156) (lf 1135014320024813612) (lf 882796790993436680) (lf 8412526037914533249156)) (node (lf 8412670172896167502018) (lf 9371720695450234617886) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 8855337970971087274030) (lf 7315726437) (lf 7315726437)) (node (lf 3482023) (lf 118757658394632) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 3359055) (lf 1130537656821645332) (lf 1409359877)) (node (lf 26941189316623) (lf 13690830915) (lf 140748494602276) (lf 26941189316623)) (node (lf 1843401) (lf 774711500119310376) (lf 1843401) (lf 1843401)) (node (lf 59930162339885) (lf 139650057355316) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 29139004465171) (lf 3539325) (lf 140754334040102) (lf 29139004465171)) (node (lf 7986405415) (lf 7527028272577902870556) (lf 1153056759033544792) (lf 7986405415)) (node (lf 135804250415255) (lf 131952670539816) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248952557) (lf 7896161336625625464904) (lf 17248952557) (lf 17248952557))) (node (node (lf 1279055281468424212) (lf 1144021518340046878) (lf 140751985139800) (lf 1279055281468424212)) (node (lf 4362592311) (lf 112160655638556) (lf 4362592311) (lf 4362592311)) (node (lf 6375989279) (lf 1144008871808450604) (lf 6375989279) (lf 6375989279)) (node (lf 141304224719085) (lf 123159664394326) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 127005338427527) (lf 1008913530592428078) (lf 1062958370958917640) (lf 127005338427527)) (node (lf 127008023044231) (lf 7527082316872943042590) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676901) (lf 8855401021365870575662) (lf 15906676901) (lf 15906676901)) (node (lf 3424531) (lf 85222083428364) (lf 3424531) (lf 3424531)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 1130531059885998102) (lf 2617319431)) (node (lf 130854635823270) (lf 1080980471888609364) (lf 1153052357631524902) (lf 130854635823270)) (node (lf 1744981) (lf 8855220874082240544808) (lf 1744981) (lf 1744981)) (node (lf 130307497500845) (lf 1008906378532208694) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954862087519248530) (lf 878296495806578716) (lf 138005219033136) (lf 954862087519248530)) (node (lf 450601) (lf 8855211860285916020764) (lf 450601) (lf 450601)) (node (lf 53332287332425) (lf 9297942734051098345516) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664576213) (lf 1135019264605536332) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15100797085) (lf 1080971124227833896) (lf 1130537662727225452) (lf 15100797085)) (node (lf 17114325167) (lf 9371909845535072895004) (lf 17114325167) (lf 17114325167)) (node (lf 1843423) (lf 139649520484396) (lf 1843423) (lf 1843423)) (node (lf 141304358887647) (lf 10402881544) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 7046766631) (lf 954870335466537012) (lf 1108015258624950284) (lf 7046766631)) (node (lf 57730333745161) (lf 100066161770526) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 819754093462863924) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 138004279394316) (lf 3227941) (lf 3227941)))) (node (node (node (lf 5033271307) (lf 3211625) (lf 972867689868099620) (lf 5033271307)) (node (lf 11216124835161333661736) (lf 16107044899) (lf 7969885260326791331908) (lf 11216124835161333661736)) (node (lf 121510599237781) (lf 9371810772940340330536) (lf 121510599237781) (lf 121510599237781)) (node (lf 69826438094895) (lf 131953610063926) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 118209782145171) (lf 1080949679992627228) (lf 1130537660042870852) (lf 118209782145171)) (node (lf 1548443) (lf 6715425576528734748700) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 7822239236948668891180) (lf 1810635) (lf 1810635)) (node (lf 69826975162455) (lf 139651667968076) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1351717) (lf 900827139401121836) (lf 140753998405750) (lf 1351717)) (node (lf 1728707) (lf 8264898036627138740254) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 9297978763947629002798) (lf 1925349) (lf 1925349)) (node (lf 1157564759124345024) (lf 137998641561608) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 127554691580068) (lf 13087719478) (lf 1108015258624950286) (lf 127554691580068)) (node (lf 99740291179273090748661770) (lf 9371864810638310735902) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282160193960348811304) (lf 900818886755680308) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3162419) (lf 16844718094) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1130511268542185492) (lf 1597573)) (node (lf 90673421238059478307602444) (lf 13422362659) (lf 8707745990788493377558) (lf 90673421238059478307602444)) (node (lf 61028197556239) (lf 131951999451166) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943787) (lf 8855401024664405458996) (lf 16040943787) (lf 16040943787))) (node (node (lf 1543675923) (lf 3252619) (lf 1130522264866586662) (lf 1543675923)) (node (lf 134702322573477) (lf 7895918118056491204636) (lf 1153049061244076102) (lf 134702322573477)) (node (lf 103367511432038939215151174) (lf 1144006672785195048) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1657386792662171752) (lf 9298122889031309770816) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1261056275651919880) (lf 918821190502998046) (lf 140750776918086) (lf 1261056275651919880)) (node (lf 8389107757) (lf 7822284264148849655836) (lf 8389107757) (lf 8389107757)) (node (lf 14832738461) (lf 918828887218683948) (lf 14832738461) (lf 14832738461)) (node (lf 1024123) (lf 1144052852273938510) (lf 1024123) (lf 1024123))) (node (node (lf 88858040197222780681601030) (lf 819750793317302307) (lf 108856349163528) (lf 88858040197222780681601030)) (node (lf 8412670172895966150788) (lf 7379481342685233922078) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 9298077843139431333934) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 129752774836232) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3277139) (lf 1130493676490096662) (lf 2483134469)) (node (lf 25841409253391) (lf 116553870327875) (lf 1153030367264423972) (lf 25841409253391)) (node (lf 1728595) (lf 8855211866882985787432) (lf 1728595) (lf 1728595)) (node (lf 139104396091627) (lf 7896071254737473241142) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5704687637) (lf 3441023) (lf 138001997414448) (lf 5704687637)) (node (lf 93696104730988573316399126) (lf 8855193845887406506012) (lf 9076870070726705397868) (lf 93696104730988573316399126)) (node (lf 135804116066455) (lf 139649252048936) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913395) (lf 117661166649416) (lf 7986913395) (lf 7986913395))) (node (node (lf 14832607389) (lf 783718697226534947) (lf 1130533264412213352) (lf 14832607389)) (node (lf 4228309023) (lf 963856087936253980) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 9371900847131911159852) (lf 17114587351) (lf 17114587351)) (node (lf 9445872513900345131196) (lf 138552827412566) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8486285992611741450374) (lf 13087653934) (lf 140751984590856) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 8264952079822667284510) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 8855446057362144362542) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 90170355646476) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764852231) (lf 3408225) (lf 1130534358420930582) (lf 4764852231)) (node (lf 35737416622121) (lf 1144030866671910996) (lf 140750642249776) (lf 35737416622121)) (node (lf 64327403610133) (lf 6715425583125804515368) (lf 64327403610133) (lf 64327403610133)) (node (lf 8855504637150434525356) (lf 1144014369366589494) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1237015) (lf 878300893853155356) (lf 891820488761327684) (lf 1237015)) (node (lf 532521) (lf 6641611578635998052380) (lf 532521) (lf 532521)) (node (lf 123709622509781) (lf 7379508371979579588652) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664461493) (lf 116561923440716) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1581213) (lf 1134999473395925027) (lf 1130538762238869612) (lf 1581213)) (node (lf 1441187619047702576) (lf 131951865233436) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 17248821465) (lf 7822230230848925761582) (lf 17248821465) (lf 17248821465)) (node (lf 9445881521099733975230) (lf 137999849668635) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57727649128485) (lf 12080930868) (lf 82466593488910) (lf 57727649128485)) (node (lf 119310502125765) (lf 7896071241543333707806) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911047) (lf 8855256909476329340980) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 138004682096652) (lf 3211559) (lf 3211559)))) (node (node (node (lf 42333143932933) (lf 3342697) (lf 1062939682415673380) (lf 42333143932933)) (node (lf 92487031301390908245950482) (lf 1135039060579942512) (lf 1153030369411907652) (lf 92487031301390908245950482)) (node (lf 134705007206597) (lf 8265042157312772997160) (lf 134705007206597) (lf 134705007206597)) (node (lf 140203907735783) (lf 8265042170506912530496) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118209782145159) (lf 13087506460) (lf 140750642962500) (lf 118209782145159)) (node (lf 1564827) (lf 8264952078723155656732) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 100067101294636) (lf 1827019) (lf 1827019)) (node (lf 13798700558169410289718) (lf 14227767374) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 88255274414891845003001860) (lf 94563234840611) (lf 675621309442588680) (lf 88255274414891845003001860)) (node (lf 46734412128261) (lf 9371702681051725103134) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925351) (lf 864786791201767470) (lf 1925351) (lf 1925351)) (node (lf 1157563658807279808) (lf 137999715434504) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 3154485291) (lf 918841539252813888) (lf 738671705970737172) (lf 3154485291)) (node (lf 1679437) (lf 10603839518) (lf 1679437) (lf 1679437)) (node (lf 132506789388457) (lf 918833285265195060) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359035) (lf 118757658394638) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 1130522263658627092) (lf 1597575)) (node (lf 1062952877763674276) (lf 112155421147203) (lf 8781623039076013375510) (lf 1062952877763674276)) (node (lf 12322848423038629232654) (lf 139648580960286) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68727060930667) (lf 8855446060660679245876) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10134659219) (lf 3187075) (lf 1130533259983028262) (lf 10134659219)) (node (lf 846776247694688404) (lf 9297870667660967264284) (lf 1153052359779008582) (lf 846776247694688404)) (node (lf 119311441748167) (lf 8265105207707556298792) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192107241) (lf 9298239982621621616704) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 221203) (lf 963857187447791646) (lf 1062968269717995608) (lf 221203)) (node (lf 16980123837) (lf 9298023790048298139676) (lf 16980123837) (lf 16980123837)) (node (lf 6510338135) (lf 112161729380396) (lf 6510338135) (lf 6510338135)) (node (lf 2056435) (lf 123159530176596) (lf 2056435) (lf 2056435))) (node (node (lf 100617059377319) (lf 900815593925050414) (lf 891820483057057800) (lf 100617059377319)) (node (lf 56630687883271) (lf 7895990176750040891422) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852564517) (lf 11677581358) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 134150821412872) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 137998776008726) (lf 4630814725)) (node (lf 91277957943850287122169894) (lf 123158389325902) (lf 972868784883105830) (lf 91277957943850287122169894)) (node (lf 102158438002440724053245970) (lf 6641611585233067819048) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 130307900154029) (lf 9298023804341949300790) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108525670547) (lf 107214061027363) (lf 138004279394352) (lf 117108525670547)) (node (lf 1107989974220161190) (lf 6420241642551826022428) (lf 1153056760375722092) (lf 1107989974220161190)) (node (lf 9076770979996205891734) (lf 7379481350381815316524) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443662547) (lf 131954818023496) (lf 16443662547) (lf 16443662547))) (node (node (lf 10551960982613777399830) (lf 900812289282998307) (lf 1130537662458789992) (lf 10551960982613777399830)) (node (lf 8523341855) (lf 1134992876326469660) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 9371909854331165917228) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 9372026976508780085344) (lf 2089087) (lf 2089087))) (node (node (lf 26940786663461) (lf 878307492533633076) (lf 1099008059235991560) (lf 26940786663461)) (node (lf 57729259987013) (lf 9371756724247253647390) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 131953073193006) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 10402267148) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79187223900077411688054791) (lf 3514795) (lf 140754333909014) (lf 79187223900077411688054791)) (node (lf 62125695672361) (lf 1135024766928781398) (lf 1044953867785797680) (lf 62125695672361)) (node (lf 12544308436063486623764) (lf 9297969753449839362088) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1957999) (lf 8265105215404137693238) (lf 1957999) (lf 1957999))) (node (node (lf 3691241495) (lf 918820090991370268) (lf 1130522266879852612) (lf 3691241495)) (node (lf 1007677) (lf 7527055294175667142684) (lf 1007677) (lf 1007677)) (node (lf 123159866687700) (lf 7896017206044386557996) (lf 123159866687700) (lf 123159866687700)) (node (lf 1135041812513980596) (lf 9371909871923351961676) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 303139) (lf 1144021519011135528) (lf 1130537662861443182) (lf 303139)) (node (lf 1597507) (lf 139648446742556) (lf 1597507) (lf 1597507)) (node (lf 843877) (lf 98967723868206) (lf 843877) (lf 843877)) (node (lf 141304359002337) (lf 129752774959212) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 3288670217) (lf 878307492667850806) (lf 140748628738062) (lf 3288670217)) (node (lf 128107668906183) (lf 900806792127774750) (lf 128107668906183) (lf 128107668906183)) (node (lf 15503777959) (lf 7527136372163099492404) (lf 15503777959) (lf 15503777959)) (node (lf 3391789) (lf 138005219033100) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9887797112474035109892) (lf 3162479) (lf 1098968479434702884) (lf 9887797112474035109892)) (node (lf 12282388627) (lf 16912449603) (lf 8707908145663846449220) (lf 12282388627)) (node (lf 8117540287063797563540) (lf 9371846801737359360040) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140203773452463) (lf 9298077853035035983936) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963870385950048390) (lf 1144021518205829148) (lf 1130522267014070342) (lf 963870385950048390)) (node (lf 2056371) (lf 7084369465202851627036) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 7527136367765052981292) (lf 2056403) (lf 2056403)) (node (lf 135805995245751) (lf 14362001486) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99517145063557) (lf 963877534184423468) (lf 972859988789870600) (lf 99517145063557)) (node (lf 97926681115941660810297348) (lf 7084324430306089467934) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 105564793733166) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 16844718088) (lf 3219847) (lf 3219847))) (node (node (lf 11745452171) (lf 963877535526600768) (lf 1153040261795479572) (lf 11745452171)) (node (lf 1495254455082893380) (lf 116558836432926) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1080992019110461608) (lf 8855355988668131672116) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3522875) (lf 138004547862542) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p39635 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7e4974865ca8670da4a19543b8d7a1cbc36e54398f6a1f029e5c201060d20469e58810a86f00cca0a5433808650caa1ac1610b96066aa19c3e5072950c61178198a85f0d8c0b085cb03360e9c15584890e1d50b64109421033150ae1b185c7091a0e9aa14c55b09c1509e007801f0b6211c41ca5425801e006ca11c4730199508642987daa83f163c2f644a98afe1a2a251c4a90946141aa0dd41b0bd950762f683a528374ecc436541984620662a0bc72f0caa15fc36e541586c21674229837e89831c2c33e858a897f12fc27a84c0a82701949a45411888212f2a07c6bd0b62162aa06c45506fd218e1b4886287630ad41d8540b8b8e12541d342c590a61e72161c2c305e60b12a04c5a50c054e9e0af93a6876305841d854078fb2501644b87aaa80712b41db54018026003c07c53ff801e03ea1d8c5bf00b2066a154c36b07610a9615482eb05494ff608e87190a460cfc3a392d1027d4c860329320a7f712ac1d846e787c6169c2fe410189e213ac1a5875681fb040400d80fc85a30b4437353f9866614949c846e785ae37a2370c09f0195197637385710dc1196632e856f0cb14fde17882e90ebe1d629fac8ab0fc322243f053f38b7a17b29f8c1f704814fbe2da8190a7db11a428353eb868e0af29f4c09f01f54f9e400887682eb057c01b820d02e94f9604f80d0a7c7031c15148bd8e3a1c6c3b847118d7a1b8a386c70d0af21c42452c2e7114a228a45bc34326791ffe45e82e7101a1ffa3fac8b7113a1fd29f0c70b0e120aec25d53df88861b12446c8a111194f760b581fb00514f0602893c0a7b70abc0cd53d9803a162a9ebc5cb074b0d8c1d253d586c601741d34891910222429e9c279060d4f46177830104394f3e0b485d90b154916027805124894f3634487968f9b01ac3e693cb91421e623f5c8970fd54f262f593c783324f16344886ca787227c3f353c186c60e9440dc06b1036227c3cb53bf83f2091a817c28d205d4ef622d88a9107f227441f52d98e2e4b629ddc58b0e3e1b0428353b987ca17f29dbc5cd0bfd229645987f68f1722943c593b590ae15121bec36106f94ece44f881aa7630abc63153af82be05d29d6c2470d094eae2e685fc8d7f1c7c35f53a98f4a1f3a35fc6bf0a0d4e9e1468595007605da9d2c593079217b29d1c6d90e714e8604f80cca73f14ec1a88758a7234e442a2539d8e3a14dc3828756a737047419b80df027d4e6608e833b011a05029b8c33126e14e5e36a86cf0b154e5618b86310e554e4e2a3939186ae217442f8808a71f0d143ac47c38f1a1f0a39dc5150e75035638d87390e761af42d5858a819f033c00980d48eff010c1c8477d801a1dfc3be538d8c2a0fd21dcc06307714e2e2a3874927134b3c42a47b1913a1ec21dcc36b096e176c1dc5387869e1d6a9c2c5a7071d4e0e2d481e70c014e0634985b90bdd4dfe2ca8174a6af0dac9ab537d86961d529bdc47509bd4de625583b6a633119c23b8506801300240009318a6ef0a04183537584f20afa9b9c04301a14dc61878356a6df008407d536d813e03fa3adc71d0eb50ece1b583b2a6d70da40b3804500514da62208506a6cf07e410e487f913e21fa9b2d0032002141a9b1d35f10dd4d862da80450725205e4298816a6bf22843e6535d8d7a1c3a1d9c4ad07b60eca9adc3dd26b317449a75357895a0f6c1db535581420c1a9a9c09f0fa7010414e80d08f131e243e94073825201ca98cc5930bda4c441bf47bfa6321efa9a8c36b07654d3e1b583b4a6930dac9a4533fa67e1efa9a6c65f049922e63c787c48e4f1c5c3934833917220ca9a5c60f0d0106ee38e81bb0bb217743ad53498bbe0ed29a3c5dd03714d160b481baa687029407c5341813e03e2417c82f267f22cc42a40bf818a02fc014533d83f2093299dc50f08fd4ce61b583b8a66f4c6c2a3533586d6177c1dc533382d2177c0dd533183f2191c111532f88821212996c8130f4b225c3d2532b8ec23bb2994c8b3105d21ee44b887aa64f1af436e53258e361cea991c8a110214c862ef81b8908322cc420531f8f6a215a3c7c78f10651f7e45387dea63b21542a3531ba5ae215a98cc8b311451e363c68842a62f205c42987d0a62b14542085313863a4bc23aac71d0ea94c4640888a110dd4c3e3078654916322c434c530d8baa1a02985c1f904914c262e785fca60f07e4327817d043d181e2b6870a8c0b18142b68606a60b15e42bf8680a60715b42b78680a6031e4445652ff8c3a4bc297ec69b116322c44598882a5f70cfc5e152f98d32221e3c78886a5c70c5497152f78e3214b43308744a5eb0b1c17d8250a5e705ac0b68306a5e307e411152cd8e32198496652ef8e360ca4328873c8e531c5c39452ed900a1ed645387b4a5d707e4974c17906420872973c36d06de141a972c0ab0d8e1202971c6270e554b8613c92df83f20c84183412f823604ba96ed2d71009218e2d8839490171f2c344c89f0fa91a1e34385770d111e4e3c9880a8ef71dec431856a9173222445c47e391661f8a96dc44109014b6634c872b110a4b5e45388a4a5ab200c969c8b30f7d4b4645d87c790be1f1a967c8b311614b3619a852d0e924b2e1ab88b11166200a3ddc5210a4a2fda3c8c7910f754b262908546a58f046c186812ea58b04742928333027d4b0e12d86650d354b0630d83010a0d) (ReplayFast.packedGroup 6 0x4f22a50c59d06fd527e06c808ea93b521ca1083a6a92711cc1ca548d98ea03845b45485845e06629dcc5cb045e4ee23c0c78101254f1e11793c6a90303841d454678d4a17f2a2dc5cf28cd512e2af837c8f0350143c052cd84c24b322f8c5f10abe17baa24c86d0bcd218e23d8862a88b14ec0a4543187e601ca836d06b20da141a97ac34725e950be056877ca85b015411785bf0331505e2c985eaa7af5084a1a4de58b4617f26eacde5059a37529e2d3c527ad503e2c885f0a81716b41c95407a60a1c229f0d30527914f1e049940703314f1641187dd03314ee6a25819ca7470aac07e53958bbe0eda9bfc05d285d4b8e2d59416814f4b9c05344c18baa1302960c5dd27c122ce2df93c4914f163ca2248a18b7e4f1a44fc5bf291922762e1942c8df3016c37c489980ba516a0ddc1690375222639092c091030184a42486b878651f2434c04b2901219e348944890bf013ca18485d86d2503a429c36328150b461aa82d090a3057c9bf484f8e2e4e52426c71b2745212e2d393b8828304740a0472d8e2e1cb20b9c15f02e505de0af81768263046c098412d823604b21bcc36106f10dee1b0837a87030d841c04143823a050a09fc11d027d04f608e813c833b05840ce419782c2065a1d3c363074d06660b081988e8f1c643a347458e321d12424c71725c50e8e1b183a287530d8c1d4472b8e2e1caa3a4c7190e9120361e494928f9320343e447bd901a1ef23fec85f0ff920b642f885c9003217c416479590021e523c3c8010f0d1e7e400879e8fe7214c3f9478590a61e12410c85310411eb642987ac9057222441548259112209204ec89d01391fee45387fa8f5f229c3d74829914e20a2413c8b3104d017e459805e8fe322043f8478391021e0a423c88111311e8e45087a28ff3227c3fc43ef913e0fba13bc89f04ed1de644f87788ad721ac2b5483b90d215aa41cc8670ad513a642884e8906f212c2744835909a13a2413c84709d11ff642784e88ff72124274443f907610fa3fcc835087d1fce41c843e8fe320dc21f43ef904e0fba173c7fd05cd1fbe3fd82e68f5f1fe417342778fde09da3cac7f304ed1e0e3f88276813b1ebc04e405f8f2a017a006c78300191e063c0800c8ef31de400647858f0a00323c3c7870019526e2bf8654a933175c154546180ae5182a1ac05d2869226e1e2889aa7df059c9f753df8e3e4f7a0bac59b02e94f5e02e93d6a7ef14d49fb538d86da4e3239dc71b0e754e662979398a74f076c9d3477f86d21dfa9c7c71d271d0ece03183b2a70b0da49c2535780c64d5a9c1c5d3270502a609380a88d8b1c7c362420382d6080a3a9c71d0ea51d5e38e87568eb31c743ac41b782d206da0dac16903690fd61b683f48273048c09c419182ce06420c7c167031d062e0b3818a831b059c0c641b382d206ca1c8c36907210e5e1b483968c371c8430d47398e361ce239bc71b0e6d1cd638d8734876f0dac1db428582da0a12226c36f0899052609281488e7b1c6c39e549786321ca21c9c36907250e3e1b4838ea68f01849a3546b8bb651aa9cec34b27394e7e38e939ea6670194999536186d24d82977c51525dd522e17d82f5057d506e014857b036d0e862de836328360e82421c4410971089e1e48842833716fc0b0948b0335088611082ed044d525634785e6a81b0f24a065493807a50329e2c1cb278952462eb934ea91f183c32952e1868e4b82a42c09f29091f7640087dca88b0784a22544d839e5132a42c2bb01fd4f1e0e58161270208c49e353c98baa52129e2c16104621a4c9e453a5a78a17aa421c03d274a4c44a06449b89d2210c24d548d839e4f6ca45d3c50bd94d1e0b482bb268d4fee2ed93faa913215c41ec8a71079520e39786dea81b0d842c9940ca7db0d8ca4140a78d7e141c053844c88f311e49f6437f86c20dfaa43c161033551360b085bf289950b60b09461047a50b2a42c74b0e1150ee2d5943aa907123c1d3541982c25062421c843113a212aa40c5bf286151fe2c985b90d2617aaa3ec59127e551ee30794798e961a02a3bc6110a0d51d643a879d90a61e74035533580ca4cd2a39c60f28e31cbc32953e78f3e4f9c2f5546fa7ce1e7aa22c6950bd512d625a9444a807018ca01446588ca141aa36c5d1076b0dac1da546b86d6018c25b83b6a8d3143c24043b587760ed29c5c523271521e645088788f4f227c3d35449841616641fe94488fab1f5413453c382c24f0aa19c5a708e650ca3fbc8b30fee0b9aa18c161039250c2a33c6bd0e11519620d945728c1516e247945aa8c7168c307869f0cad51862e1841b0749517e04693c0a8bb15fc342545b86c607342e5945b055a50d2990c1692641512ea038092890f11d42714483890613b4243489780ba512a3d5c81f112e1eac047439586d20e52a2dd421074d51661d294578126501440f54558ade1a12a29c5cf0bfd514627e84f709714f0e0cc826d0fab4f0c3ea544f85da091aa26c2ad0335512ea15942127b705849ed54498c1218d2a01c5d106d60f7ca0154478af615f40145421a8422082a22c4b10a0d4de61b585cf07be4de244dc0512855219645088650ad51be62e383632816125441086f910a6226a0dcc1690371224e37b888b113e224aa21c161009e4f6e2e493daa883183c32b543f86c200cc1bf543d8c1e1a12a0bd4170e5e)) (q (ReplayFast.packedGroup 6 0x284142515780621f34aa251558b9a1a942ff51518a6a1d5a431c6a70c011fbe22c94a0846f1224155949c81471e743ed409daa0e028c926950b013a172c2df929b2562018c9ad409d846e47048f7804b013a4a14019806b0f2e1a24051924d290a49a211bc2370f2e1e9c34487992382027494283cd25620f2c95483c12536500c911803306c2028c926816123de012c93491cf045e129603681970477023c072877c846f027494291c1079a4ac401991ef0096549204ed1cf22ae010c051924d23de470404e92b103a216fc11d88632576164411b92a9079e17bc245d46f0bd908de04e92b122ae010c11d886325761644051924d0b7e47040e891ef00da11cc1ca83910b6a0fdc91d848b0fae08da245d1c1005a1e8c9af807f02ee04aca6a423b877608ea13ac57928b908ee051924d238247bc04e92b10b7e07442f787970d1208de42f9268813b0f8c8ab943325524704902929b078a028c92685cb06c6169c25285cd23de01b4016804301560584025915122aa0e4c1fb86a70c0206f42f787990f2e1e8c3be86892766020403f8199286a4fb41d38315046e08ec13a848b013a1fba902d15707b250cc95491c126b2018c0859222a2af544c8e05153805e0f2ca764173851a05ca3e9c5b52a651dce35386e68147470493481df0ee648ec01880a3256247bc02595250f324d7c08a810f25524814a1992850b4254048e74773a382028c958915722a6079ca8595352a191cc62da804529cd09160db92e1037104ce02085b3053a063a051d1c124d2078c09991ef094a1764025915722a6536c94d8065076a524c942803300d61e64991935f26724d3c1ed92a9281a505490292bb257e1f4c04f80a3014212f43a7854d0d0e091412183070e620d6c3b947d38b264704019837f089e078c3e9923b2a8a473aa49d4db253647048f79269009612942ec8065076a47040f1949300d60b1443a85f107aa537aa49d1c1005600c4017923b240a16d4a9d83d72925536e8e095372552548c94294db005a473aa6dd1c1078e16f48f7804b24d2078c035879727660e9c24483e129b5548ea9b92a90b7a47041e3926903c647bc02580330b2601ac3cc879726464ecc1bf83a7089e122495f855709bd04ce8e091ef00961a3409981bd2a4654f4aa0929b2a764704025952f247601142da954707c20e52aa3d1c108e6544aaa0d53d2a820f5ca9d55458b2a5402aa1c5b5008a0e5aa9ec1bd0d1a470494283cd006654f2aa0c065094a17649a7553f87b64d3aa91d523094904ce8f79269094a04cca91d2b10d4a4afa099c68d238212942ec804b03c6548c099923b006254bc94d934f077654f6a77806a8267470409995358082544a099c4a50bb206dc12281b9238254d417582c1021e4814099829b0dc153be16294eeaa4747040309522aa6b12942ec91c122ae454c1228243060e04249118061057206e2a97c5bd078e00c42ca9530aa17542c91155158afe15bc37152b78b2a16e434994f12a0117be016804b00d51296a8a92b1256e54bca9a82c510ea129495b9515256216e4a8385eeaa6b4704a9a804b23dd54eea9b92a8aa7312b41eb9394aa6f04548e05535894a47048e7802d2a0e01aaa99c045072954c69f3806a8eff4c441be44a58efe1294911477faa2a4ac48e083c725360f3c1d992a8894b0eeca8a92b123820f1c94d83cf25520f34942915722a6040c90284730ab21dfc26e84030812127e252849f0a0d54be3499268aa5b164c41a552b88e61dfaa94c04310c520d61bf837d087210044158834a9d3079ca7454198b8a5062a8ad1ef2a2a473aa93c5c510bd5476147951caa4316942fe5515a38249a495b82350096541c016806d2a4a1e5c3d3809308365454a905525a38201ac08a8109021e4aa49119205280650cc94d83c1250954868e09521256d548e0849222aa43106c084929b2446547e0319358aa2317140169510aa3b167c0bb551b87c61802a8cc3f10c35545e13c82c0aa2b0f7494d5513821e4812a88c23d00d6543e9e68198aa1b0184a74550b82124702a84c5df036d541e8e081df24d1536ea6d84e0aa0b1de4a81c7a10101540601b8207275d53fe24483a880b301641569486a9fb20fc41b5363807e0efc0bb936327e55376a6e886ea9f709e41a382c0a9f315b49a754f78ada0632a7ac32125e153ce2d4818ca9e34d7c43785eaa9df21d42f854ed88aa0dfaa75c055045e16fc9e154df8d26537aa33c5cd28cd53a62e985a929cf06e40db818f25c20632a72c5b5031d538e17a8222a9c316d40c654dfa9224adaa6ed35f02ed536e2ab92bea9b316fc0e88198a7c31d2c9f0437b807a0deaa6bc349058111962378464a9ab0a1c06753ed80b64fb2a69c5dd05764d7240ac6b7282a1bdc4238814a9a321542a254cf86820d72a66c5450ff6215aa2bc05728c208d4a2b54cb84f20a7aa64c5dd036d21ce37b884710e5531e14093dea98b08042c554c388f60e5aa0ec5bd0b265072a60c5770ca552fe98885e6a80f1754a0354bd81b21df2996c59900da00e41058081265a0df2a5dc4cb1e61527e3d3949ea97304eca5bc53f02b952d62e685a30d3e17faa59c5a30bfd0dee22a837aa9630d2c18354af8a161cd2a56c7b5258d52ae2eb9338a89b0164a2654a98a1211fa42ec60f10b9529e06080a8a94b16442f654a38d7a) (q (ReplayFast.packedGroup 6 0x24c40e290bd0d4e546a4b9d063041a049c094897307fa42c41b4802902d215d4844839307c63df40f681c31261574e7df90c105de0c0411181270252059c9b595d9005242c40de836b07fa166401c90b52bbe0df440c8f7d0f3e574aaefc3c11ef9576e7dd8fab1f6e08bc1048962abb3049c09495deab9b576417783010446573409381292bb608241058fb702ce00a41058129024e08247db936b09e614142088fbb06020bdc1238fab2bce08bc31889a4abcf16042bd8fbb06020bbc17b84f3048e3eac342822f0d524c944dc55df831a059c2b98028abb70bbc18082232b9a5764aed84f30a0a1044aef4973824e04a44b989750051577e180812705ee04a4092824712c6579401489791202577c4b955e5824a25ec4ba89032bbf02347f883fd1f55576e177830104465734093812906d24dac01495df2bb55786af081bf03aa3de2af0d06103923dd2aefc3e303da24c4aef81d703964182aefd073037e4262aedc2ef0602088c094812706d200a4ae695df2bb615f42ba81bd03ae06fc4319098abbf04a4093936b20c204a4093836900524dac17b95bb1fce08bc4b155db8252049c1b4802912624dac0f685830afa0c0417b86a72759576617783010446573409381291fa24274aed802902ce15d42be9077040e06fc49895df21ca0f6488295e12bb21f5c9af9545226a578e35385fcabc3059c1f181ec87b34d3c1ec81ecabbf0bbc1808223213a059c83b81bf1fa2081c49892850f961a24aec910526b607b2aecc5cb00ba5762aedc2ef0602088cae6909d1fa20da41b590e5220a00e42e5805d2bbe41dc10385a1037e4ebcaed87caabbf42741b5910500ba172c1b490e5007215cc0c681bd1f2e0f04aeec06b0f2e576e34495d9a90a3ff2aeac5e103e15736093812902d200a41b4836b0ae657347e890e5220a00e4aea9077031a06f40f38f97226a0f34aebc0510b7a164c245806aabab573c0ea8f96ab9f0da487285a100720dac8828f970782573aae9c05100d55736279850506d210441b589670412166c4ba95cd1f863f1401f95d31f9a1a542de83bf03ae53c442855d389e614141b48411041225d4ae685d905de1a9c4c38625131e1cf4a9083e71eca574608a8fc8ab9b08242cd857306d60da42ec82ef09e600dc1fe90d72b9a438435389870c4a43dc4c7873d22aa54840de83bb1f06573e02891eeab9b08241b48695130e1aa487b49678ae60dac1b48967041625d41fe906721ae06340f38f8321c20f1c34a95cb92de10c44c34967824e048c7e18fc51f6e16640c681bd03ce3d947e68033079a1a542de85eb10de4c8c1bf844f021e03347d748b39faa3f442c782ef0602088c7df812705ee04a47dd82490462258c1048fb702ce4dac0148fc306d63f1402e83bf1165258e093812912ce258c01455c984123eda3cec875006601443ce55c780823d940878fae827b038409e484d8a220c9442655c58342068c99c55c380f604c2415c07b026220ac20055c18b5a16ac23e55bf8e4256f630a8506ab7705ac0b4824681db03b40798028ab73148c38c811b0ff556de25f84c30882138aadac1a703d9566e14e959aab6707fc12655b18c8218dc2c555af8da21b5c2c54e998a3e148c74c55ad8af215b437155aba63e151aad4d33f0a91569e0a08217a67e1512108c21705b60842a20c6a3288156960cf824aaacb1c5cab255a38c220fd2ad0c32b0e71567e21c84c908bd55fe28c957eab3b0bb417481a1048d566e2d98190849f14dc3ab424b849e0bd412555998f16213aacbc19f05851d8e3b1958f8cf6563aab2d5650e5556561a3819f2b27522c12455918b520642ac7c34f0eb106d62ee81b4ab1b1124054558b80f64742abec31f264922a6abe88a8ab13198cac3c33f0a621d22ac2c5af0319552e055954aaa930954aa447e58fca0902ac1c06103651f963e387e4ab0316cc2d7873caaff0cac992440187da1002458c3350cc214b4458557d907e117aabdc1ab27d555e632186390b1555de19a8746aaab14b4aaa557586261b24394555b8a160ca429a875f06964c943ab87590c7a556a3b4c3290ed155ce0fc834f049955c6297833f2aa955be2e985fcaadb198c3a4556b82f207a2ab4c2790545559e2d68394aacb1ff445655638dd2035c16152dda5ba1caa400c80107fd1fd63fa8746aac30fb41ff47698a161da2aafc5b1072555762ec81b4aab7175406a5559a59e1d22aabc1ab048d1da63b49546aaab19843a441438a5e02340a155538b5e063aaa8c3190c3a1caaaa7c1792a9a1cbc10f554d82f20a82aa5c6c70545108e1f68422aa93198c45855478c8e4c92aa0c649044522c64588748aa7b22e421153f58c4e21249fa820eaa774b440a055378bb60aa2419c833083954d63378748aa6702cc09755258e9220cc211552385f6087aa89cebf09a63c8aa86c63116b1118e231850685131bcc3a3421585120852a85c5d3036920ae41587b890032004456550787ea141aa6fc21d29b707f4329549d890211f4a49c0432815517623a865ca81b035c37482c0a57f067c12352bb999619bc6a552b18b52062a765cd291d9601ec59d52a999220234627529b80c64d42942c5a12a014a0e0e99500a4d316948aa524d8b4a169c941523b807e547498b9414a447172c0cc520590360e9a8f7c7cd2a01473e019806aa383) (ReplayFast.packedGroup 6 0x82c015806d1a3a43b48708045008641cc810815f03aa05d48aac7cb0f9e1de43d280ad00f943b61e0932c9a3b1a542c781e3078e16f49f385ee99bb337410591010d2a347402186329a3b1414279841121ae0ff41e68d1d0862343a816c3fd079a0df266ec50509e6175c9a783bb07aa104466e820b1fe23fe41fe86950862347266ed32d19b940669e685ee99bb438434a81e308af53bc2f7426f84de07542cd95010fa20b1404383d900564d6c22b91ef0bde259e0288ff488af1a9c17789670b9a082c180822308ae0f041e28cdd21ba010c765c10f2039337666e90ed0086043c8164cdd8d4e173427982ef0e7a05bc28282fd05420a3c7658cd91096104222bc2ef04160c0411184570a0a13cc425841121ae0ff468f4457a21a05bc17784f305fa140487e83cb21ae010c153901909020a4c22b8cdc92cf07542cd95010f9e1e942e6820b005616944b38081000e47bc1dd95e292cf00ac4b38cc18b9a1dca4b3c3fd0b361734353952103aa0eec1ee91ef00a2435a137c20b07b20bbc18082230a0a049c279812904de33040f4936b0082104468f83fd12cd3b2e671862519cd3306137820b010e0bbc18082231982578476585a522aa4212765c5cd0a0a0bbc279873d187642143528c370c4a30b420884290b4e1802660c08705de0c041118505024e13cc094936b0b52104410581df1d9509be105808707b20bbc18082230a0a049c279812903be3304137936b0b521044765cc2d22aa0ff487b426f9fce01b41374cc183ce021c10583d900563f9c03686a719821e643d1808107fa419c1f18eca9983012c0ef802b198201aa765c3f7086a1574842426f83be082c0158ecb0f321e8c04083fd04dd4cb61fe932c90fb21f440b837ca6f31ad43bd5345a6be1fa2459cf83008a3dd2043c30105ee0934043466d87ce5022319c10f203109be8338043021e402a043c8b304de18cc7ba82ef0602088c1ec80870d22572433681f31d961e6c3f589331fcd4aee29295a69d9700ac28284fb09e61404660806b00a2013408a906d206a500c8374cc1821e0454084900b20de40d4021940320ce0f04835466d984608d47f346339eea06f4af081e3036e174c839426f916609bc0de95e103aa075c0db85d31f2509be33682ef0602088c1ec88b3010e1824ae486910b3605d43e7887b0c6a1fac319826f07ee57241778301044633041aa8123024a10cc0ae4cc186aa1c8c09184fb05ee3b2c95d87590aba1dda336c2ef0602088c1ec88b3010e572427984fb0a0a1404444802b1f6e3d942cd81d5275e1f2c3448cc10cda3eec4b4c04f283119b630486911f6e166c01581d5275e4d7c43787cb02be005400b82ef05fa57347e685d3268a19b47e1836112d21dec35a858b0b4a17dc7ec82a1051e338a4b4c5c10b863f747e293792ba119b67db815f002a005c17782fd0086169c7d7829f0b160a3435a896919721dec2e0866d1fba1bf467455cd8b7217ac1e683c7079e3f0c7e28fc9008654e47d781031f6533061778301044657346114933846a09a2043d5c920f63e6c660815f1faa00ac282812309e604940ea81751266308c5518b630fa2021c8148043082243a41fe8c2c810f3f54800806d010e02b43c24cc19faa06f40ba87cf0f4a33040218f9b2b8f043c8144cc19faa00ac28284f3024a104487483fd19822e0428284fb09e61404040808326c922ce1ec82ef0602088c2828127024613cc094936b0082104445990e91faa3e6c81483fd04162b1cae3817f01663362ae3cc2d0392078c8509139201f174c0db48b389e61414094812726d610441ec82ef0602088c45995c70416403c1fe8cc12a36330427d82f7036e17743ad8d210cde345a807c20b0d223e0c4b9908d036e177c2e990d721c20f1c0f18c2b086230da4b9c2310392308a459c0410252049c9b5802b02fe571c4598f8312cf043c80a496389560b02459c20b02460ff42cc886719822b1c66c887d0462205c1be83810176403c7b681e7079a40821ecc2ef0602088c282812705ee13cc09483d912e6059c0b7936b2bb2574c014841106d6258cae7820b12ce3f547e18fc51f7622cc124869104623f344d885fb1eca0f044d155cf86d613cc28284110602048c17b8fd12292439488295cf0492427411889a500f6234aae7c5c3007206f40f38f97226a0f04028806b0d2651bca0b496385de0c0411189732ba60f6417b95cf2292576c1268962abb708d47fe55cf85de0c0411184f30a0a04a4093897326d610440b380292ba605bc1ec82f712ce0924af2497387b20bbc180822305ee25ccaed824d2b92049c09489632bbe57948a49077046242740b480290af606dc0de95ceabcb258c09381292a3605a401483692bc9577e4b18fd52b9b08d47d555c9ab9a57247e855db92e60f6417783010446141409382f709e604a42088369005205a4124951b12c65734aed8fd0ab9b081c1059076aa37546c11a822f2141546e28284fb09e614047f4897984624d924b9c3d905de0c041118505024e0bdc279812921823efc862906312e608342088369005205a4124908912c6240611e8fec87b30bbc18082230a0a049c2798129024a57348608fbf2ba6418c106897308220da401481690afa2404844951b037a0f640ba90b50f96172c02e8689033225e40468fecaa3705a4844857d0aea)))) (q (q (ReplayFast.packedGroup 6 0x4adc9af8f9b10de04a4093936b1eea075c2ca93f31f120f54a4850ed88165102069c3d901a60e12854d0ed0bb2175485450eda2c2177485050d180a20e9a113c1270246010406640d38b26049c09181e121a217b4113886f26464d7c08a8f651eda00e4942837f282a3dd42278f9f00820a7406950d183c216dc2dc85bb21da21bc86881150be2183c7d1868d28f23e9a876c5bf0b7a0784093812926464d7c40681151eca3e247bc8f6d250a05a47ba804106d600a2868c1151f3542b67d1947b1f4d343e687915d22d251ec8b54d0f8b56343c8b0947322dd343e2d586bd2876459485689718c1e4f3a1eccd0f07b122261b4836b07d1206685887898b5a25c221dc5bb0bd90f661ec90bd087607947be443b87b242f4444878921720e1418082ef09e620641dd8f7d079a0f1c85890b5008a010c205821d20220e3c238843b0aee196c32b86af0e713f660938125095a03ea40cc3d9217a222401590b91efa20647ec806aa193061410e4fd9858a21d43cc935f1fb242c42c985ed0b7216f4862866d21693f66022804320c64e9c808481980a2013c02690b5211240f42ef93568f13222401590b907b242f41c2858d0ada16b42d785ab2162418c8648fd91efa011c1e690d1089e0dfc40c87892a39434685e8f7d079a418c09190d10fa253540bb50d1858a01ac028804d216a4d5c81e4fd983b6418a444c129024e42e4444802906d642d41ec90bd070a3d3c85883bf1efa01442c98fbf00723f64227837f10321e7c4a0c1e500d524c60938123019922261c28f4f21620f6485e8fbf06020bbc0b3821d11120f347be4889a17a059c83181692112071409181ed128224c444488cc9fb3049c0918f7d021e03348084f4f8b5a0f844b8c40b07250f661ec83ef070a0f944b849438d5a17f2444c07b0852250a1f7c1270252511a1ecc3850b463efc18082ef07b242c41f781bd1efa3d3c85c83cb0d5a3f6486885770cae08740208888a1a31ab4a594fd98d5a168c7ec84290c013f662e685d30ba2431484490b5009e3fb4036823d28c93d3e7be83ef070a06f42d186ad07ce18042e981cd2111346602883cb0f321e5c99193b3286e50ac86486bd2199343e08a8f7c87df0fbc4b8cf7d022a42e2444c11120210fbe1ec90b11f7e0fbc2e685d30ba2431484490b51efa01741e095111fd90fbe1c283e58b461ab41f385fc87b30e142d180450086418c7be81d907de0f9444483d90bf922268088f7d024a16dc2e685d30ba2431484490b5009e040c81e86ab0912500415594350fb620841d4841b1fd91dce1578c568d57049c09280fa87b31aac868438587b2021c1c290b1008a418c7be81d905de0c0411183d9010e43047df838521620fbc0228043202200ac3b990bd20c605d43e882c51efa0f84444843b216a01441e3806a88774d5c21d4889a17a418c0ba935f10de166c7be85b711120f1c85a866d218a22ce34785e89113418c1068f7d024e049461581032b6a03e481e4773808a418c8608fbf02ea1f2c344804320223df400a8017024a22cc3b990b50ba64224a1a81030556500481e47738b4e418c86081750f96166c0af9011116642d43b983632182141427d84f30a022224862858b0c12170c9bc48b3a80610ee081903c87df3df4021843b20210e160438fbf21820f641c2820d07de418a21dc11121710e1604383d9070a0fbe0208f7d021e40421c2c4f30a0a0dc420880871f7e43041ec802b05de0c041118f7d20c60ff42cc81d902ea30b43e881f3102e0df41dd83c126b242d2043c0871f2e021c1ec83ef21ca00ac7e8843b20ee01041c2484b8912137a336c3db292110ee0ea92850fa20b1421d91350cda441402883c100d510ee0ea92850fa20b141e6843a8cdb075494287d1058a51b421dc5ef1ff90fbe0218f97070b043c812426f8222447a043c3ef07b2021c1378f651f1e0e14a488f8908760ff44598f830b36212c9af886f19823e4c34a81d70b7a0f0c2f5443b84de021c1ec82ef0602088c7b283ef070a52447c48f8f041600ac21d88b310961f3c3d28f690c1701b4040443b8a0a13cc1b883bd0822343a1c2c3d904de3d9428284f308760dc41fe8411070910ee1dd88b31f06166c1f183d51f263e2434a81d70b7a53c40ba438587760f6413782ef0602088c7b2820b1ed24cb40918ac71f06010c7b68385016a34621f7c26f05de0c0411183d9010e3d3c2628f65041600ac282811909e60494336837106c216641fe841112e22e042ac8d1b1ed214942a1806d265a215404083bb0f421e94a4888131f120e0466e87790876209c305841507dd19b61ec808704de3d94105802b11663e0c0af804310960f84a488f8906c633747b4806d0cd9337602b8f689097166c941466da2aa3db2137c08707b200ac137866d1f8a175c4258fcd0d2a163c0f18fd919ba4d7c9a7886f077617c27ecc0411f5e175c9a783db02223f22425c26f0cda4d6c7e2466d84de021c1ec802b1f564f347e685cd03be19b41e083c51f863f24353884a8cdb00ac9e68fcd00a201ac3cc879726464d7c3448fd90cda079c7dd85cb29093f667db859b19b919b6015812702524dac0208fc31f5e16648a987ef1f9219b47ec4cddab924ebc7db426f810e0f6401582ef0602088c1378cdd21da3fe49e6c0510d2a163c0f183c70b7a54c2876c05106c6) (q (ReplayFast.packedGroup 6 0x45040ef85c700a2049c092806b0f2e4ecc42990d122d64132132c66d22021a8c0ef826506aa45143a585570ee90996028802d00d632fc3cd82290fd6099265fc6a328792e5e2e6868092cf17341c286a305de0c0410e85af0bfe079c351860f0b9a0c0417b93ac8f9f034c1c286a305de0c0410e85af044e3e4c9ad85cd0b5e1a8c3e78f7912cb079c2ff47cf9f1217342d786a30bfe1f3c7c781bd112e3e8c8b28fa68f9f17341f242278252049c9b583bb2922089c9d58f92844f0eec11383c127564402113c3bb27564382069c3850602049c177812901a6089c3e7936b043a43b23e7c3bb2922122c1e783cd078e4212245cf89077e3e0a113c0d307760f641c2830105de089c10e848b079e0f341e387cf1f923f0c7e2840b29264ada3e7c6330f9e43a420594932b8d24ce1498c248f9f078c34989650f9e41bc4998ff692cb1a4c83389331fe11f3e34981e305de0bf42d68f4f0816010c1c78471054e1f3c8058fe31267081caa2934512651f3e18082f7049a078c2f081230f9e081c7f3823512ca01ec0598d5492cb511c55247cf8d2600b40f187cf0f464d7c8aa8fe700da012c11a807d12c2259465c80af0ef91f3e3f48103126609a47f295392a3518ce0f1850509f613cc280906d22121654aa286930b724d7c43785e88917089c1ec8f651f363dd4349820703ae55143e787eb12663da2113c0d307b20e14180812705ee04a49b5848b1f363e0c34983bf1f123da41268235044e06f40e595091ef1089e094812702ce0dac01480411eda048c9bc8226891704a4093936b02ce0f641c281e3079a0f1c87490d70d260dac014848b0d5e43da245c041202a43a4180812305ee09347f88235044f313c573817f01663572069c3d9024e04a40698cdd03c641fc9b58cbf005a122c31982270b7a014403587990f2e0b1499193b310ea4344765848910ee43a42c9837f089e156426f4877a8fe51847f84633891633741ec80d320fe32fc094812726d6259c0f18b971d9621dc3cf8632972f0dac1ec830109f60bdc09283db27f64d3c3ad85df0492546c2ac8d871b2636346c78b971fb31c64330833f27153b2e891947f21b918ce01685ef00d63fdc0268fd91fc9089e0168129024e4dac0f1910921ae51fc2c9886f26460dfc22782270c65122e0698129024e41fc9b59043210a33741ec8cbf005a0e144b381e3240a3b2c336848b0bb24244027806b1fea1e5c34488688917164ca3d91110b76122c2f78ff49d97034c66e907f208604a4093816721fa0dac01480411d95481630785af02ce13ec17b920521fa0dac2eb858b26721a0437d8756a40b19b488a5085a1ba19b486b504399ba0f64069907f197e00b4094812726d6259c0f185bd00a201ac3cb93b321a212248428127024a43dc9f090f110a603ec821508599ba0f64069907f197e078c01695d6997f04a4093936b07b2078c1c2861d1f923f0c0198cbf1faa19b48428fc50b7a01449024cbf87b21a4c65f5085806619b4a018fc4a0ff0f6466e81e301a60e1430e830105de087483f8693210a3f247db8fd5006219b47e285bd00a201ac3cb93b321a2500ca04cfc321db16b4876540380a216f47a881e302324f0403585270f324c8c7d584152a5942161ec907f0d2633740f180d30bc200b484294090b7a01448ab806b20de1e5c16293b310ea4344244940307c2419ca2bc5930bd9500e093812501f640d40f9948ca10b0f640f1850509f613cc28094030cda41ec8ab804b26c941fe4b383d919ba078c06985e1070a4214016907f2812515ca01d40320dd515e1ed8c79288f4d240f6507f8b7a01446c2806b20de0b1443a85eb282e16342c8906720fe0f84205943b88e20e3a842c3d903c63f247db859500624f9c1ec81e30cda3f542dc85eb28de4212a04c1e30a0a13ec279850120da455c0258ff4a807078c8ab804b1fed4216035804d210932fe0f18cbf06d6049c09481670052010495bcfaf020642167ec8fb2997f049c0948fc527ce16f4028936b1f8600cca3a941692cf337465f83850d5e1a8c34683d903c6141427d84f30a02259c9f3908520da4adc88450858d1a078c6c29084a7cf3edc7e28d8580a254ba4b3c3850d460f640f1812702524dac4b38fc31faa3f14019947f00a251d24b3c129024e4dac34681e31b0a43a488485bd12cd3616094812726d61a340f185b912ce435c8b48ff092cf00b4a0b8875058a17bc4b3806a997f0e14351868d07b233740f180d30bc2049c0948cbf1f92448c2dc92b720de4dac86e941710ea0b142f78ff6997f0e1435183d90c3a0f6c180812305ee10b49a783ef0bbe0924a8d8add188636146c381ed02fe05ec6a98cbf062220aa66ec38519ba4de63578fa699bb4de466e8f9b07b21a4c0698f8f07b63e6c18082f71ed2093411a8d8ea6f30f6466e8f9b1eca3e248b7cf6922d301b48a9c41b28ad33761ec81e1070a3e9c8a98f8301a63e3c7b283d90d42183c3368f890b7a45947d1916919ba049c0928853074e3dc48b5c48901f545a601c8593103a2084991935f10ea0df48aa947d07ee3dd47cf85af28e1459635085d528f5458602b9458a2ab075caa251539eca0f641c28301024e0bbc094936b043a3dd40eb92b71f36183c8a986a11f4d454e2d6840b0cad034e1ec81270252034c08a8f651f064dac7ba81d72a8a) (ReplayFast.packedGroup 6 0x3f3489c8f93070a160c37390990392013ca0c87d70fb64d7c1628ff9076a0fbc021804121c2089c83946e786d6049c09481690bbe00a4021804121c241cc0ea92850fa20b147fc83b5876a17ba2c1c38501a609947c983d91f9a062c89c8301024e0bbc17b81290b0609347fc82350dce202c9b5821d20e6081ca238c2290170f6406982651f260e14180818b05ee160c12686e71f9a3fe489c902121c2202c9a4909890170d84036804b005a0584a88941907961f5c88d877d0766025c82646e7837a0724a8490988b0740841ed811122350e16069826503160c0417b9101049a034c1328f93031644e47e683d90b0605a41c290e1078225ca1c2c3d91f9a0e14180812705de04a41b485ad26d6102c014821d00861b9c405911b078a25ce8b48ff890170f84a1d46e7a04241cc10381d502be01441b1802d05de048c17e913d054e167c149950119b22b0405687cb00ea1de22c1c18b01a6099489c85c31f2601441ec8fcd005a0c0409382ef025242640e4823103321f6c162806b078243849b5821d20e607b4103897284cb062c1ec838506020bbc2d186ad0b0608743738f651f36202c66e8f8904ca45ba405cf9b0252049c9b5830105ee174c2e885cf07de3de4124817b008208c4405893b87ce1812405cf6d1f463e247c184fb09e614047c784b908fe11542468da48dcf0bbc1808583043a0e1435685a303160f6417b824d15ba202c1f386e727061804a8d85d1188607246c4480b95ba0f64180818b05ee0934094812705de160c10e936b0cda0e14356850509f613cc280893b0b6e174c2e885cf2a3636246ab875b0392202c62a8c4f188e19849b2493b95ba0f64180818b05ee0934094812705de160c10e936b0cda059c1c286ad0b46048c279850119ba355c0db951b127600a40c2804108fe36240e4804f154a30fc0358c490f2e02ec34490292a4e3f8a6c4cfbb214242448b48fe89277546c49d89a703924284848841b1fd1355e0c583d906020bdc1268129024e0bbc2c1821d02ce05ec0f380292a3626da66ec167024e04a41b583dd005205ec3004add870a1ab41dd86050dcf0e1435682ef0602160c10e85a302f60fbc2fe466d805a00cc7e1458383160c0417b824d19ba160c0c583850dce19b421486ad0b460f64ab781df2a360e14373866d0b0610a4215935b15ba1ab46a9c1e90c092b7609381230a0204a40b38d571036268c56e8d8d188600a40bf80411aa64cec0598d8909a240726abc2ef05ee0d741f283ef00821ab42d184f30a020f9430284e30af205fca41848499bb160c0918125085605722c1c3850dce19b41ec81df070a1ab46ab8129024e168c32b85810b0600a401585770dce19b40c58cdd008217f41dd83e707ba363c3cc879726464ecc8028ecb022a4372802d10d22ba51848024ecb8fde50dc80e4cdd870a1ab427982ef1aae04a409385a30cae16042c180290dce048c17e8501008e0a8466e83e708fa033a6c9d07b20d6170c9e04d8f80d6014408a90fc9aaf0bdc66e83850d5a196439782ef02460494217835d02b933761c286ad0b46195c2bb85fc9017012c42f87db058a4d6c40d806a8dcf1ab42d1840b0cae15dc373466d83163e6c7b283d90cda3de42e28f6900da015440581c7278d202e20d935b1f1119b61ec818b070a168c3568f650cda196432a85770252049c2c185810052202c7c18cdd085218040948127070a168c32a85830b0200a42bf81e7008e3e9c97180c90dbd33761fb8039036e079c7b48f7500da081c2d0928312cb4ea4040480b9f360c0417b880b1ed2093411a8f9f05de0bf40db81e71eea0a84103828f1971202e7c18f9f0b3a3e6c18082ef05ee13cc17e85011ef209241188f6900aa202c0208f6d090a0a8c6ab480b9ef23dd4af0950110165062336cf9b0d5a168c18082f70cda259412485a30d5a25947bc823105ee0bf47d3872f19ba173c7d182bf055e35b266ec1671f0613cc2808f9f19ba363c020817f1eda12146abc4590522355a6c7c6ad0b46049c09480290b020dec32b4cdd85de0bf49588cdd2bb125962e9896499bb0104151466d9eea081c7d38f7505de0bf43978f9f05420a3c6724265877617f20c5c3850d460994336818a9037206c1e283c121b9206e86b83cb21f91f3e018802d1f6d19b62d194410b9a0dee21485fc844f0754942418b870a099487680d307b23f347c990e1005a077c0c59073250a1f4416282270bde3fe2113c3bb07825244880418b9f26077c35185af044e062c2db85d70bb2491484c806b0f9e1e5a0c5c60f0d4616bc32a944103be062c40d837b00963fe21bdc5af28820fdc30786a30caa077c87690e109f60bdc03587990f2e4c8c9d9837d0abe167489e872f12ce40841bd911b0cda440486884890d021a143ab819f26b9259e020959a90374264214804f292201ac88087970b961f3e344885f1ff1062e0b382ef09e60bf428095d90316005cad7858b0e7251e43624265870a034c1ec830105de08743e789671f9a077c10286a30b5e089c132802d10361754a3d91449037446c2d781670d46183c27d82f705fa14048a086ab22020dac2eb94910b161a0436287570e5e10a432946ab80a2206c44d4265805a19b4880805104ca16dc1f785d90082426481081c9020601ac82687970d564ecc24490d084cb19b4880802d04ca))) (q (ReplayFast.packedGroup 6 0x577256ed0c1213a3e5c0e4803312e6034c02480631ffa4144117806b0f2e065c0368fd092e73e5c1e091050ac7034c0318562927301fc3d2879a92670f041d24931824e04a40b4806500511f363e693ae913350cc081902490d7042c828419782c21e9c3448199032e023c2b280e50ef121662988140903f0104aec480f86321caa405c0e90de641623f6d0bd078e42d23eac3cd079e43723e8c0652a111ec60938123284519263de88af0e5505ce17783010446192417b80d300ca091c031868d0092048c09286a30d5e05cca8d802d04d22d945528937127231143f480750efa036482e47a1a7ce3f3237cc55902b905ce06980491f7605cc7ea456382124142001c0031ed1122ea3d80d482e708c43ea941880073df406980031f12019403182f70602091c7bc822f02e63dc47bc82f705fa0af40e382ad188105ce7be80d300063e240328f79045e0bdc18082471eca0bbc0b985d10916088c7cb820b07ba158c66586911f361a142b785fc8ac71ac47d3448b82e61ab40018f8902e60f740b985a300063e242e885fc82e7034c0018f8900ca07c208bd3610127102c11140038126045c7be8003046a3e6c2ec822910163e3c1b18f6500da034c007830105de0bf40b981e71f26122c2da8f4f07c20e54a13822308e60a8c0c8448b87323e0c2b1848b0fa105ce2ec80d300c23dc47b28f7d0092141418082ef09e60bf410e8f75040e05cc7b681f328661a9c1f38f832a42062c7cf82a11f2e104414783fd19b105ce01b820702be06f404b87790f9605ca049cf7d00063d9418082ef024a024c10e8f75040e074c35acb63011a30ba2cec3f9104d024e08b8f7d000608d47cd82292aba024c7c982ab0bb2034c0308f7110163e3c1cc8f65003e16747c1848b0ac64cb47cb860f0b5e1a0c9e7873f0d6a1bf437c8fa28127034c007830105de53cca5a82228007024c06981170342202c7c78f650b3a3e0c01c80028b3b3d947be80d3001e0c04177812305fa3d3c1f09425284e088c7cb8f6d1f3e082ca708f75054e074c499400381a63df47b2880b1f1e045c0308f710126068418082f7049a01240d7801d001e007c2ce8429000516761cc85631f06156421a83bb07ce4cb47c98f970b26183c2ce87cb101e45543d88f75089e16bc4988653031e3db4ad787ef1f3d16769d988532159158e7c186a30d4e3e5c7c9848b2659000e7c180d31efa3d941cc880b1f1e045c0308f710126068418082f7049a0124001836300da003c28284f307ee10b4208859d103e182c3d087790ac6057c1be87ed1ee9207e1028adc8b3b203c40987790f4a057c0408f75040a5612001c55900da012400781230006025c7b68931284a11d42278f831f3e16743d8949f101d1fb69c1848b1f251eb63fb88548127202c7c7855901a6045c0308f711eca01b40248123024a05741aa886b0126501440f87ad1f36170ca408b9a8f5b034c0248f6500da024c3d687ed022e3df42ec8859287a3df47b2830105de088c7cb820b198521ae4058f8f0ab20494091815d06aa034c08b80611ee20e647b28f7d08363e6c2ec886b020a3db2435c559001e048c498942508ea113c7c18f9f007216743d888130f4a1fac42c943d1f2e082c1fe860a90b31a34351826b04163e5a3d8cf8306fe0e041dd848b07ee3e4c3538434822f202c7c7839906c63d940368f7d01a60124007830102460bdc0928f79048e019c0b085cb045e035c2ac815d06aa21ac20c841b1f362264343897301fa0aac0ce87d72646045c1cd87b11eda24c4a128475089e3e0c7cf803929411ec63d180350efa02b403e807f040a082c10383f71f2e3dd42d79440822f2b8c6d6854310b21ec408b8035285d25ce7bc8f7d09f60bdc07b84af1f461d5c0e382af188207c40f485a907ce519a44cc68d0d4e4f0c0e58f9290d708bc2e593b901260aaca0280fd103e53fa405c0d310d63de40308f71091e131427d8501073212ec7b28f7d06020bbc092880b045208d47cd889904463e5c1058b85011a349244cc5d9197d202e069886b1ef201847b884c509f614041cc84bb101606ac44c848f1eca3df418082ef024a088c7cb820b19e2037c5c2489986020bdc12680d3034201847b28f7d0092003c4b9889915bb081cac28f74913343b47c183bd1ee2123c26284fb0a020e6425d8d131132518c1f4497386020bdc12686a30c1e034c0d781a100c23dc42478f6500920074007801f05de13cc17e8501040a08742d793cf031e226432995af0d8a51ec39c489987ee102c7c18039077a182c3d087a52766204ca2583a69017034c0308f71091e131427d8501073212ec4058f9b08363662405c0d300c23dc424784c509f614041cc84bb1efa17644058f930786362c2188daf287a1a547cb480b8bb2034c0308f71091e131427d8501073212ec7b28f7d1132202c6c5486b9efa071c069819305ee0c041238f7d0b963d940368049290a4f1c3ed8689083620844368f9b11320e9ca1584891f4625cc7c9886b1f3e528c7d349738d4e1a1c3a58fa691330f0c1de8f9319823e0a405c3e30d4e3e0c3e8d43d265a3e5a373c3c51131160e2ae873887df15cc2ba802887b316042b984310852195a1dacfcd040e41ca132c2651f850e1628284fb09e614047e2820720d9099610390668317168c34f93aa81a7034c1ec818b04ca) (q (ReplayFast.packedGroup 6 0x1f3c1da806b0f321e5c9af93b3070a0d8c1328229048e06ac12680610342046485e90731f9a3fe4826815f23de081c036877d0abe2d8c07383a682330d8c069804904de1f3c03587970f4e4ecc9e885bd074e04647f38fb7206a01b404780e701d224f43bc411981a60124137806b0f2e4ecc2de83a706c61e9c3cc815f02323fb47df903d00da1df4073808e8233165413785bd010e04648ab8f511f560e8ca044385a20242d41c2885120d50996069826503da06a4024826f0f9e021c0b983b500d61e5c9d9859f0c66202c6c283ad22ae1a4c7ea4633997e021a2cfc0d303da06a4030804904de1f3c0438173076a01ac3cb93b30f324d7c00e90bd20e63f347fc904d250a47bc8b4885321c2167c89c914110ba44f21dad3d101a6003c3f687a122023f141e690d721da18ca132c7cf27a205cc069800f04de021c0928265075a0ed43d083851fea1ad461147a1878e0f141e0911b1e9e43821dac26f02e61f3c13283ad0a0a13ec9e880d30092048c279850100d61e5c9d983b5106a1e84405906c906b2a946118c4308520c544158c448f43034c02487cf00d61e649af83ad0f42199412a885122711e869e880d3009204943d09157040e1ad47fc480b9fce518483d43b58f9e30bc6238d93040e09543d043ad8fda42d47f690bd218a16e420d93c084cb05cc3e793d101a6012413780870c1e1a8c87682650fda42f4858806b0b261e64991837d0d0a0fdc2b6944084cb05cc04393d121da1a8c32f826f02460eb45528c23062a0e1413283c1188610a4622882b188d0eb69e88125075a1e8461b8b71040e4aa47f343ad824a096c12a8b6318520cec0ad8c35024a2d8c29284fb0a02151c42a92d3259e4e6c09f9587184e035c0708c3d18661c14261417381a601940b981ed05ee0c041238049001e09bc04384190faa0eb484c906121123eec1da908c8fab0f543c443ad81a601241d690c5227241ec7ea90e9076b0f348ab43ad8f9e4f4406980490ac61f6c162806b075a08f461187d504ca0f341da47d5a17a0f3485845638b8a5064480819882e7034c03281f102e50fbe1ea8566875b3fe41e68ff082e705cc85e8fbf01a63fb40329089009209bc04383ad2a22158c86243ad87760f342b390b082e7034c00780870b5e0634102818f05ee0c04032824700c609bc09184fb05fa04941f785632a362d94552852f02e620d43ea8c530c7a0eb41d785db18960b1c3ad8c41101631523eac12304de2a940438319092e31342ac842f0aba310c2b387d52289125e99b872a875b09bc1cc801d003e021c17784f305fa14042c586530da21ce42ae86c5086a31343748547075a0f6c1ea8855189611f44208c490872131c24b48358ca210ac6298c4d0f630c64964931b0e55159e20593608ac70bdc069830100ca091c20c808687df021c06982f706020194123826f07de546c20cc60f0bae1a8c34243ef85ee034c1808065048e311a137c00304de077c084903c84df000c069806104dd0a4e6c4908884df07340ef908883875784844906303863df20cbc41b22c10396093812907dd036e2ea8684810f3e5c0cb90e5010e41dc2d080db0776158c882826f058a21d407283e7226a07749f9426f8ac64414028819721ca021c83b803f01b60eec03581d52181021e06d808700823e5c8128293220a0f6c13742939f2e036c1dd8293223e0f9c89a85bd0ace1e5c9d990d10912021c02090251f2e003c09381250831159e06d8293223e0f9c89a80871f2e014401583bb1281106608180fb20a10a4e0438f9700820a4a043c0db010e44d41f380e51f2d021e7cb816701b6049c0948087220a0dac1ed8029223e018c4354087989e01442de819721ca00cc2c980db07763d7c08c8fd11ffa17bc9e087990f2e0b1420c841508364c8c34493b310ea45241bf90d10bd630fc2448439104e220c2b3909d0d32021c030915920a24f84429809c8acf217c34c43a380a200cc03593c10f321e5c20c841526464ecc41a90d085270444812419781b63e5c1f080e5822a447a06dcffd01ca427406d897321ca034c007830105de0bdc17e819720a2018c7cb9105078e0f1489a911f2866509c812914d074641dc11282a705264304123822f2b9232e21d1d43306020bbc17e822305464fba0cbcf9712e64394069800f0206042c81287b1223d039606d897321ca034c0328061220a3e5c82883c7078a44d444c911e81b725cc87280d30092003c18082ef024a2b747cb819700ca01847fe910520a20d8c86082231fa200b42f7806d0f321e5c9d983a3034a03944898bc301b61df21d1cc2b29c25722072c363009206940d080e50efa159ca2f899c81cb03940738d65011a0e8a0cbcffd213a3e5c56e80d3032e414403191050b9643047e8901910bd065e84e8f9715ba034c02490c11fa208bc01685ef00da065c3cb4add9f2e313c56e9134989f078c8604add81a6003c0de830105de430411181d529e641da4b9d0c11f2e077c0698add1f2e00cc8608ffd00ca44144b9804900d61e643cb935f276651848a48c4f0abe16f489a86a7270641dcae493ae989f034c56e8065220a3ff44b98f97006601240358797276651848a482c510ea018482883710a0a13cc9f6911f0ab230fc2088434987f1a34353941722692b76860897301a6012484e8f970066072456e91050b96) (ReplayFast.packedGroup 6 0xc54ae1485f8a62217a144c3390511250618c8130927b017491149378b4649323f7c03d0fdd24c625794d29227072ca16485380b6214a1dac5b10769240602294e0913b1464ad0489980ca4e52441c04527dd21de19f92d3259e14c442f813f0dd2035c25e486ba6c20872434c5af031e0316062813890bf0cfc3a3485d86321ed496b812f2a96525a41ac0b510370c640974819833e4faa144c5290511202e29892d3259e04fc15887468fdb148c2a247d581be4b123e7c51f0a891e867e58fc90a0d1e6e29580e1027d1e2626585488df31c649c5865f116d1ad619c92fa8d071514336d3890e8d18ce1a392be8b8714ec1a887568b3f0fb427445678642548c1504563864205e4a91954c8abf194439d4505869e19ec3aa450189221fea207c3512889101e203840f0a0d13262d58970894b16f42c993f3006621bc436932327660dfc245c4c921a1115e02794d88833164ca5f9436876b010ca6143ad8b1e5252136c5cf0c050996397823b8aae1db2113c6eb10c906669d2819883170ab40cd401d8816194a001c01d0005046602e811882e7017444e40e7807e16849d7401d810e0074356808701ce00740b985d3077637920b9c087003a039c1dd818b010e05cc073823b003a09b41da83ad04ca08c411343b5a1220f047a7908c84db0f9440d422781ce08ec18082f70492021c00e817307ca0eb4132826f0d5a0ed41e09091009e50643ec87eb0b8a0eec2d184fb0ab2089c7fa835501a63f1403685fd09c209b403393c70b9e03dc33091110eb60abc6b843b5a1ae014484692230fb6208422b90d700a20eec7f8841b07521224a1490f684cb44241e083c521d23d3c891423b803a039c04385a30ba20eec4a142278246049437c40e7875a05cc043801d04de0c0409382f702520ed4073836b12620f7412384192a36267c014804900c60bdc18082472a3626744d082fd00d61e643cb86890f4e089c2b18fbb1fd240e411d82bd1ac9089e28284fb09e614047ea90a126ca129482a40e789f6039c27985050a02021c00e817307ca435c7e283ad076a09bc069804900d61e649af822720da1e5c3d3868906c20c0417b8ff504ca01b4884824d0ac608d4848808f03ce018449b94bd208d039e00e80e7005a00bc3368faf286657421dac3e50cd90a4e00f93d881cf021c00e80e704cb1734307869f06020bdc9d68265296908ee036823a84cb173434f860f04ca034a073c3b500a209bc03587970d12034c1d6801d0526018424585c301cd122e028806b0f2e4ecc9e083a70916415424783e72245122e20d8fe507ce123c7fb44578b86172c85043b5810e00740c5805104de01ac3cb8689075a168c356956f05270e64149951b24450eb60438173075a42d41da801d0b4609bc35683e52162115c1f390b9006642d402884fb0a02034c03586ab0f2e346486686892766173c9bf85ff2112069403084bb0e1d115e043801d02e60f948588033075a42d41da805104de01ac3cb93b303164314a308fec87cb0f8c3c443b587760f0440c43ad82e6021c1d683b521720f2c3ea90b0876b00742e883e5010d0eb67f6836b02e624c4844804f003a09bc04383ad21720f7c0c590c52a223efa1d6c0d300c6042c81e4173801e034a0afc4fb05ee1d7c3ac41198b964f12073c10920a900760b980e7023244047fa90b504de3f1404383ad0bde1e5c344942d21221e643d1802d00da16bc069801d001e007c17e850102be183c2ec93cf0d461a1434081a1031e0634102808107ee194c245911482bf3f147fa80872212057c1d6c3bb079a159c86b415f8d2609bc22b4119810e039c2d7817301a60124007826f02be0f1c2de83ad00c20ed4016806b27821e643cb82c526461e8c9d988750abe3fb47f293ed1fee04648008f4f10ed04660308fe50cbe04622afc0d300c2021c2d7801d001e007c17e850100da106c08c90550c1e176435193cf0d0a1a040d0818f031a081404083f70ca64174245d5af0e961b1208cc5bd0092064c04385af003a007c17784f310a64fb4854848b0abe448c86e91290c1e1a8c20581188abf064c854800f010e3d3c87490f10d4651ec87b448b832616f400f826f0b26505c1be837f0d1a0fdc22790a904de021ca528d0e876b04247d943ad8b7a0f1c0698049001e09bc043830105ee091c1d6866d005a3efc7d58fbb10d222743ed8fd51042183c3518f4f074e036c7e4848d1fb90eb606980670b7a0f1c024826f024a01ac3cb868927660e9c24483ad076a3fa21d6c3c70b7a034c024826f00d61e5c9d983a709120b1443a86890f324c8c17b8301048e019c007812528c20eb484483b5a74650d21d6c26f078e021c27d82f7285a362430786a30d0a1a1c06d90a90eae51f435590a5212a1cbc7a78653211a0e8e1fb83858b260df20afc0d30092003c1378087217a3f347fc802d0f4201ac3cb868902be413403090990b96217a0afc087217a3fe47e680d3001e1e848b49139009209bc016806b0f2e4ecc073817301ae214c03391410bb2057c11491450c1e1d2c350868282bf021c00787a122d244e42ec860f009216bc00e801f02be08140c686a304cb0684342415f810e183c036802d04de0bbc279806b0f321e5c3cd87a327661fac040885304d20fdc8a0868d0233122c32940e782e6034c024826f010e0c0417b812527a2))))) (q (q (q (ReplayFast.packedGroup 6 0x2d0e05b8b42a8770c4c62353e3a7c64c04aba487b90f618d2a17c16702d207aaa16c17b044150a63308d9aa84b0b4c74d542383e22e5c125502586964092a0ec5d10b1544361a4910ca5eb067c97a540d833e18cc125916b85f645aaa04c347033e50243e388bb10be561c374865f2b25502619f8531027e035ca02c63305f620629e3c319278d500e222844305094fee0cf948b0c654fd615c8246831f16a40c753efa59e3f8c17d8fc8a7d707e497f88b51f914f9e2d48220a7c70c4405d812ea5ff0c6496b92fe81d30cdc07452ffa5fe1caa9ecc3392aa94f463da812ea7970114a7253c78f6a4b5c0978291292d4f162d286dea7730d0c1ae53ad915a1e444d0472d86321cb44a053ab86de0da423e53a980824e829d2c75d1fa14e8ea1c8942a72b0cd4aaa420f8616083a6abc67d1aad4e2e2ec8680a6ff16540bb5379801e03329b4c32522521cf29b1d3a124294d7619280172b5e4d36151804105414d26298833f027d4d1619286d90a221cf242cc33f10b14cde1c480c926754bee287841109fa1212821d0431d794b8e7cb8e9aa57f42d46545283a50644a295bc1ff28614ac62d485a50549301607180df18094aa632f824a8aff15fc2bb870ea50b1364220838326754a0e2d5865483130624152516b8e9645aa930c19f03d549360d5824aa48b14dc3ad5223ab0e0cfc298953aa42b0a7c89e818ca40b16bc32a51fb8346092a8f7c721279545be3a5830722d7090c15f516188821364287838308f942962bb865485674b3c8528719066e047496992cf05661fdc0fa824ca2bb03c40758028a2b3018412342b3867214c442f82b3027d379638f8de48373093412385d90371455e2879368a2ab1464091957f2182183c9cf514d8a2a1cec31d90c09f5f145c1918fae8c0f1af430386dc9ffb0c8c0618ffca2930c2c1ab51458db23e3a8a0c6c70156567a514ca29145600a27f1c531067e4b4c9678fe2a27b0a7c2d982a2a27305140534cbf84f232fa3f2c1f70fc944d6150830702de07d41075129854216bc4c251239ebe0c1a7d3c5150c8a1cf2109cfa70425447e07a909ca2370cd41ab51118a720522823c279208d443629c80f5029144262ed870aa20b1c14a8b47e58cca1f92880c791117543f61a2876506b91cb63de872ca1e30cec19e8c14a1d313fc278847ea1cb14ec973507b8b9a41ea870c52d2a4921ee43d8870a1bb0c3486bc0b5025d41ae0b7906aa19b0bec862c297043d430638d85c3273e14ec2ea9000a043408474d50bd86420a7409c50b98af6160434050b5859e39a2858c3210dae193439b50ad8ba617fa854c531067e09e415f909d1fcf1ba406b8fe6a14b197cac350a18d8e0a827f2c33f0a623f94ac3509d84f20af27b2c3191ec942668ce91fb0206485284ad2d30de14246083917c8e5b22bc396508da59e0a22844d08503c23e52842cf7f03ca42fa83fd3b70bfe41ee2e7875aa0ef0a7c839c2fb043931562898c54a0df451c0f28fa8a0d702ac14f50678b9e1c2a830c44d0a0d41763328f0aa0b30a541835055a4c6497c34792609edb0d3c7b650518a522a92826c34d25bd30be3218c2ea08f03d4160504389a63c7a627c513189d1bc6298939a8ddb1bb437890398ef651227b2c12f292e02ac7b24f7d8a760d447be503584f6027c14f5029861e1ca2812c7050eb5408616b8ca8a03b55545f950198dd2217a80ac30d06162b32805c3212a460a7a802c17904413db633f867d1ed9400697380d49ffb05fc14f4ff98c3a1cbc107816f05413fde1a7867f049217746b24ff58e5e0a8a7f8c6450e753fb629695349fd34c8425f4fe790be3f96968813e9fc7217ca06813e9fbb13b427e84109fab05b47b84fd18cf64e7a7e6c1ad26153f269a695869f8b0bcc14f4fc38e4207f41834fbf8c4e07dc1074fbb8d8e267a2b3c1790c3a1b1c2b34fb784e21fda7d9c12704f64b7a7d5c3191f5604ba7d7c0c302713eae98094969f4f1f843dc4fa380c206da7cfc6dd05453e6e05e80c300513e5e1668e689f274bb41ab4f8f86464f8a7c4c60f043d3e0e2b694549efb06ec03081489ef30bec17683011d953dd617d82ed0541397e72f80e11795299e13e86c4930b0a8415180410319260e4c189850b1529965328a670b153dc613d80289edb0c8496f92f304fa162a3f2d39906761f927b4c51702713d9636382a69a331c0c68c4f5f87e20fcc1014f51869e1c7438186fd1d974bcca6283069bcb09f41834dad8ae215b43874da5aa460a9a6c9c30725e607f42c54d8f80c206ea6c6c1870441362601080fe8d831b042c54d85830a08826b2c53b06a21d6a6abc67f0b15346637e858a9a1f07f4a8c4cdda92e02ac3638482999719f4a8c4cbf86920c1a074c0e90a5604fa62ac321189f031c09c4c478c4a1caa622c18103e530fe13c94d6986b05e40f94c2f8642061c0fc821e8ceb19d433c858a98570cf4aa441d583aa47ba614c31927e9309e38c938a90d3144c43444a5877e129220cc3cf083120ae18a882a8d570f143554c238b424d8a5e1c1cb29d52b761df941c954b0cf4ab643ad8b720eb2499c051126504f6295813c93430c44a99499f864255320eec1dd1b09267601e94ec92e70154a4247f386ce1fca3fcc3670ff11fc61b387f0887f0d9c21f427782ca09da3cac1650f291e0e0b287829287) (q (ReplayFast.packedGroup 6 0xef41e58f8aa0cf1c7c38e9066accf11d436e5665895a4a6ab31cd471b7e094c74e5661855e08c46b6565f8baa1a2ab2ec7210e3e059c1b485b50b15429e1b587210e3e059c853858b0b6e175ca2b938121d5503e8a5947f21cd429e2d785b32cb616fc84f90a70d2a503ab2dc8a7294a453a08cc231023159669d986891226428ca309092acaf440c87183c11f2959562c9859121dd06660e5805d0331594e00c83f4aca3189424b564f8b260efc9f9564d852a47021d4c05b092a0ea20ccc5bf03314fd617d93f4ac97198c6135649866614949c947e5811a1f92b23c3170c4e125a7b6c71d1ed954462929510aa5b0d1ca965641816a206c98f9636a5bf0c8496f8fc30d0958feb1f9641236159164b9860b0fb31e943ec5643ac8646dc089917cac87045408791feac8349dc1e59290ac7f58fc8db83c124f958fe1de83c523514f5601693d4ac7b013c9eac1c900d521f62e593d490cf0ff401c887d10cd58ee08a91a8ac73504c1234f939f264b1ab1bc4c70f9d58d62878410a32f148ca929576a32b46541de91969dab14942a3938910bd34ce69986311da919b6291866cac67143c23e537980364de298bc15701990e0601f951d262e0e02b18c629187558be0978315187558b618f8736ac57037c19b952ea5b7142426b92da9b4b0c840bc8da4ac53150498d9496a8ef5704329872128ed589e40d9439027d58964d094390f35588e1309148ac430c3c130862725ba4522b0fc699110e216ab0ec31f0ed63fc2b0dc5d1055158669c48548aa3318eca8c56178c961b5439e5615811a54f2b09c76127391ffe38c81f70ffe2a92454d5750d9222a2b08c33d0d05495692a83cd078e49428aac32b22a909963578264abaf0c34aeb4ccb8402332a7f6c33d1fd9583e18080030c3a0bbc11146f9867e1be2ab2c30f2ac9553e190954e8507049c1414c69a73631a2aacc9f7141256644b65263867a2412923c5232ab215121dbc4ad076d47ae2658d3aa3c30a84a94829ea3bb491c8ee91eb04624782923d24724c648fab06c3170e51582e18a8130a30f07840ef81d3230d582688092c6ac0f148c2928b76abaf0c54aeb541b82d2506ab02d439258d303629185250a3e3032b01c7b51069580623882a2abff4c0442755fd86661e6aafdc06127d157e619095f790ba0bec11155f584fa1b4c3624603aa72180a1a9c353060d57ce42b8546876f018c1db5531aa62151aaf8c5df0b1557be19f8c26abdb135476355eba68e12e292ad2550782496a9e1d3c324be07948cc55e9a4de46ae8d091ab2365579e8cd9195077e465aaf2c315025d578e192873caa4b549445d466d8cda151aaacd55910a957862919576abbf148c19a9392abbb09f49ef55db8a321cf2844c335184d42168449084abb30bec12655d78632343213dc01304f6030490a4c4f8646313aa53c445294d553613e954c997f049465f55cf8c8e4d12844c1df2111490684295cea323464492045c58462171293cc30d026149be937927907824a32ae9d26f234246ae1df91aaa4df0f1c1e6926eab9f42dc7bf90bf2b9e42ca88dc30f223557462d7865aab9f014456e40a986463e6c7ea80a8ab9b18740014cfd99fa0dcc68155c9867e4aea9e1c1df03c246ca3fac5a50b520a822e2c5c527850ade3fa82b6ab8f0c341858ad09e3b13442658f1ca19b0c8486655c3864a56bc39e46838a461a0aadac2af18c946460f081df038e4642ad3c3231faa0a8c15081671f35568619d952eaa73059ca9c559b82fe011aac9c393002a162aa53c27b294d55269b09548aadb1b6c150554d8da64f7aaa5c4cb09aa3adaaa4c47f053a11f2aa2c6d3130911b636982a288c711b42314d938642364aa9dce7d1a16250c58e553982d207a2a9ac7b5128554ce2d6838eaa132f6ca848b72a8970d2c37e944a95a70c34185830f15a554c699f813eaa5f149410b813eaa5b34643ad54b18e3a09e4a585241aa5a49040f2918caa5b07340e7919aa9db53b474a552789a2135475952f3865e4bb27b8d2f31ee20c1aa92c82d0a8d491e11a822f248d498e11e9262aa4713445ff551b8a4a0ccca88c547267e0502a84c2cb179d54062929598a9ff134474754f186764aeaa77c9191206213c49654ed898e3a3a054c139005213b405454eb8a4a0cccad34f9f85461af489e8f9ea9c3132c2688f1aa9b3147c9c854d789963a526c4c0191b113f2696781f9068e3f22976c94325da4522a6ac5850ae61b8a8a6c3512299534e19a83331829531619d879aa987018425d54b58a224e5c39c545986324b5ca2c872a9cbf048ca5a4c05980a397aa5ac519200152ce2d986dea947144c23f54a18a6e1d62360d2e70d82141a8a6c1250e3a4bcc8a6549f8236047454c5495864e3da2062c513064e03129a1c06126852d0e0598b42a90b14e4a0853ef868e4fbaa41c23d248552061aa9425a84a3882a3dc041043951e6187872aa8e746648cd83c3232d4eee2ed93baa8e30cdc19f8e6c895315e42544fe7868e067c19f853110323f9c15f455f8652157aa37c17b043951b61948306a78f4f1c3e0417d82fa0882a32c5af0ca5517e31e864d1a3143061a8871d024a4bcc992863d2181516630e8220a8ab02ac24253eb86860c749f5544b85020afaa24c19f068e4efaa23c19f068e4c2a141c71f05060c1aa22d2cf1f91) (ReplayFast.packedGroup 6 0x67ca30903b1f391b2e2ec85f39ea63e721bcc5bd09120e9c02dc0571ed500263cf80a303ce00bc7ca85bd00b6214c1d38fa5091242aa002c0a303ce00bc7ca8ff31f0a164c3cf85bd1efe0d8c0de85af0b66060c0c08f991f42596c43793230fde3dbc00483a7091200147b9885321563e92002d3230fde3dbc446868b013e3e9406886b7089e1b2c1bc837f0c42001443240098b7a016c00485f31ee53fce3cf80a303ce00bc7ca8f7f037a1c8438f83690b6a279c9e78f9d0be221b49d98f53a8c23daa3b7c2f105fe0f843b7415582aa1f4a3cfc0a303ce00bc7ca82f105fe0eec1df83c31f0a3e443b7c76f0fa505562399600805f0e6405181e705e20bfc017815507760f14b2b87d3223a1dbe238847305461dba0aac0a303ce00bc02883991ea6208c3cf8155005a3f3a7a9c02f0146079c7a987210e3e0da42da93cf1fe53d4e05181e7005e01441cc90e300663d4c0aac0a303ce05527a9c79727663d4c7f9d13b1f6351847fd4f538e421c742ec8add8d020e963549146805f028c0de87210e3e16f41e383a506d216d49e7802f003b1c8438d941f0be21a340d49381003a452a0d4c7210e360074861402f81460e94b2e85dd0352069c0de83c70b7a21b49d990d1091221d4162805100d600b40178f5301ae2b727a9cfdf10a63ed256ecfb126da3ed21d2c3a5078e16f402881bd0e2a3fcc01984a51ea63d840878adca21312bc8554f53837a442414e84a500660f1c2de80510e2a043c7a98addac9e2b74437886d26464ecc441838521a210e422f83ed0a4e53f2884c71f0e3652ca7f9c3a521de0454087810921be405c822847526a51a2e38f871d0bba0aec38943a5878e16f402880a3037a4424a52886d276643441d284890e421c740878109202e41144408061013e03fc9fd81a71fe61a2c20d90eaa21306f41e38051006651d4a3e50ab8e3e1c742ee8708a0771c8438e868a9e9f1c7c38e910893cf1c8438d868d0d2a00747cc48838b260f34a1f476f9106011418182f10edd27862c78591229e0fbc88749a3a136013c85f913b28321f6c16293d51f9d21f6390830305f21c742eb82470d151dbe7a782228dcf0c0c17883ef0445028e05181f08be7113c9f242378e3e1c74384870b09120aac43e4155a20606f403583bb2cae0f1408787d32cde447208cc1152239028e11b86e705e213e417c82ff09fe059c2d48121014617cc2e785f50b9a0afc08c8155097208ec1ae85fb9c8a0b3473c415582aa1c747228ec71d6e1bcc8b841558e361c743b6876f02aa03f208cc2ff05f20afc0b385a9024259b43e981192076444a08cc3c502321c6c38e83e58aba1db208cc04506060bc417f9133286611c41f282a30446220a051c1670b52048411b86e70e421c7cb2e858b0232436401980a3077617f425ec6b12231028e0de871f0e3a028c38484af2cfd028e849804f2226028ca21411993460f044f0811905fe0be415f89e7097a17ec50c44bd8e3a12f454284f909fe1bcc8558a5c897b0bfc17c84bca15712e411d90ae823306f418182f90e3a433c8558a190bf659ec1249163046204644dd8661136127864d183c1037a1c7c38e87090e16122425782ab2d0221f69eb887c934706f438f871d211e172c4d190f30e121c2c24484af055659a4a1a942121a1268e84782f905fe1ba415784bd857e27ba11bd5d50dce059c7ca85a9097a597411b44bd9ef63dfc18182f905fe173c2e682bf1f4a0924b308f9c846f04847c58f7b0e421c7c38e858b097a3e9411b9669095e1c2211bc5cb00ba06f438f871d0e1208dc38544bd9f163dfc7bd872105f21c7417f86e9055e0afca0e89e1134617ec25e541d877617f47abc6b11f510486390871f06d6507208fc11f02423d5c0b08784ad131c84281830509f213c487990d92d0f0dac9dd5685822a043c80f568382263dbab40c115212d59fe08a90feacfb17440f8567b8e3a42e24d1c1bd06060be438e865f0462046412489bb134619842fd8a72a05b00b42c7902cacf311c436e509fa11e424c1f7909eaceb0424829505b809e227a25ec6811f39062e027836b0e421c7c38e81672cba162c2c696752cee062c38984ab0979062e0c5905a897b1c7c27c871d09fe1c2c25e56778212413ab3ac71f0e3a59d48a190e30e260f2c255911caceb1c7c38e83cf079a43cc86f967389561c4ab38c3c7079a4362b37c473204522ce2c788b29ccf04247ca4897a23a0f1c7c846e785fe0be415e84f909fe07c483388970be617342e884c31cce3e94855905b22261b9c895823b22e1399e17c82ff057a399c81dc30305f2092485b90932cc2442a733c30305f2092438e966f2076428c15884951ada399c3318e60acdf0abcb3790571ada08c481f566f855e1254731566dacd208ec88c966ba1f60f047d4489782ce0bfc17c82bd03e216a483387210e3e59742c581f1112e0dac17f82f9057a59b4b35966f13ce3e9488983c121e559be7bd90930782423ab36c2ff05f20af42fd823b215e45c44f3c2af13dd08ee38d871d0475225e17f82f9057a06f427c84ff06d6130c44b903b2126425c855848d0562279a44bc36b2cd259b482d904b112e4122b36c2ad13dd59ae27c84ff06d6130c17f82f9057a1c744f08a11143a1bcc85582ad20b559a6b348f9121fe0f0486f5669acd23e141e290d8acd3))) (q (ReplayFast.packedGroup 6 0x10bc38d876d085217c42e783ef03a24edc2f9913309f20e6427f84b90dce1a44869476f822a42ea373c48d1e610fbe27f84f108fa13e41cc84b9229e439c89083ef013918d6002871f0e3604cc87486dc8be7028c00290eb224a452c8b180330b32226c40e9323282a26742f4d15f026640aa2f1d0270266453a238d0f3013a0ff47ef41a9a1f644cca1b916c832f00142d485e305f20c0c12680a3032e3f047eb8fad046a106c6c34197800a16a42f182f9060609340e880a30e42140c38f82f109f213c427f81670352088ca798017001e162c80785b7032e431c9b290eb265a452a0d4c02d000a16a42f182f90606093405187210a0613e4278871b09fe1ab42f881a9240a4e0c1fb85b7040a065c86390a326ca0724b22419788e2422c7f7806d047a065a238d1691fd607241188c4283a316a41cc800509f213c427f8f851eae07447d086050bfe0f9c2e7847d1f2212e47d283ef88a6123478d41d1800a04cc49d8f6f02263e42051c3bb014607441f793612cd217a4238966a8be31c8438d86ad0ca517a61dd83ef26c2028c0e89669223211c62ab84708bc7173443144718e361c74358876c87df07441dd80050c0a001428184f107de2404356841087df0c0c178954083a3074405196571f2a440c1e2876f112d0ad6b388f8b077e3e120e8c0a30776001418182f103a259a408b890083a307441e383bf0ede3e120e8c0a31f160f342f841a98d5a1802051c79f0be6048405186e721c5002e366888b111e1dec3d2800b0101028e2f983bb079e178c05181e303a206a4a09908e8353059c2da83792115028e1b58399000a1c84281830509f213c40b380a3120216d49e5965d26c21f4c102837927760a1c2db85d707ee113c15a81a9224a458c238915f0d6e1b34445868907620ecc82b41a9acba16dc2da83ef0bd222cc346869303510fbe9b083f7000a2404102886f10da21e434483ef0c121a3c31a43ef89f20dac0b384f10e42140c18285b527760fbc04e912107620ecc82942b5a13e428c304868f10f622ca051c00521be1f7487780a3211e4c8403288990556524424484ab21d643cc2dc89630d6e21ca051c1930b7e013c43e90eb12c621b4344948705560ecc0519045056a43ca4b1c5e90d2642ca3eec36b073200143908503060a13e417c84f105fe059c2d9837927765a2415f95b5211d178e2f9836b07320eec3908503060a13e4278871d02ce16342f1858f06f24eec84f87dd0fdf437cb2a90e704ca43ea3eec00505f20bfc3e989e108e20afcada912a8f3f17cc7c286e7800a1b9c48045f38be60f340b3879f06f20f247bd871f0e420dac2c585d709f213c4281830527763e947c8800505f20bfc1d98f73058e0ad47ce8f7b06060be41248f7f0396196a3cfc5f307920f341dd856b8b6616bc2c9836105f20bfca7c804900c601947b98f7b1f223e647d08f6b0b7e21f47ce8609047a15ac7d282bd014515ae0b086b7056a15ac3ee819c8be704842f98f948243059c2d481208be70f2c2f9911c8cb708c462045f3876659da051c71f0e3a176cb39402fa642258c44c4005814600bc1dd9413005e001405181e71f16440c1e783cd21fe17c63b790d8805f001405181e7037a00bc3cf89e72206284c2f985af0b66060c0c09107221e3acc2f8886f2646220c3f7844f27ca406a2f9c79f0146079c00289e72206164c85b85f30cb6390c7614ff38d5244627a9c43113e93b0e88387210a061c7c2788fc70822219c10583fd221625d49e74e4386060bc4111465b8146079c00289e7220600bc3cf80330e421c6c721886f2646220c1c28109089e0fdc08790490cb6406c61a817b27c9390e509800513ce028c0f39103037a17c2509c00513ce028c85b81e722061c8438e868d0d264e2c88549e782ce028c1bc8181030616cc2d785df0f3e17cc01781e7037a13c427f8a13217e430c72189e71d65390e390871d0d1a1a3c34090c69427059c05183790302060c2d985af0bbe1e7c2f9802f037a1c8438e8e431ea6284c7614f538146079c017816706f216cc2f985df0306060472196769d8759d4759c5f110de4c8c81681091f69390e27884ff13cf4d5c23e89e694271a3434a86930d02452a4f3d3e52d091e7e2f9802f000a028c86c86ed8bbe042408a904526ae437a2f9c02f000a028c0b385b506f21dbcb3f43798e421c7c1b595f0805f001405181e70e421c7c0b38f951f160dac2ef80652cba162c2d785b31f3254fc0de8fa11efe1a542f8886f26463e147c8941500723d9a004c6810d523ea2002c0a303ce06f4390871f005e3e547bf879f001221b49d980051f0a0da42da93cf0be50016051802f000a3e443cf81e7073213c427f837107d20de42d98fa108fa114c7594379805e028c0f38f95037a00141cc837107d2164c1bc879f1efe0024437932306c61c8438f871d02ce3ea44f38f991ea628547618a13279e162c7ce81a70bba182472186ed1f493d4e7ca81bd1efe002443693b30d5217ca4f3c6af0d971c8438d865307ee3d9c01c838486f300bc05181e71f2a3dfc390871d0d1a1a4c9c58f9c80134fccb2785f10b1a279c7c240058f3e028c0f3802f1f2a16f47bf81bd0e3a00144108875114e52947cc8fa104ca3ea2002c1670e3e1c8400280a3005e079c7ca879f00123dcc1bc86cb0b16009c03080ff1ed6) (q (ReplayFast.packedGroup 6 0x21bc99183a3044e00cc7cc42278746164c051800506fe089c0c6856d0b66453ca0a912107b64d5cb3a856a844f028c00282f109e20104113902702720f6c05a8aac8747028c0029585033200ac1d142678146059c87390eb216616bc1bc908f1142013c7c241d18146059c0e88237281e16bc1bc90a6846f164c05190c70b7217b20e8c0a310de4c8c0e890c31f8200e41c283f7023e1abc86941d190da1a24437932306d6028c00287210a060c1427c84f102ce07448a585af1fae0de49dd80392146458c1d890570766449440694150bd1074643793230b26028c00285b90d26074463c83db044e16bc08f86cb07ee00cc1be4227800a44847cc880d0832178a0e8c86d0d1207441b583030e3e0bc40b385df2af2088a0e8c30305e20744357822283a342bc11884571f510666390871b2ba1065e0e7908a823f1c8438d9464807b00f42628227033216f41f7803d032e0e64051965503a217b443693b3023e122c7c2411f898a13fc278847d023d07460cc83ef007a12940e884531f41074601e84c509fe13c423e83ef032e0e6408fc0a3000a047a0ccc3ef007a13140cb83990146001427884ff21c6066423e913f08a6047a0ccc19721c60fbc01e84c50732028c002813321d2408c22a811f87d231ca02dcf9903c6430a01ec0a300b600f40cc811f21be07447ac85910b7a1c54a52886f10da4c8c9d983a51f21047e0cc803d00b6028c11b82671f5216442de94a510de21b443a93232766047c8b84267846e065c837411fa1f601441b1871502120e940198f552212047a11bc237007a066402d8197014600142ab85910e361c743b688bd0d1a109c1aa90850b7a17ac43887eb10da4ecc43793230e2a1c6c38e8ca9190a32dc65a85232b325844341826705c642cc1d28f7e846f066401e805b01461c5438d871d046e155c75e8ec71d8a16442de83630a46150442a8857259e4b5c3a3874505b20b8c19e872b0d1e18241d6886d10fe19c420988270d72285c3bd4237832e41bc0cc803d1ec643ec2c885bd00b6028c38a85ed10de21b499193b3074a3ea20ccc05b032e450c88e81992212399c82741998146426c7ca81cd046e175489d81731ff500f601e8197223a44fc0cc913721c6028c85f8599228e08ec354913b04cb219c7e741998e3a09948a3403d8e3a00f42c9858f0fdd00f602d80a30e2a0664437886d26464ecc01e8f6121de3e841d2c5bd006650fc08490d112660df421c852707da126a01ec005026600f480b810f1f0900f600281330b66028c38f871b0dba113c1bf8883007a3dba0ccc199224e089e2d98634833316f40518005033204cc11385eb0d1a08ec819810f1f51089e02d81e5039e0784845800502663e947b78931020a3dca0ccc0a30332078486541998bd61a3411d916c80b706640cb80a3000a016c88e843118f607460f090ba80b7065c02d8199074a016c0cb80050332089c1f78f95014644ec8a386af226e16642f387410c12155c7ad87150e361c74218893f18ee150442a81d10e82171c1b184910dd6209c41d8413104224ca0e8cc770a82215c41e893f0c1216642e3836321a22074991886503a250fc35d810f08bd179e38e8c9708363fea1f7c1972109016e1138199032e421405185c70d1a505c43693b310ea0b14437932300b6518480485c70d1a028ca0b886f264621d4162805b0d5e0fbc05185931f323dfc4338f6687df171c346879d282d016e02d86af0d52452c7ce902d1fad016e0518fa900b6473a113d0fb032e438c0cc85c706c6028c002871d0d5e1aa487390b321d6163c30488a703c221bc43693b31f0a43444a88227196d074630486b710ca058c0b2895d1292255c3a186e68333066411d81d1032e447486f91250b26028c390871d07de4e2c84b43ef80ba227a02dc05100b506660e8819701461c8438e914722ce43ec2c983ef22b6434c34a86870d0208a42ec8199215d0fbe2c980a30e421c6c2d78653240a3f841fb820500720df440987a50c1640220e8c3ef03a2179c34990d28bcf065c0e8800520de32ba0e8c3ef0476437c2c981d10ada171c05187210a0613e4278871b09fe179c32987a121760fdc01c81e10efe515a2f3c23b01460fbc89083ad10da1a3c86f859309f20e6437484ff0972001485d81e10aba171c1b187150e3a32cc653894d19421d042a084910dd621543bd86090c1a3d7441343ef832e17cc88e41d1832e1c8438f816703a20fbc2c585e70be708ec8a345e7800a065c1cc871d210a253c4af86930cc249021f7c1970b5e0fbc2f3868f0d2242fa2f3c197226e1a4c86143ef832e16bc2c685c701460fbc89b85e710da4ecca308ffe87df18242d9858d03a2171c0cb83630146001438a871b07de3d6c89f86b70be61d043a191470aae3ec440e886502c6059453a8a630dcf1c943d685408be71adc38e8a791966219444a82cf0de90fbe30485c706c6179c43693b328c229bc3bd86b7200d07462e386e9032e0e641b180a309f213fc88e90df0972164c0e885af0b664484893868f0c121adc2f3886f14de21920e8c59301461c84281871f09f213c438d871d09fe059c2c581d12242194c3d090bb07ee00e434994bf06f907463478609118a29ec52c86eb2071065e0cb85a9086200142ff871d085e1c6c3b685cf22e2065c1f385a90c6a10c400285ff0e3a) (ReplayFast.packedGroup 6 0x24a1e8c39b021e0f421f1c16302ca1eba0aac04d02aa133c04a854883a3096c9b8415582aa4f8c227812b0e4616042bd8573004e007c00b85850046274c06981d11452146c51f83ed07aa18743188983044253d400289af25ce0f8c3d9883487c74b4c96793991fda249429d8a6c87ab200440741d1809a1c8c2c0857b0ae60dac2c28369085a299451f81d107aa260c32a86271092469493991e511560f1c20d88870d2d0f5651f85850ae615ec2c0842d14ca01341b5836925d605e480289af0d0a516430e866524ea221434b83c7234d07462c285730af6160453283bb06d60da4300894b012617940ef91a282ab4f8c02683bb063216042bd857306d616141b4837303a2055442b854913a628ac2168a6521ae1ef4457880f109218744c1900529ea18044a589af04b2024a026c04d14d60ece2178a188763157489743ad8aba44ca1d2c31b074709e442e404d809a28c42148a18809b01341bc8857046f1ed496b894107fa203a04ad60310ad01360908a6b14321c8c0268095074610c42148777146201ec11b898714820c7429092f10a8e26c442a92d32732054449343a3824229ac4a083858f6a215c1bcc3790a8d08de18c9651188e18942738800812b1c8c2c085730c3a1abc40786530eda22b4206871d105a151c28e85250a424b9c092891a809b04845358a1906d243dc87d809525ce14742a388570f6a4b5c40d8941101e00d41b4836b24ee16042bd8573086246a48f3925722d234749449281009a0f9c2ff928b24fa06f4355409586d20dac93b812114d6286409587230b0215ec2b984310852194c28d91cb2352479c92b9287005a014403691691a3a4a24940868507ce17fc1148237037a215c03585470f2e149429087a7012904862ae855502410dfe3db883f08b90b16162854486f3148452242c58a42147c51e426789962972132c4d114a508de3da92d719ba206a113c4d1141d078e980880e83a31ed496b881b08b2525a0d4c6c701563eaa0c5c71d0a6a4b9a0aac45308aa3eaa090c36921ee43ec2a792e6823f183c309824c822f15b42bb86568147014401887cc81274954af3405d862e189c395405b88fe557c240404d8ea21a0201ec40b0b560e3c23b84670d5e1cbca3b854d086900766548f3b0bca3af2004d3252afe142c0ae4007807e0dfa002c01d000a001c09980092d0a5a0a00ec005000e04cc004801c805f2c9c75e8ec71d8a148cb14401dad0a3e42003c005000e240400e954306060bc4049401d800e597401e85dd0baa00bc1f180a3210a00744d18f94803b001c01783e3210a597401e85dd0baa0f542db85b50146013400e886d0d12016c849910b12d242da02dc86d2766028c02d90c728c23fba02dc0a310da014434480092cb2400ca0c9680809b3e2c7bf8f9d1ef60174450403d800e00bc1ea83e3000a4f2c17f8f8f001213e438e84ff0972421455c8cb7194614a401e8fa51f2212347c5403d8e3632d417882ff022a2174899855d10ae151c654402f800a001c17889010606045a004c005000e4f2c17882ff07c20552003c03d0012001c7ca81211f15001e004803d005e440c01e800505f20bfc00385cf0ba6444c84982bf039a56d2003c03d0b52001c00287210e3e1c740b3858b009a42dc25e894f0d221a04885404d807a077c85b402f82420024017913b21c6001c2cc80a304ca42fa017c00902421c8438e85d715b90026026802f0e421c7402d8f9d0bae002202dc03d1f1500be026802f00b600f488585e1014600140f2811f07d23fcc63c411fa2163fcc11d911880b7001c01e8695216d00be02680070b1e016c1ed819907b61784051800505f20bfc0f2811f26ae00bc15e90572146318c158818a823f177c2ed90a320b6458a02dc04d000a016c2df85bb022a425c8958109268e412a02dc5e1210a001c051805b264621bca0f405b86d6028c390871f0e3a059c08a91250bae162c34085b30d5206a2026c0070b1e178405180050c1216e4026805b21663dfc8428361023e042481f876f0e3a0f6c2568c7f127e51ac63a88650dd6433a08fc5b90d1e163c051886f03ca17aa02dc03d216d013602685b9000e1a3c2c780a300b63e140f185eb10da1a2408f86ed211d047e118845680b7001c051858f10ce01342f08005210a51fc437886d26461a247b3803302120e147da805b045208c43e88fbc80b7018c01985b9000e1874051800502ce115c7de85df26420de49a383b326720aac2d984711f96122440a8fda809f0454899404d800e163c01e80a321b2219c7e34007807a016c86c91071f163f1c01c804f220642dc05187210e3a078c003947f22161a8c08f804d07ee424c1c288112c790136351938a800f164c7e38039014621bc43a93230f460b141d1837f00d608142278007009a01f4824812b016a4ea480d404fa16e16bc05185f10d5a3e2c027909308524e0a027c7210e3a0724027963d0f2e1a24a0c8b972215016e05187210e3e059c1b5812100b6438c89b85af1f9e0de42c590bf0072426c2db85d7227608c47ca81c9009e543cb1e405b86d61c8438f871d02ce016c2eb858b0d0216bc354915a8333504c43e405b82ce06640cb83790b5e016a0cbc1970397072c0f18f7a8333099c0e88199218608dc98883a283331c8438d8227229648142168198844f028c2dc869328fe)))) (q (q (ReplayFast.packedGroup 6 0x49948e6805700da4cb4955885310f61164329485386d249f4019836b25220fbc1af8027003e14dc3a880fb255e48844298495103a230ca5e892092eb0c7c3b0835c92d30fbc50c482b8c5220aa4b3c5150ca9258e28993aa92af0ecc535836b004e007c1b7826709761c1407c4933821e47ca484c8fb11c223ae1878c468c6b18d49634589861e4e4210bc217124e24b4484804d06262324b28895d1231085e10b85891411085e10b88eb061e0c4c4df48eb910a25744ab9651126627da10bc04d110a12f410b88ea92bb0db41b485170822187424b458994be162499f878892af249c500821714b125561a2887292a30c34b24494f861e59224a6c04d11e1252e292878b0b0215cc3918653061e4fe43958c4704b615ac4d28949864e4bc24a3d575137d24fe1aa815c842f132c10b95fc92670ccc51388b389962056070952e8b1357f452f43858b12009c00f8385102a1d748aa84590a6e03ec495832b113a1464abf8647116604e2498c0e1147922ce133853f12ce4dec8e69239244222cc070897e9167081c9324815885a205244fc67b2b492056518889f070a048c38e8931102a144c973851d148a151c42a893325a619ec4594815948a1c741c28123102a4b9c29b851d07da2a04529892b14ba1c5c08e8439098e533240ac81509d62214ac78547267e22ca498c14b070920361dd880c902b205452247eb869e1faa40ac89f070a048c38e8931102a4b9c3a78932927709748a449338a422a04495951b0a8e023442b89b725ae213cab9898c92630e142898521113e151c42b886125ae1e4c2b985850dba048c38e8a8114a6213caba898d13b60b344f7827925c226dc9b88257133e2552492d53510ad235e0928814870b0e142ef48c589a2150c45ed31f21ad0e1644f83550a7e0574092881511ee0e1444f830d0a22435c52948a191ca0134523489f8e3a14fc00f8431113e034c50c83ef09c61384288853725cd227e46285251142281c0ab84310a7e007c069889f0a6e099c27083ef117a237244fc8c5027622842168a070eca055c38e853f2b1e4b9c44f851a918b281c0a8892a917b21fc4e048b3948a24ac9cc89b6914f271c4b5894311ad228622f8a0690eb21d4464489f910a15cc01380170b0a0da406586df090613142a1885510ae4b4c3da892b113e4e6c19d939913ca1e6c9ce8a3c913f234c4d089948bcf14842a0885525a6179c091842d13ee56644b6962b2732277c970899a911f0d143f582ed21f922162908525123521fe2a1887da63e268243dc1230a2e4b9a43cc34506b921d6026892c90e70c6c1ae4871868a1d94433c31d06b9218e7e2835c907f487c907921923b245a48e248158e3a4392409c3290c8e1cda408c3292a8d203627183ee8fdf14443b586472af91fae33d824c8fbb0d0c3e6c31f06b91ede0fb825518511eb63b5884c8f4f0da41b794a28f4b0cac09c479f863655a23cec32505451dfe1b4836f0db21dbe28884848e870db41b4865126291d061b4836f08ff144423f44598e36048c28c92e6826b4a1c22c8135240d1bd637a88f68e4b238447d88cf109e22b438ac82d0a911bd628885da8ddb09e41a082bc8dcf0134519898f12861b2e98f85488d5721d49f94671816a289231ac04d016a2952309d2f10d09183619e92468c17048426d85908c030cd434145f381ae1ba425f45f1897e17ae06b92c48bd34e242a045e7809a236a2f1c08d23e1177e47b85db809a2a022dfcfed137116ee48482d312211436091850d031516e604392e68b6b28d4427899087670fbc1d94599803e034a2c8ca1b009a23722b5c56b145a18c44c3456b8c4a189c4ba45278a6612ea25ec8db08af01345044453869650321f7c36906d6114c22a845706d20dac22983ef08a9126e92983c124b1122ea44845c8753171c1d444578d6258fa22ad26f078a0f3c1e5927088a7115424586b108a6115a245c36906d658fa23bc5370a0d114e1b5836908a611c61de83c32345117e18d90fc88af0dac1b491aa88ab0da41b583bb0af615cc22a95d30bfa46ca22ac5730af60eec1b58455077a0f242fe91ac88ab0da42b9857b077646841b5919f078617f48d14453a33e10661e491ac88270a7411043b18a4a0cdca9843ad80ba233a026c04d004604862ac812106d60eb4209855d07620ef488a43ad82420dac2ae83ad077a4462209c36d06de15542a7850687df0eec2bd85730bf9008e0118a6a846f0c840bc92e905f60a7a0f1c1e310350556aff8942804701341dd8023086a008c1bc885725ae203c30e81550f6a08dc1b683690822143c4be89a1139e0f4696b880f0c3a57e211bd4970d8e206c05587230b0215cc1b482050caa250c02e8a2d25f6293a011c04d085a008c26a854910ae1ed496b83d11282203c105823687a30dac1b480930d6249741e0919c846f013426a854910aa215c96987b525ae08dc4d0880f138e28844ba861d200a53d44a289a504ae4e644fb81511231008e2168155009a13542a4885710b61ed496b882512822684407861d07de082c1e8868d004e007c00b8369004625ec4e5900529ea506c4a389a700d2095c1e991731786463a1e8c04d09aa152442b87b525ae203ca4b8597103602b44d0885b104a046c1e88a310a4213542a488550e2e0fb4413840d8d721fe444586cc87df0dac1b492570d62) (q (ReplayFast.packedGroup 6 0x138c2c8876113290f660ad8157065a2034464808708520f64486804d131e0c7c3b0932509d64e3a486ca7302b629ac026890d148e28843b086292b15243618a88e98a422312464c97d141e293c4748429144a20ac51c432d82b60cb421488c9101a283a464c15b14d6055c19685db0852089c2a188570f6a203446e891912dd089e26283ef044d0cb60a8815b14d6055c4c1885510ae4b4c96787b51206148c196890d11920cfc42f813f0dd2035ca8b88a7134223c4ab888e4921b29cc4e38339067e24324e3d55514890cb60ad8a6b065a0d0c613894514e5270619f879a937f24ac0708a5c8e1715ec2c2870b06d6009c00f80f9097e14f24d7d22d03b2466a3ffc33d0ffd1d561a28754934f25bc506884f1435234e47f8fed11a52636ae48a6092330c5486b45db8a46176a481c8ff146a250c4c848c9923223244a1890292bf082485d495b8f161caa4a6ca47144218c44bd476f86061dba4a2c6630cc2269a461c9ef150a1bcc52e4875803e034c973859985e20c0c002821c810f021c53585018ab20eca142c11b05cd021e461865f010e0a140a588e0850b055c043c65f1186021c8448285184e0cfc0a88874810f230c32f808721120a12043c0870ed60c7c461865f184e0cb41ae4285850a230c291865f184e151c19f85990a0244344884925ab0e498c3a448e1a11257bc48848cfacce0a7a461c087070a2a12373c2d712bd176e2908a4a8b330cd419c89de8a031c6432f885510ae4b3c99487490e8a0b8c19a89f713fe27e41f68501083915ae18d94ce8aa310c446e44bd85a62772232c339184d0eb636589a086db28cc54388fb131e148c4924285885a021a09ad1a9135e46c2043c55112b60a1485c85db026a021c28588a105de4c9209ac59912b6119414285db098a197c5358135131a1524430879310ae4b5c1d684bd0f6a0db41b4856b262a23822b5c36d06d24c544b344bd897a267443a898f042f0cccb1141358bb6119485c85990aa2256c142865f06da0da409a8517082104d6abf812314d613142a4885725ae1c74a77856b0a4a04d4973853709be313c10b4135aafe15cc2c283690a261b7495e8135149e27ec4e0897c8b33119414290b90bb6131432f815314d6052c2a4885725ae1ed446b85990a1e14541d688fb0c6a28221d6c94d009a0eb22ccc8d70dce1444467455188ca0a1485c85db098a197c3a785990aa229ac46187770a221454467c54910ae1ed44b388cf128a250c33892c6919f233c86e897c91c3152442b87b5128a250c516826111c1251647889451381259e46d896d128627da470c8e112a224624adc28521721c7430e8967137e1d3c4ad49c184c2214a4dfd0b9050a16042b986550cae1c742ed89bf0a1a21ec195889d0a6e4dec7b449bf850a16042b986550c3a42e44df8a6b000622824dfd0b9050a259c46b8465296d26be1df91bc92b7000c973446588ca256a2dcc42909c5119685c815b08ca055c142871d0bb613ac27189af085216e24d7c8792171259e2c0857312ce195a4a2c8f10c522382043c71d0a6a154c2c085730caa0db41b492e7082215ac04345b98b0215cc32a851b0ad616e23b3c7610bbd11960ab90b9050a1c742ed801f128a11943b3876102a226bc06992e6935f29ac262850f135e233c46488e12a0223ea4d7c50f14d61314026898f146624b42928925924a15024cec8f1009a29da2b5c56b14ee263c3148a3288cb251485c871d0bb6267423285112b9a55f24d1c36d06d258d24cec28502ae176c262895b0a12143c3738a6a92b7251485c85998e3a16649734945a17214d4535874f09d6055c14285db098a25142c085730cae55f43734945a17214d42ed8537126b10a427049098a264b9c29b84e090d324d44a2959912b50a1614290b90a1a0c9c091871d0bb616042bd85850d0a0d3c0fc830712124b9c29b84df0272313c10e824725e259340cf886892130c9c2c085730a2e146432992f0850b16642ef90b90e3a16042bd8685069e0ca40fc83070ae6007c00b8247050a539c10e428583f2009c2c282849143142c0c548898ec2157a142c63325d20a12429d61f0a911dbe002821e8e4b0cfc92346e78dce1c923a1c5810ae6195c9a288a68c27491cac3861288cb0db41b4836f08ca118c3b742b5856a595a309c3351221176e2c0857b0d020ecc53588530c2626741f78a070e862284290854710ae4b5c21485db004624244a645db8bb623ea3a1ca1b00462372309c99d076629ac1f789a30c261454214874311ae28544fa891512de09844a84613876629ac4d1801f01a616042bd8685069e1c7421a8889135e184c5208a2d130e14844dcd5ab1285184e2b99441076610d44d1899d0c2628844fc897b04c218a403d91c6935f007c00b832903f20874a7482468c2722242f083b314d6197c964885710b61ed444386970d3618744d286131319269618a820b0261268e42983b314d60fbc32f88f111ba2394214888911c21784964885b110e1a5c30e8629119e184e1948612933b16042bd8681133a21e63b0831f10f1267642985de8c2716042bd8612932b02d48ff4983910a151a429c5810af6214c34049578a461494497485382ae0ecc42988c38e9e11643bb4853876629ac1b5836f0296214c133853712ae12e2429c71d07de16042b9836b06d247b4948927d236e) (ReplayFast.packedGroup 6 0x8e0268a070046005c09b84d714d601340ae8a85125613142a48855259e4b4c96288592b0e005c1b58741020a042452280c7083645e209bc017009a0ecc0ae87a7018e04dc25e8a0a826f04dc02683b314d62214011836f031627e447085470cde21544cd887727de1c2a0c5c3b314d60dac98e92d3259e4b142f99576826f01341d9815d002e1e9c06385ba8047008c0c58017026e29ac26d8121122904de00b804d03162484013801f01f604da0c5c017009a021c0c58a3d004613141138a6b02ba14f4091851325ce263417c8303011a09344d6422789b60484508418b8046005c0c58a6b09b6048450c418b804e007c07d8017009a04de29f815d0a7a048c289845925ce01342bd836b0b0a1dc4384911920be12548b84023802e01342b985850766057429e87a712c6116406386de802f29140c5850114d60e141b5801f0a4210c406982270a86215496992cf002e008c09b8a1d141e55dc45382c50dd215440a5853d122a138c2f841378a022032011c04d101a3d4a00bc50114d6062c2188227085a14840268017026e008c7a984f110ea23c209bc245002e1404535818b0a4210b421882270a86215c96b8855259e0c3c132872b10ea187428d813706be052c111845705f60bd41668fed13323f8c4824245802e1404535818b070a01342908431044e150c42b87b510aa4b3c969836b06de28245438a1b0c6a55dc1f788fb0dd213740a584c30bd624b200bc50114d6062c1c285210862089c2a188570f6a215496784f9004618d400b8a8711f616fc0a5892d2c564fbc4f840178a0229ac0c583850a4210b421882270a86215c3da84f9004618d427592d710aa4b3c00f80d30af6009c00b830f20521cac363861d04ca08841af88d302960c9c16684570272088c7f680d1052a0bd44828999133e0914854435f810e4bc4174933c84cb29ac1c28521044e150c42b92d720520c3c395859710aa4b3c043835f0b6a269c166957721120fbc2e086b70cce137416b848910d222fc37b95a5112a2304432402394d61484026854510ae4b5c504802311b6052c132445790aa4b4c0c5850114d60e140438a57125e13449cc962b137627ccad286e6858b0c3445e4265809a27ec4888a090bce251a0c5c08708ae09941d9855b0aa6152c0c582f70eb1099622b804d010e29ac4068265058a1ddc9cf815d140e1c745398613085221ec50d851d061e2572309c087273e24ac199962b129654bc4f880e1273a297a162ca6b08ae0134043861302ba3594162804d140d184e535845704ca116429b84df0296009c00f80fb101a021c1b589bf107d057e043815f1141115e280804d14d6115c4fd8a0b14021344291854510aa215c96787b5154a266c338896d1232236c0a587670c2519c6026808703f219c44888743869a0932338c5230a8a2154026962b1f92277a22bc4570e3601345358027002e212c0ae895702460cac28c867114ae29ec49784d129d658ac2a289f310c21e4c10b8a4b132202344dd813925c20342338c457009a212c0ae845914d6255c2a3885525a64b3c338853d0e8623242718519065601342c0857308521dd43bf889d0cae535485e9366909729ac0a588e50a46212a472c14b14ae23fc47284d1258e1ed42ed93b48bbf052c2ef445794d609945428a7308ae0cd492386611489115e0268a0b08ae280446d814b12223f644fc474392ae26c44d584d10e865342486c30f27f123dea7593f9046a491a2dfc5bf148d22fe2e0835f061e1ca439582cd0d6e18244a685970dee3fb444a88bf10c923c61f784c5009a5562472c0b514ad237629a875291930cd41b595770dd212fc06b92c512365554493484ba112151c42b87b51096198447890dd149d229e38d845925ce2374288830d044e283c45e87ec9097239486e8a388eff4c9439a832529a91d9e0268a01141619844fc42c5859a23dc4f7830d0e0a099c1628a5d10aa215c96987b52bfa435c4958a530a22235a3a0c04d140e0b4c4ed432d889e212a026c15b14d605443a089570a8e2154967832d009a021c3b3892f154a22dc482476782b629ac0a8874112ae151c42a92cf25a60cb43b38743154a4e645254767809a021c45b4743a59e26ec4a289248e83055c3b3834510ce0132196c32d0e8229ec1a2815712ea26723a0c32d02a2249c0ad8a6b0a4a0134043854710aa4b3c45b89b10ce32a947f68a40856f14ec049427384e60ada2c8c3412a2d0f662918aa487630cf4b254379a3c6520c936436d86864c2a1b4c0df07610cb60ab85df009a056c323876b2afa144440684311431024e3b0938e809b055c0ad8a6b01260e14216843107b20cb42c883ef098a01341b6432d87b2056c5358093070a176c216868d02ae0da42a188570f6a0cb4ae5887f12d61eb44064369812610c42628968865b0c544a1812f015619c4059877f114d024e196815707b2177c1bc885510ae4b3c3da8093130e26844b5884d0efe1d84055897b132204bc16c95548127056c53583d9065a055c2ef837910ae1ed4288857b0ae60dac00b836906de0c54b05812f015612143bf81910e8210a44d185fd14321cbc0498207231648dc1e092328e83177c18a812f01561d0426283ad0e850de60ad837914d50f660ab88f6865b055c47b815b02ae0cb440688c907b2056c535880d02ae009c00b80cd044e))) (q (ReplayFast.packedGroup 6 0x441a132c5950e363e2c7d08c2327e60a1c4379323000e113c32e422590de10ec9609112841b001428184f909e213fc834906d000a419400281e1094a3dda104d413006107be08c803103de504c2f0889721fd07be1e783c328263e2a01ec209216d00c608c85e1009e0014181830505e20bfc0cb81ef0562099401882671eee3e447d083c91f0a54a401e829f1ede3e647b382250419099e00283030a060c1417884f909e20bfc27f83cf079a41c489390df2a5200f414f901f224208943d0820d851a083461242659ef60f3c84b4031800a0bfc17886c7054217840f7819705f200c47bb8f91051e0f0c1338f8b28d60af47b982ad18ad00c600282ff05e21b1c1508197079e0f1c83890ff00620abca8e82650f9651ac344944d20950ac608c81970bc200140f78c7a855f0a3c8934291851e443a132c2ff05f20afc84b82652255099e7d280051eee0be417f8f7b057e09960e087728233046438d804f0e3a099413385f707c9099e358860484cb005c00287210e3e09942c585d30d62354a132c57d0c05075e00281d721020a4480641d7851e40ba04fc005013e41947e0820d218507560029083051a40c208cc04f000a41d485f81d305e20bfc0f98119054244fc14790bf000a41d42cc8c25040e3f3a08cc119000a41d47ca8031217e440c133805103ae438c2d081d51f9d04667ca82f905fe0464a098265057d046600281f31f2a4c84132909b22860abc08c42679f2a440c15a83c502e6447208cc00503e63e5483a90bf03a60c0c17c819302321aa489d82490cb5046611d811884cb51acb3b41d7800a1c7c178871b05fe54a42d8829f0dbd06fe002906482e71c7c38d85b12cf1053e0eb81bf213503ee28184f909e213fc1178978813f001407d809f20f103ee10482071fa5027e1058fb880cb2da463f8c43010e31c202cc05900ca36bc3308db480cb19bc3328f3480b33c0c6cc86631df9013e7d4804f228e0164032911928d60e12032c005210e16540ec8031078e4fcc08a886f22664d7c04f4059a2e2013c8a380591f5200148438065223203ec0f9932081f700148438fa903b242bc0f795b480cb16540ec8031078e4fcc72282c929b9013e7d4804f00b20194833917080cb005c1b58059000a1c8438f82f105fe0d7c1508df31bb2275c15782b1215e417c2e983b70b1644642d3966a80b30194133801700ca05a400290870e420c0c38f82f105fe01648a385d30b1616942d385a30fea45b4b35915b21a6087c147820919ad01667d480590709027e162817680b316f400290870b2a3ea41e3805903b200c49f98115021e21bc436913320664d7c9d9809f2a3a05dc868916d050e122423a80fb09ba053c0674065855600148438fa903b200c417c871d05fe42bc15f82bd28d64464a1a87d726be547408a916d22660b14257817728b616548a34059800a421c7d481d900620be438e82ff00b20aac0b98065215e0af407b8063223250d43eb935f2a3a04548b6913328b60b149bf914680cb016400290871f52076401887210e3e13e417c871d034a019403081b10356052488c829304ca451c1e385bd18fe310c5b480872781099600290871f52076417882ff0b4a169c3fa916d2cd60a3c62c417385f20bfc15f8061058101667d4805900c20e1202cc17322e201647a7911880b305cc8b890af000a421c7d481d90e421c7402c87db127a08a4804823d2cbe459a02cd0af0b9605cc8b88005210e3ea40ec80310e3e1c7440b8115226609948b6951d0f961a2449e805920be12bc8048713047a17548b342658e361c74303942720ce113c87d8883228d05ce8578049000a421c7d481d900621c8438e93db0fae1f6c9af88212a3a45b41d98063201244641b7817304ca459c0f786a7172d0ece7d483858212417a1b7cfa9113659aca13913286bf001438f82f10e360bfc1af436b800a421c38f871b050e0a3c9e2916c86bf169446793c4858b0014843871b050e0a3c146916d28ba40ca133d4132231099617c82ff0dd20afc9d842458882135c23e412d816a04b2113d60f25c108461a2924483171d44384417185f60bb414f4045808a2404a7a94e482bf05c4108414798ba0b4c6364145802e16bc4b8413780264ffa090cacd0c522d4204ec0ab258d021e7f692d12731013613c8fe280470cd42918588803f52b442b4017813a007c0a98a6b002e008c09281210e364b9c29c82670a92215402692cf150a29147f689b6809b007c04e812502421c6c9738147002e054c0118539028a013453585db0296021c3ba884d0e81021e42b87b510aa4b3c043933d0af61614384804d085a259c481824d2aee0bec16088c28243177c00f409d803e005c0a586f4804f0d3499e402394d601340438385273e235c2888776803f008c09b850d14d6005c289871d02464b9c29b8267070a0484214854910ae4b5c42a92d3004e007c07d851d009a021c2c0857306d6057c4fc891113fe28044fb9399023a1e6c07083ed13360b641728c470ff6282419595730cae25b400486290e9a0274248921a82bf24ac01181370a1a29ac00b85130e3a048c973853704ce0e142a488610f262154969851d010e0ccc96281412bfa24c40468a59135a085cab9897e8243048450c41378046005c026815d0766057c305412180461c7400b804d07de04840ae81231211) (q (ReplayFast.packedGroup 6 0x7e4b07937708ad05ce19081728deb0c349c846e7821a044cb0292c48dcb0d1c17d82810a351b7ea4a868b8ca24bbc0998220898f0d2c8b542c5898e0b1210cc00504311a26092904c88e30f14238461385e64fd227bc2550fc9135e12a861287431d7427b416d82da0e8215ac4d7056915461a785508043004c010467586824dd2122c509048919c628a9616832f0bd40cb465b8c7e343a31bc71b200118d638d8e5e8c370bccaec4015802a4d72309c3171f7d183eb2e87308c170ca486041978606065a303c537270e130424646038a6e12343ab45f38a6e123e18f834501271d8424780928be31d747f843b78ebe0eda2f7c3290ca2088a2f6c1c523e208bc92745eb8e3651b22f3c34f060d177e193821c8bb7216411a9586806f00dc4b293ae8b97148cad545bf861a3e4a2ddc6a3049516d63318fe48b431ed442b87888b330d2488f452d8a5a55da2cad3c7027d162e29a87628b0f14949cd457da552561a2bad1b72442040c8ff42f18a461d220ebc4d10a89072e28c87a4829f149418b9650804b059c0a782e9039605b414f80ab05421b1c2ba8587004a1b740638a7d1f5623ca012c1cb02ce053c174816d053e0a8436c8015004a4c5a0e5c14f068227ac16489d6838b197c1bc82350462477a0b5c1f7114905a684a87b2829f05ac0a78025002a055c06585750b0e1c6c36f81d713ad053ea9c814f02d60bc42be85750bfe1ac41ae414fa85e05ac0a782f10e3605b40b3895902ae0a8414f81a91199053e0b48167029e42fc83281c52115053e0b481670396053c83a416b82d654e44a9831b0b1505ae1ae816b02da0d6c183816702d2070c2c2458b85aa275a2c4d3ad101d16160b4816703d2254a2c0c775264915ee29285310a5e3c2a2b9c2e9057913de31b85730eb213ac27b932505da186a2b9c2e905ea4c94277861a8ab7064c9be45538e0210ea2a8c67b0eb5152e0cf93748253049c09495bb00511436b07850c8a3709340ba82468a1b0c6c0fc83431bca051445b450188e2467a0edd187135e076c0f2918489ff58ac561417384f2089c38f80050ede05cc15044f98e2e1fea26dc33104a64bb2264c3e50f6513061009518835f06bc12544598c62116225ed2d5273112962d29326891f0d7c3ab40218042006c148448d8e021bec01d4459861e4b741ab414583f2051222bc1f9267a051612392f1028a087221dc5370ea50fbe3da92d710364b9439443e5a5a64e621dbc5350a161d5c1af8758876758549cc42198432086c18343a18b9e1b0c01d4385841602021b7c06d127217ba1b5c2a512024bea1afc5d5264a183c01e43058c1e175c01d42c58872147c24c42b58a66210a158c70f29621c22157c5b10e79005e00b952c855b005cac94291802e569a146c0171b2509ce00b95c284cf005c7ea40a9802e02a2132c0171ee108ee00b94b4844b005c7cd420d802e517a104c01722b907be00b8d5683bb005c7b641d5802e3b2a0cbc0171ef1064e00b8d1882ef005c7a84175802e25c20b9c0170991046600b957881f7005c33a40ed802e03b2073c0172b61035600b95ae817f005c05f40a3802e556a04fc0170981019600b93dc809f005c9e7403f802e4e5a01ec01701a900ee00b858a8053005c01440078636218a000c007000204642f0804f000a0c0c17c81eb048e08ec01e803b21163fac11a86a9214500ee01d8fef047a1aa4863403d8232001c0cb8c5080771aa407d40318a46256a003c1190bc200140f9803100763e8c2ec80070e3a421463f871b18fa310ca098c710cde3fb4885907d1f3a22d42ca92d7014601740ee403b8232178400281f3210a001c01884f905f21c740a48064800f0464a0985e1000a42140f982b50b32013c0008557000a0bc417f823b02e61abc150800703ae027c6124031809e000418182f904761aa4126400788e6138a000c001023200140ed81e120c900060189413006200f400084ff0a06001427c84f120da001c0f7803b0dd212e475b403b8062000427f800509f21c7c38e92c12105001e0028489091a123c841868b206d000600b81190062001c0f78169000a1c8438f82f109f21c7417f84ff0b2a00fc2d895290b160a7c2db85dd0bda12e4437935f000231646fa8df102ee069c01d8dcb0de640c2000c0170232165401881ef0e3e1c840b48007007e16c42c585b70bda21b49d9886f26be1c6ca9484ff09f2177425c86c7007a1c740ea80e7285612340008c751d763ae41d08851034658346c588a3259e3fb2073c28d203500fe00b81190b2a00c401e800703de05a40c980050e421c7c17884f90e3a0bfc27f82a1007e16b42c585b70bba17b425c886d1d6e31ec7638df3276614a40d3829127da3914246833904e500fe00282ff05e20a840f7803f229e0a3c6f9403f823216540f7803f05224fcc437935f02ea0a3c7ed403f800a0bfc17882a103de37ca01ec00703de0464002850309f213c427f90710b2a076c10490ff27e621bc9af93a7203e54a4893951d006e1e82003c1ef0062046401e90df2826001483881db0b2a1c7c38d90ff18464fcc14382af10de4c8c9af800701ce113c37285ab12be448201ec1ef00620464104820d007a04547c2403d8b2a1c7c27c871d09fe076c91d8265094a443c112803f0b2a1c7c38d932326be001c0738177089e0a1c37285ab007a) (ReplayFast.packedGroup 6 0x5341b0c2d3140906be1db88f50f9e23040d781570ac21c6444b883706ce0d84291854510ae20f422d86c70e32122c05586c9112e0b340a5890707aa242a2b0c719112e20dc1b383650e32148ca6682dd0a8a215c96b872905c61a0c2b485650ac20b4c16688930d9906be3e788c10e320edc0d788cd112e247a1dac6c70f3d0e5eb0c9570835f23d40ab8a7f0f9e230447a839710f60ed40d7844f189e152442a92cf05a627249ca842d114906be2a480ab10ae20f4464833505a627342918855259e1d2432f8519146e229c9ca8fed149a26a432284c1035e09ca464c36106ce1172453c855259e28dc1698fed139a26a495b822487ff010ca9495670ecd0ed605585230e320ab41b0836706c60d94453854110aa215c413882907fe18743b383b521b6435423a83db09c5229e2458a23189e0b4c4e2487b8f9e230438c887b11e90e5e47a87cf11821c6443d88f506563da43e788c111ea148c38c836106ce0d8c1b288a7072e533486d90d5202612b4082904090f7225c41b448b86c20d9c245854490ef1dac2b547cf918223d43e788c914fe2a0c47a878d0a3214dc2f98a050a4a0b344f690250cbe290c43b887a91b70d2c88248d98cee154a46bc53706a2234e0768148919f194497848cd829623d2464c3b714b5231e29095988f9f23043e7878c91870d44382904691830ab453448bf86c60d94290841c912f0d9c1b2811d0a4a533243dc36306ca1072255d117095644c23e7c5250f9d21de4178548908b170c25784b725211f3e08e836506ce1c5ca66449986c20d9c1b290f921ea53321dbc4990f9e0edc422814b02ae243a422c4990f9e0edc453814b12391f3e1db88e710f6229c46c448f8a22123a3e4c53b00490ede1db88f50a57055c50243978396010c1da83970b5a1d9a24cc499055a14ac491814b11d912663e4852906c21f3c42284991f0121163e487cf0a52113c24482ad108a137424c8f8c908b1f243e7852906c6211424cc54506c20d9c1b1885510ae210441e849902061172422cf8707ae3e3241bc14b121d1f3e294871906ce0d94a6647c98a560ab41b383630f1a23b447e88c70a3e1f3c42a88410932035c207478d829624a2295c36706ca047429580e110ee21143c687c9027e0b9441b42ad855a056c502487b82a2231a419d07b0bf9200613c8fe6855b0ab42158a2e8ffb1b6497747c38002141a156c2ad086629c23afc2a926a215b400783928e270e4c12246c986c20d9caba86c9277913a61c795330b621cd21eac3232ad10ab60ac82ac876f14ac43b87c32bf90ab645f813b07ee15641ea83b711f213a415688fc89d31a3441943b794fe0ab444b84e8855b0edc3af842f06c20ab4b1d927c876f0bdc17783b689d313a438c8a8289d30c34199811d06ce0d94413871309d10f5643d830f06c20d941ea88df188e189440043d587aa189438b830f143e0ccc08e836706c60d9429787fd0ff6202441883570d2210721eac11d06ce0d94ab2852f143e0d841b283d490f70d841b2891710f6231a45fc153125122a607a870529090dfe05a837f21b9229e16988f5189e2762419c53106c60d9447188ef2ae2198441944e9823a0d9c1b284e90f9204fa452ca4d018e2752450c7052821226e30e9312912f14bc2988a48910b1894407487b8c4a0f5243bc36706c6038424c487586364f4a437d47b01a121b6369803a90d321a494083c1252d21a61e683c724ed0b4616881468bb74b4c96785da8f3b09e43ce48638c8e1d74abf485186ca0d9c3fd484b8632125a272c4d12aea22a445684e5105a075a421c2c9059a37a241fc50b0e79205e7108f1f0d923d02388c6ad26110ab62858711055a502c00888170e720ca487693f6902f14d438e95a326310ab628585350e3a4c9439a82e927ee1b54367931922a2175430a82ac8e23142c40693250e6a0ba419285b10e224542406c40b2a651f962918525183d1f6e3378c268d9720d426886ca804b0d1418f8515004907368ce81cd2485024e9be80928f97202441685230a8d1e9e92581c12471024e6b2843b01f900960128092891f009424745f3804a17ca301c0250c05181e01286068ab700942ad4305804a0c12246c02509190d7e012835e876f00941db4017804a005a139c02504e502a601280a88d830094360423b804a08ea112c025044918d601286348c6f0094b43420d804a0832104c025041107be01281ee832700940c94585804a18da08cc025023103ee01280fa81db009407640e7804a039a06ac02501a902fe01280be81470094051409f804a027a01fc025007d00f6012803c8077009401d4029804a00a20c6c219031900962c282d7004a280a0e9c1c703a6460a3d2c3250dc512f625e93708f43189c96c4781811a546a2f1c6650bc5166e17b84fb0eb100de036859b006d0e3696792d30a620e3409f4479864252c21c6d56310bd039623c838d01c91dfe99095ea8ee7145439e41b7a4921cbc925416782ce00a40ff806529ee06da3b8c05300da1e023b7c27f2b191d9e19595da8ec7004c00780fe8ea3155c1f384e08e830cccb1045a18b422682398c5210a3e3232389c7b308af04140974173868e07e412384570e26583c183831d267a05cc31981468e270d1c38f871d267a1c840fc8247009e390c321930288af0d1c175828108ad1c2e194871b068e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x77c0e349dbaaa257da4e7c6630c1925b64e786848bdb00ec48d896c86f317b41bc49d99c5e0eb45af49d789aa36424eac4410a22141a211c5210845274e1a28602939f07f47c449cda73635b2127c68701b6093a4abd3250e6e1444ad6428383f251bc0fc9307034207bc141895693972f7c5f08be50d6b1ad4aaa47338e6618f4a8349c98e0a19d223bc71d08ed11fe220847e938f168c9f349bba87a26ea4e2c537204926fe382876c80e707ec039473da81654a439e49bb92da1a124dbc2fb03fa0b0437f803a936b504c4da476f81de1dba4dad67d12eb07c44ba81e8936339c4b158c1c837714dc0dd9333298526be2688b44839f497c0e7923e935b15b4a604653868607e418e9313134e047c3294127824e4d524d5d4df044126a60bc8f7525d107160e28c26839349948db81c92495071e0e39192934f088c2d7821c8c7f23c431f49a396363a3441a8e9e812b02540eb499d8a6e563a4cdc5370c7a19340ee848d270d2666a0093a0875711043bb87750db24d1428885370c7a193423e8481091a524c25c85690755265688095e092b31b6c4ac4991888212e40319410931f0cd41988da2931b02d476c498b96ae115c5af49878a2a09ca4c1d31b259125fe0f7860692fb1c14161497ba2c206a494245618a6e15824bcc30d15f5253619484ed088e1ce44a6932492eb16a42fe497189aa0eb24b7c30d0f9d25b60fe82228bcf1c740fc85e692d71ac48c849678446088402080649087259c4218e3c92cf210c4b3496981ee03bc014496785a637624b2c2cd1ce1258e1668d6c92bf0d4431c8643091a180c3508d6490170cd440588548c9f09e4163463f8c9e18fc01d495792ae00a2149c7070dfe0a4a4aecfdd097521a6002905889cb0b341698ddc816f02dc272413590d204d24add5bf0cb525661c3963292af0194a1843ab875600ea4a9ce0f08ae38a2362c4470d89253632686e292971344795494785a638ba4a2c4d11ded24f61698bba927322743b386470ee924c670784991ac124be10e82210b46536a496c53f122d24ae4d08e18925305e497482210e5e3dd2493c1930a09034600d800f01a117ae7f188548143048c0fc886f014217aa492c4d11e31248ea708f2e92430294123491f86164e4248ec4f71d05246e326863d0075245ea7084df24c9245610c82a0922319942114131862204c2487c5712935242e30e8fdc92134b4c9cc8e82920f2d2402e8aca920b0ac417d92de92071d94ac748fd8a4a23f23c2c785107524062a3931b109d23fe3df939891fb14845f848fba796104247cc321056123d61668cf091e70b4c70c48918b2e1b34448883891e31c7c9bb48478d6e1dc637b8847107105360a68770801b05340064787829a1e1a3bcc14d0ef120ee0a6883a90cb05344324839829a20e23bdc14d0ef51e160a687848efb05343be48ef859a398a476cc0911cf36c49cc8efe91cb15648db48e38aba156493e45c78cd61d142e3841c81ff3ecc97080fe91c3115c70348df870613823d0c3170f41234e69d81551db90ac66f282b0919b0c4cb2848c99c2e26845a448c1960e26846e948bf81be54ba454c0d70dd216446ac48a7a7de2152452c5912bf619d244bd2cf203121462978665011a4e6445c8422906f0cd412d92cb154915960bc9458814b02942b2482f866a0c2c7f6825325951f2e3e581d08f9f096c19893928acb018407f44ab8baa1c6c06d92df04f215fa24cc66f2111122e18c884b2bbe116e348908888af198484443d780a6020c01ac7b525ae00d21eac33b011a544201ac14d0632206c0988c47012e00d4a8243678f66228c4d2880e86cb1f2c88d436385ea3f8a182c7c1116a217c9a482ad8dd2035c2c8404d868201320a6c363060a28140a684c50f9e0ab4460845b11520b344f643639182122c0a6c305140a0ab43e78351029a230408d836706ca290c29094cd06c6115c38b8a7f0eba29c41ea825b04c2197c4da933d13150d8e0a688c106ce0d9408d94cd0f9e0ab41b185c3093244c488b84ab07ae54da22bc14d061a230408d836706ca53341729390855b0ab44944305855a054449442ef8e0a1642156c2ad05de1c5c53f42ef829a2304292811b10a257ca156c8c10a4a053415688970a8a0b9416f88572a5e1ed422b42ad905e20dc2208511098a0ab43e785371126570417787390d9e0c1421d85530ac90c161af830509710bbe29b82e905de1d64adf8602912714dc22085110e361cd499286d505d20bbc30195bd0eb120de41b82ad8276053409582ad127e28143b087ce906f230429282ad06c620dc44b84992262445c1eb84e290f70ca42af838f2a6616c439b47cf8f9e2a0a41bc45b118120be417848b118120be460889705ca22cc52d47cf9182148c0a6836706ca56e4af9478d832604023a4c3b9081d1b2618f87610e7116161a586fd0eb515a62238a668acb1c743ac859b05d21614283861126490e8633983a08ac31c142a8414d829a2302295c32702710ffe29c88d2835f07f40fd9506829b23d40a6845b035d0ede1ff81ca86c31d2c1af414d835e0edc1b08c4f0a461c642a3836706ca2154413811d0299122e2658a5a86c3144c2658a7f1506296c62785f306c2276222dc4d114a10ede0d783b70f190f56964882f117d0ede38b811d0a4a21443e0852b021a4b120a6c92913b2) (ReplayFast.packedGroup 6 0x36fc16982171421283e65d96231ad525b64318635140a14942a3885525a61f5429b8d6d204a1c141a58329066614942a382d310aa4b4c09f80d712da545c6ae496d9b3e197c19985250a8e0b4c42a92d3027e035c994811d07da10741cc84bf0986131421b882705be4fe41318d5f12da3142431ca050a4a151c42a92d30c6a1f5443087932a360eac29f808d0c22283c3ae8863273a33b2507c635140a14942a388610f26184419982d310aa4b4c3ea813f01ae283c67b870506962846a8b8ce4941f281431a951b011a14942a382d310aa4b4c3ea832912de072c72980651c1928161d58beb07562e9431a83ab140a283c5c584591839283e16b8c1d16e6159c506c7bb0a8d159e187885725ae51e43948567127911661988458940b18d41d58a0506622e2c18582530f764e4a2a9c3a10eba14dc21d85532941281631a8537075614fc194886313e64094382834b05ae24f44b68b7293f3096c60b49f3859a2f3a4b0c5250a8e2154969896110ae4b5c9cd89ef9c7e213c6754961a73638ca31ac0c31afd154e2a982e90c6a0572061c3ab12c10196091834b0e0a14dc812871d04f252c406180bd25be01942ec80f70c9d25864b0854710aa4b4c5ed93991d0d25b60bc9375034e25b2431c86302b92586290852517a5235e5af8d4f02aa3bba41dceed16ba136c6a647f39cfe3a9458f8d0d0a4626e22e3c26125e5159630889d4881b250c4d08cd487570eac4f9840d0aca36542e38ed11d9e0d94291825704a6151c6408d1710ae4b5ca3c902905a6187436385631bed171e29085c70a8e215443092cf0f263fb43088d208b8f14842a3885510ae4b3c7f682d705a63bc46448e05029605e4a2c8b328acb10346ca840d075627cc2b28ecd0a423bb418783312726094c68f4565881a0eac4f9814b0aca148476645658a8e215c96b82d705a61594a3c861d1c024014afc8aae8acb380c5988c87061a05e43e789ef1dd111661298458881b27cc1d5814b0912235c2068565141a14842a3885725ae171c575884f157d171e290854710ae4b5c3da885526524b3c1f68943258e43746688ccf12c202b484491972b72171ca3c86670d761fcc41d456594120cc4569852109324e4c1298d4e881b235c2b28d9f15d214842a3885725ae1ed442a83ed0912046c96390dd134202b46e1871728f240a4413862b081915964fc8565167e2d041b2852304ae151c558885725ae51e481482d30c3a1b1c2b18af48acb0b4c78a8e0d1e260d9429182570a8e324c2b2885693f3148424c854710ae4b5c16b82d313f22d8455e8afd28f2159c81449f9928e0f447a648d791ae28144fc8a0d998636840aa8ae0940b2b4c5028a099a563c4c0aa8b3c940b0cc4290939304a627c688689d5859a33da4c7c2d305ae27524c6c2cd1bad262e1668e6e91af443429f82d313160c8446b877713e1262e1668dd88757052c1d546118662282a1d5c3ab13e618446ca898b131a2b1c594882f166526364c68ed1141a345a4c6c30d066214842a3939310aa094c9678fed1a41262e597833105a62634504898a931b0c3429085470f9e215442b92cf0f6a3fb49638e051dd6573c4c64611875627cc308898f1b3e27e6290854710ae1ed4502498f931e27e45648b41141b0c2c12995de931f0cc429084990a8e21843c9898f15aa282e1299148931f136c6a74611875627cc308898f1b3e262c59e8a098c8e28042918f1494030b4c186939304ae27561108e0d02f2324a4c5cf150a4625ba308c3ab13e614842a388570f6a18444c5864715d20ca438d8539024a437411181fb03fa0fd44ea8da89317191c24c82d7196e40144a346118a42151c42b87b510aa4b3c29f87750c22262c86e89a11b5221346af498b95ce4e5457646118a42151c42b87b50932262c4a3884d13f50eae3088ecd0c22052c4f983ab1b3e2cf44fcc4db1a550eae308814b13e627e45018d9f0a7e0cc459e8f0d061a0b4c12d8e0d06ae16fc40480b5105a3bdc2a484c5075525be59e896f1e191846308852102960d444f98a090eba0e849ce8a0094133654597896f1dcd280e2e186fb0e024e7c1a88125065227e4305891b0e6e093c28886172a2a43147e146118a42151c42b87b50296280c3088a0595d2250c6664611940614842a3910d10ae1ed41a886110eba0e84500c6030c8227d4421461193e6052c50085110c224d1442146118882049423b81170c221a1432b8d652b8212bc2074a03a21a052c4f98a051406210a503c2d315ad280e4fc85210a8e215c3da853f14062ba486e8da8940b27cc0a585210a8e44344fc88570f6a14fc50088431407144430583ab09b210d2500c9fb13ff0b3458549fb861a43743e78f2293f30d443ae83a113de204c2d9860293ef14844808d0a92bf215c3da953a91af0c844af89ef044606140fd88d693e7052c6bf89f31d0e1f6c75149f5864a1b5c39b49f39d0e14842a388570f6a0d4429c840f221a363c58e953b1c7a26846f482cf2ad631b24f6c62913d91f6e19e87da93e3170c9cf8701137527be4af8220907718ac41d45e98bd23fb24f6c2550d3127ae6a586251aa1279e3318e8493cb36046bb8cbd1aea148448049e1844a072a0c8c1910082072a4efc66108c9276e96b89da93bb174425c4293863a09e443a8fc300ca03dc1499516839b0c64b2841c7839a)) (q (ReplayFast.packedGroup 6 0x2154145840189aa2f8a145d2d3067a4d2406b84bf28260e32135c0c302ae09ac2a488570f6a215496780c302a2121c3b280070516114418d84f506361002228c1510eca307c0a8854910aa4b3c7f684508f2b0c644c9445197620eb454a428b84d6152442b8855018605442438765000e11444ec81510a92215442b8451067654449699399259e0d04ac382390fa1025e2a488570f6a215418c881b2c521fdc04b86b705161e523e8c719023a20b442a8fe304e20b9c789831906262bd2228d2d327320d043b2831b08a113d650d8aa113b63082200c7b502a23fb42008bf913b62a52228c2791fc6287442e8f1684d7030c0a884870eca288c0ab84f4813309ac22886b901321fe43f344f59b8a2e94292854910ae1ed442a92cf01860d04003853f067e217c7f1838d0dd209e415c87d115d212fcadb800d09c613d42758a252c52516440d86c726c25152512c3ad1ac1288e0ab8ba50a9221541a0876506b6371419f8fe3071a0bec13c8281034e2ba40068119044500362a488570f6a003207cc06101f1285e50b8a1a8c3318641fa4a2190ae4b5c42a92d314224e645588c95110a32424e4c3451392545c509c5d91f4528465ba8a89110a2dc20c4c6db019206221f2c33b07c926ce18d80f71392069c342861701a652c24c9c313151d263e5de83ad153d23463128629171921ee56c894319751fbe57483ad1ac222146ae44878a7e10d2006c3ad128632e2003ca13001a001c119d5ed13ae0cf4613866f03931354756400d8186055c00680c31366284c003854910ae1ed442a92d30ed60c7c29f81510392138c28887ef0e72121c1198413143508ce2a488570f6a21549678fed046610065c18943152908ce96985db2692035c84c41c98a922154994926523da47348db8233046a00b495692470d461a9c78a92ab254a14841f693cd083900360618157018626cc50980070ed6054450281510a92215c41487b510aa4b3c3b5868d063e0d5424487190a46072422785110f5a1fbc992898f0c3a0fb420095610072171443d811d067e217ca88952f299a1aec036808901b2003243dca8d075a2e422e2c8d1075a264a0e4c54910ae1ed442a92cf0a7e138c8f691cd00da28448db804b24ca0724a0992910836454c4c7887b2c7d072693281c90b8a492a10cc2a10c3a000c10c4a1f961e250c67d42ad8a92215496792d315ce2e8c14c83ad2692217c1568d5c9367001c4d980c2943b2d049cc8aa094372e3c4a18aa094332e941d88c16942f148c2a388570f6a285c1d88b7913722a3250bcb8912862a6a50acba919a22bb429289b88fe30354533400d8fe20032509c007018610c44d94a11a48e561c16c833d151a435c5ce4a0589da2bb42b583ad1ac526ce0a886e2931f2b844a18cc28dc71eec2a3885525a64b3c4b686e3131e2e94ac38dc4931f0ec460f88511e29186630c830692db305c78693991b7d1b8e3718895129b367c7ec8dc4912b2e6c3308ba88dc70ec43328f1489db35c4b158ba885332e8cb158d6a800f030cb0983450be613b429b848f0a7e001c27181bb0ec24e3c29f84e301860d54a93924b086a1a9c3469265254a2f0c8f64007818614dc3b083450eae1bec2f984f3271e1754247831f0e3610c4127943d0ade185cb1686e3060e0a5c14c8006803f041400f473d80861cf2434c441129906362d7818c86df00b41b7429b853621a243ac5212c8d0b461aa82d090c70d0443a484786164b32388c5a30e21062e2ea818a85730ae49a1454b86524cc217bc3470a9504a617b81288e6f1d741d087368f0b0c3c7894737864a18bc06a84ed0e6e1904073848d14cd1bde1668dcc8d430c3c1868b308c6b2f74b158e3e8c5f0c9406a873888274e6478a43e58a4a54bc2a180df10aa0f9472943ab8c4218ac42343758b821c64414811d07da021433387fb0d761bdc1ba88952ac218bc43240c38d42030c31a841307561e141698d951abe14944318dc312023332431c5250a8e215c96b8dc328f2187416b900518a11e165cc8ba9174e148c2a3890110ae2de496b947905a618745c882d7200a2d92209c63501860b4c6af80c31b2a218c62787850c6a25b40618d9f066614942a3885525a604fc06c951b00a6215c41e8829232e42242e08719023a0fb43fd86bb136636a4268841292db030c3508dc490c70eaca5b478581860eac5d24461a92e1adc4a0880f00ee01d4310862b0f09104e042866706ea558430e876703961b1c055846086ef3f646bb40c381860eac1bb85232112151c337885510c21e4c30882d70826218c2ed83651e25218e2918547171630742b3c56716e5104e06183770a46151c430879305a61844844866f0d420eac29f88631c1a104c6954863a11219bc1d88f0c86ef030c35083ab183e546c0468f1486eb0ddc1ba87848827191c0ae89390826072a350c635140a149419986a10a8e2154969813f01ae1f541698d6d11b6357a350c635140a14942a3885525a621843c986112a36023443185370faa25b4508939d204a1a844c78d2a942314942a3885525a61f54a8d808d1ca525b62a388610f2614fc3bb939d1cde0744738486392da218c6ca4a0f859a392a4b6c635140a14942a3885525a61f54431896d0eba4e746b6496d90c62814292854710aa4b4c31a87d5066604fc06b88610f2625b450787050696) (q (ReplayFast.packedGroup 6 0x1ed45908ea513424bfc1908dec865f0cbcb1148bfac1e266ca7a48a197ba56645bf409782ae025a433d3d916cd208e42a885725a61ed49cd89a11286334a39fc9a11286339a336c7b50dc5165642a885725a61ed49cd8a1e890f14942ca854288c30f7424342139342250c6724097812e001c3368213153a11843dd873e88c3208c60e8461183d208e411884b982e2f3c232866117ed208e29187b90e7d1fe64dc8b8c8f731c2c60e4213812e084c3dc87f916ba584c5af47f986d22c2a3dcc2130a4a19b400387a110aa4b4c9cd93ef1cde3f6458142138cda025c00387b90ff2219c42585250426208c29b848f12860f74b158cf690cf149442596131372353a425c525103b26e46a647f9800e1fe440e83691ce611863b0846090471494ad5481d800e20742868e2c903b14943e847f98a1a1c2c2928e2d0fa321f42a347b98a4a0d0c3d0885510ae4b4c96794450f6a4e6c9a4885f03f226844a180d70dd21ee42c88cf51fb233b23dccce31fb2336a3d0c5250a8d19b63368a9d0cda001c04d8b5f0a4a19b404b8547000e14941a1885525a651149cd82ed0f421cb458647a1914e001a336c007013619b460f85230d721cfe2a388570f6a250c5c546e39342250c5bd46b98a46151c42b87b5134214345dd466d800e026c04b85250cda1ae42a3885510ae4b4c3da939b143e250c19b88771aa11ae60038097013619b429283430dc64b4ca2286b927360bb42a388570f6a250c67c872d8ed64ee2371c52526391ae69f780068cdb14941a181f90a8e2154a22859590ae1ed44d085950a1a053a2cac70b0a1a38c219bc9a1128633a2159c0df066e16520a7c85510ae4b4c3da939b1342377204bc0070566025c33686b916ae2a740a78ad08d7305542ed8525171519b638e831d03f21eec2a3885510ae4b4c97f8b57153a1894466939b00062be44318b0a8bb7055418c96511a8d0ace0038097013714dc48140978e46001c1a184890bb6235c5048523012e24043658ad0812f148c38b83ed0a8e240442a885715a22e2c96992cf0f6a4b5cadc811b06320acc19f94452692217c09794970d72026c21f81f5020e025a2edc7bb063a0d0c2a381f910aa215c97f8b5f288a2a722e2c66504aa1e8227ac6292a1913b63188f4a897f14846974487917e33da230c34510cd084e73984611a9d01ee4a1807b0425085618b86310e2e250c03d87b30f721cb43fb87e1042911869d1939a88a3268466c4413a63e2462061ceef26564e747254007800e3654061800708260f54766441382a22faa1fec31b02ae09e442e8a9287f735544d08ade87cb1d949ce43dd89a234d214ccdc3109e3332145cc21109e2e3a119c4d11b5101f6290852317f5001e061815700fa0a2c00380c302a2305c60e8a9d0c4a1eec42541bb910a2a7204cc98f0f2a311c60b407d80fa14942a3885525a60a2c00380c3037608cc26285250a8e215c96b8855053214dc4e287050cbe0264156d32925a604741f6841d073212e425f843701ae209c172813e853304ec37141bb80fa14942a3885725ae2154969828b000e030c0dd8157038b1144292813b27360a644428ad88377030c003828b00fa06ec292854710ae4b5c0e281570e0a271406187ef136627220e2c7050b22055c3f741bb8a7e1db46e281570ad6071204ccd9d1b4222140ab8ae080fb0a2c03e800701860264292854710aa4b4c9cc833b027e035c15683e5098a3c544a28537068a110425d81bb07ba14942a3813b02ae07c48c88a2087cb131478a89450a6e228204cc0c3000e0a2c1f280990a4a151c42a92d3067604fc06b9399138a1c1432f859107f60ff46948cdb119a34b21fec705138a0c7416185d913750fee42d888710ae4b5c42789ed1e1d026604c82ad82761cfc371428b886201f2119c5251399026629280990a8d0716292854710ae4b5c09d82ad038a289457541c5910a233456b407d818601f427a807d13ae0ceca88808d039101f611980c3090e001c03e81c502a2055c5d2828b06360544228846121fa2812145c3fb05161f421fdc15715d221c4006428b82760a2c27641c580fa030c243800707ca19b40e2831b02a243f460f43a98c8636320e2c3e50cda152442b92d7038a055c438815104d7263c4278b8a838b054460f409990aa4b4c209407d8a92215c96b87b50466030c243868d000e0d54244856b02ae01f43e88ae9023a14944a18a25001a203c40d8941292e516438b83fb07fa4d843fd809924ad01f60a8939d0a922154967807d183e3fb45fb407da73a0aac2a4885525a64e6478a833b2a22020c2a4885525a64e64ad08525023a215c96b92cf0e3258440e285db2b0e08e47899413233a4724427925d005a0ea440e88230f46025c03e4233890e030c3b2823304d513d60a8840084d709ac0618487000e171427a87d182a22e9227ac0c302ae030c003848704d61f442e287f902a20c6c2a488570f6a1d9427a47f98eca27623e8c5c50cdb152442a92cf1fda05445fb45c58eca04ec1f284ed07ca11440ab84618a922154969934910b2014c19f92470d06170442b92d70f6a58ac06c899708c22b62145c15705151146b158d6e8517152442a92d326922164029833f248e1a0c2e0885725ae1ed457485c501b21184512426b8186121c3b2815104d613144eb95ed0a460cf433685470dd2) (ReplayFast.packedGroup 6 0x200c16991491c0209744008c8488a3148c2a388a717d50ff604d80971cf9007e29283330dce151400f952e8187025c04d80c3221a060e5078e7c818752dc04dc15102ae060c04b8beb012e026c00385250a8e215442b92d327364b5c3da8ee701860cbc02e850d1a3d060e04d809717d63b9c7ec8ecc81e72a4c4d08bae8137025c003809b03063bbc3ee80f2865f2cbc4d08e0083eb114456340f382a2148c2a3885525a60cbc291854710ae4b5c42a92cf25a60d0c0a883fd0e32122415580f31d9a2fac08e833f288a2164ac3885f03ea19ac33384170ff63bb435d83170e561fdc31681650ee10ff6291834303f2151c42a944517d5060e0a88157012e001c04d8eef0a46151c42a92d303060cbe5f5939b1c95060e291876b0a8e215c3da88550306215c42a93ef07fa2fb20c1cb2f13424fbc5d740f390aa4fbc5c0407b8c52098403d40ed8c523a7a04bc183012e052c88680ed01e627c42e385210a8e215c43087b50f26250c5ab832f1615171e7298f0d0b8e2cf22a5ca090a42240440e8b5c81e7025c2a58007081e03cc0a8910d069a07e43274183812e052c0a88183040a3a1c290895f0a8d184e4428dea8307152c04b800701da060c0a8910d1a1622fc42141838296054474e8ea11d0e2c7431287b081db152c04b80070a72154438086fb0cf60d341258743081e56cc9a3819701da17dc0c181f28bbf05fc0f9454b8a96025c003834d222203cc0a58151221a177c3408007012e0d34886815102964444079854b0bbe07e499e81b90cbe4ba40a5910d21121aaa2efc61303f24cf40dc865f260a177c19481448d570b345878e571bba1a6629087d08bbf07e497485df119a3a2c33cc8572591177e29184650a8e2bfc43e8dc88a97025c003814b221a177c2a586790d0327543408697859a39ca340c5230a8e215c3da894313fd19e600380970bbe152c0a581510c273a8c2e5953a8bbf025c003834d222203cc88686130bbd193e0dc92e91085184e0a5861313aa193c46b8f4c8c9f148c480854710ae54d45ae4613869a07e499e81b90cbe4ba484484e48bbf025c003814b02a2177c1028b1d02aa1fca2efc14b02a24434685834d267a3a1c32f85210a8e38f442b8465119901ee18592ed05c201ea2c9c32b02460d3c38289c5296207fc121864f01ee27822a9c67923f513665c486311831118619a9622888f067c319824b0402522c38386808847067cacb8613057d0dd696792d3269215f406b8fe881bb0d1c9e940a183f2177a04bc09701ba02844f940dd81ba2832139cb6305ee0dd206ec09710c21e4c06e82d710ae4b5c47580a1000e30743858b8b2c460cd449e8c1f16e61c1417b4119868e048c19381f925e2269c478811901f63f3206ec09710ae4b5c0508993000e09cc60b80dd12790dd61698b7a84e709cc5c582ad909e3072139c32725e21874a3c8c1c812f025c0508bda81bb0cac28c8347024609e44d991ef01ba09cc07384470dfe1fc206ec279068e1c1c15f40a18a4a151c06e89930142149442a92d3273639bc4308793012e0ab410b8cf710ae4b5c292885525a64e6c73788eb000e14fc0fc85df1ce2146442188bf217a24e2163c1a1049502a612595b3034202a2156c0970142057e292885525a64e6c71e40a18f42001c4c980a110aa4b4c4e492c501ae0d1c06e8123012e14fc0af871b06560b1c13c91ef060e0ab43ba8705138a090c32742c7800e264c06e80a106662724430879305a63394b118e2682bf21544e4885725ae14fc3bb939d27de2732050c993058e025c06e80a080f3057c03c814c814314940508546855b1464abf81170c5d0286003885710b6221c29f885527de0dd40508e8707da20a4994852509123a8c29b8705138a197c1568423083a138c04483bb1d3a342c31495610d2e1a642c985bd04be0e9c41086aa81430cac38d834702464b8405081ca86eb14fc003885527de4ca419585190e360d1c292812308823a1c1f68ea30a6e1c144e284770cbe19f41fa82ad083a01c426c8399060e184cadb42c781ba025c29f8777273a1e8442a885725ae3a8c0038fc90a4a0b1c7ec8e9f12023422163ce851d12017468040dd9326025c003853f132e118406e867b0aa503762a58525058e151c292885510ae4b4c9cd8843189e39cc96992c501b20374292833302824e6c96784892b0e217c2928374858f14942a3834706561464091885525a64fbc96280d7128e09e48f789b304960b1c33c86ff01ce09ca4d9c71b02460cac1a38279060e07fc8f781ad03560354112956888c3265c2928993000e26cc2b085470cf60ccc292885510ae4b4c96b939b05a655cc6ec8c4f08c2213c73849b38a4a264c00389b313b2151c42a92d3273639ca4ecc0071326265c292854713661494244885510ae4b4c967939b258a2164ac3885f05a6037406c89d91bb2313c1bace531cb627a41ba8cf693b3215496985252736215c96b89490c3a51e473849b38a4a26cc2a3885725ae27244e6cf4d109e353a4e4c34702460c9c0fc894911e2269c28d49b38a4a4fbc98e499d9c5a213c67249978a4a264c04b8007132e14dc4ce85510ac21d7437d87010f42215442b92d325ae4e6c4f781191291265e04b89971d45266e1a3824b2b6606ac05f4997800e149404b87a110aa4b4c9cd93ef1c79264e04b94b6919b)))) (q (q (ReplayFast.packedGroup 6 0x383a316c7ed05a6215c96b88eb1c4d167603c80070756132c3f682d310ae4b5c4ce8079000e0eac16986810b3a052c5dd459d89960b4c19a92470cbe1804379859d1bb60b5c62f944712611676102868d09961fb4169885725ae0cd441686010dde1bac2918719061e008c01887290c4218ac16b82850ef61f9c44582690d9a126404a8af4850b058c0b2828511a916560a58c0a8757148c8cb85472112170442b92d705a6274470d830f059a1cac1d5872888bb3a746f4943b1d410b7e22e82df0b3915062c88675026e01849f4921487f320f43da84cb087202d409695b907f21172248c6d90f390db60d6836c8583088c11082fb03f605ec10482c0829f331c4a18ae280f3053c03c82e382ae3a8a03cc14f000e124403c814b0a4603ec26586810a822f04846885481f72f5c1b48e3680f312440a780fb000e052c291859500f2132c340854110aa215c967932905c62f4a06cc1ab03d101e62918bd713fa0cfc7ec8ed50a8e0ec4a888c270dd2215442b8d7b0cbe4b4c3ef8fc92692341406b80d90c524bd4635825f29f601e46f1459597b21a04749449182ae053a19bc84f1b650a263be87a8829f03ec1448ea3000e2d7c0a88c0d0922132c2a288570f6a0cdc316814f0a1a165450d414f90ae1ed44d0814f177d18b60a8862c866f303424884cb0a8a215c3da89a112864b5c37c82290e5a22143ee831f0e160cdc50d88b305b2435c09787f31a6d1cb6715850d1a951be660684910996151442b87b50df228542e38a168df3303424884cb0a8a215c96b86f9110a1ed44d08943063a1cb45d48d630fba22cc16c90d7025e36ac3f9c0ab0f731b64ab4472d8b8e307a37ccc1b0b8e3702248cc0d169e151c4dc88571a7e1ed44d08e1d0a1a18b2144c0fb000e14fc291849102ba1be4265854510aa215c967932905121cb471d82e31c691cb629184cb0a8a215499492cf10ae1cb458d82e316291cb629184cb0a8a215c96b87b510aa4ca4967894313421cb43d882e3110a34043858ea08f63379c68483210e164bfc74f472d8a46132c2a2885710aa4ca4967872d07620b8c6bb472d8a4635f42f48e848df3148c7498b190a8e0ec44dc88571af6341496b834d110a4cf474b865f0e16119471b449182a21244340884b0d022a7429184cb0a8a215c96b87b510aa4ca496786811286305c17188850df21ee45c146f98d022862248c1510a4612445a48a970a8e0ec442a8ae325a64e6c9f78b068923054429184910f6252ec2a383b1137221549698db118121be49cd8cf08923054429184910a8e26e442b88a7170a1ed4286872c8923148c24885470762215442b8b9f25a61ed476a9349134222a2248cc071b5e52ec29185452b42584442b80d70dd21ed42c888c881ff456407f42e38e320fb433092f72aaa107424882e30ff51f767188dc70a1a35423cac795188d1f361b481cc8f6330242a28855259e58acac38e61160e197c1d889b91ace22dc67841cd9cca39840e68b068f433ccc5a481551a711dc654b872d93422ed2371c289179d1ae60a58bd68c9f3a244278d0081f703ec0a5800701f6055c74a864f1d4519b64d9824a8c9f1a045ed43b5909e34ea145c857104619b207dc3b5000e03ec58e81510515121e59e8ad1118e2d72145cb5f181a0a2c5a584cb0d021514545885725ae213c3968a9e85170d0c0fc828b074b1a0454e428b952e511498e40fb876a001c14583a51d32535c2a288570f6a26841a681252a7607e499e8de9185e0c846f280fa874b0544145c3b50a7e05740038c0d0c9e1e2426586b90e5a215c3da894325ae121c14583371aa20e942ca4487863a4bfc2438c208d731e2442b87b512862154967868105121ae45be86e304f20c6c2b5885d0ed62e32327c0071e72001c327872d863e1cb2327c561181a193c18e8c0d0a8e215442b8fc925fe3072373cb0d12022b0a340c33f11650ed60038681000e0ed437381511d32535c2a28855259e35fc7518fed1d0d1b9e3b88c0d0c5a1b9c29f8e6318123a549cd962b0f82248c3da87ad12551dc631687710f12215442b92d30f6a27044d08bdb10ee2eea3b8ce950dff0d043b587cc8d031a0437bcae91696171c54e43b5800e0ed437b866b0a46151c42a92cf0dfe0a240a88e3c8dff054474a46f7981a1bdc316c62d183d1bde32786e78f12215496992cf051227045e7464f9cc630249cd92d326390ed600383b50d561a0432746ab8ac21e2442b87b51286084ca9d83a51a9915864698f36876b15841da868182a22c721dac3b50cd7054475143b58a46151c335885705b20cf43da92d7025e370c6bf89a1292e02ac1da8d5e8cd7309c0a88d7f0cde3a1a2b0c0070ac2193e3278b4f15da171c550464f953a0cfc4598b4a8ac3001c60685610c9e307a333c9db10ad193e0038c0d0ac218b66e28f390b8f0cec45945618ac2171c3c48c088b8f215c3da89a10b2730741e88bba8ac30cfc459854710ae11463da892b07a23cda1fecba50cde2fda1b3c80306ce4522061c2d30ded026e1768513133604e204bd39d0ac21dda003c0c302960ff404b8a0f07fa030c04b800701361144777859305a63802228c0070136171c38583fd012e347c77388471d99026e2e38097013614fc3bb939d1dde114400345c78186025c00381190ac23bbc68f83fd066a025c0038beb27de) (q (ReplayFast.packedGroup 6 0x151c484885485cf53c40468e8285bf268458d943b163d04b608d843921ae04b405a82de8583054413bcb191bc6535c1d64273953626845dc422d845a09a647e8546845b215c3da813992562d2a063c513027101e6185830919d10086063802100f2001c79c851f0996151442a92d32bfa052c60f422b84f205e414f9141133d06560bc92e902e207ec11281a52ad5031e01080c716bd053e2a99405002a0822063c02100f2001c0638f390a3e132c2a288570f6a00844a18d4e80bf147c265854510ae4b5c814871710c21e4c416885506624dc4087810500bd031e34b89471e72147c26582d716be151442b87b504f20c8496380ab053e05e465b405f8d9a222c3bd82770ef20b9c1cf81950456017a010c079018e132c30086f30d020084160814f045a052c5e7422d858201e401080c7029e132c3f688610f26215c96b86010dd21a0419a822d0c224524427825d04d209cc1a389b326e909ce0a58ba484d31df417b814b16e908b616080790042031c0a7868102962e2a0a7c4cb0fda215c3da86010de6053c4ea89431615053e26587ed10c21e4c42b87b50c021ba419a814f045a1844b11914912862b9c12e82f7156d08b611682730a462b4c13484572ca234b2139c4cb0fda215496783d91a8d053e26587ed10c21e4c42b87b5066a1804374814f0c2245244a1825d15720bdc574414f8d1a053c116826984f2132c3f688610f260cd4923865f10ae18043748681050e2b4c1ab82d704d21fa4446833705ee09cc5518c3b0e860bb442e433795a6132c3f6885725ae18043758ccf157e40a439583f90c561b320a7c14f045b0c9426587ed10ae1ed456883f9258e1fcc69a414f866a132c92386690fda21843c9849910ae4b5c3da88550c021bcc37786eb050e1c645698357045a2b4c6968ac912ee1cac08d92c70c561fdc05681198f0620e2063c02100f2001c47782c100f2001c08c83230a7e053c402880925ae20b43f68d3b109e3cdc49180c70f71053e08c8279066a14fc0a783371b6234ec8a4825d021a167437495e127fa22d496b884f0b2a45144914337866a491c32f83370cda36c219bc7ed10ae4b5c30086e9066a0cdc17b862d2292213c12e8ca4866f0cdc663414f8c2234ea08cc1190e5a200c40292cf0f6a57840a786e905ae1672396c72d1b622d2c16b81130b3a4b1c37489948e5b0cd430087ed0dd2215c3da814f05ee1cb4565893b15651cb64a1862d85ae30ca08cc4990232202441687ed1696136c8f5459d85ee328a113ccc71b66055457141cd959611645a641198c223492010c2c100f20cd40038021023223bc26586810c021fb492386f310aa4b3c0e682271cde0b5c1ec832102962e4c5b3817926cd089e3238949044d073647784cb0c021bcc19a92470cbe1a040e682d71ada07e43a192e916cd073626586010de61fb442b81cd10aa4b3c1aa83d90b390736ae78b0b07f2396a08cc0210e360b0403c80070232132c34087ed10aa4b3c0e6862d02464b840a58c1707b22e92316c11909961fb442b8855259e0d5431683d909961c6c29f8775109a137c89792e115d20fe46d4462d89961fb442b83550b3b14fc3ba8b57109a0fe479141cd89960cd492386810e36073409192e1044f052c1fe41cd8c8e573c26587ed10ae401416b8ab907f2326a08cc1190e36073416b8227289236c20e6c5232a4a0732113c227189507361ec8f308233191c80282d71945027638d822680430b0403c80070232008419a8523013a132c3408601248e1bcc32f8e6f039a0ec45e880271add027604e8c4f066a148c0e68e651e663c74b1583b1248e302c6d9865f004d073618796511315027629182cd0399008616080790232001c2ce84cb0d020274010872c813b18b426587ed10ae4b5c3da8335248e197c340827906421e7416b87dd02f2511c14f809d15d51f76508802718a51e7626587ed10aa4b3c1ec8f468c5b132c3f6885725ae148c1879651006240a416b861d0d8e57e42b18ab68b3b148c2ce8c4f0c5a0c3cb288925004118b679984571e0100863f6885725ae180437480208b3b148c16b859c82330b0403c8007023218b426586010de61a043ce87ed10ae4b5c16b8e7120521b1c4d4814b16cd1e7616b84cb0fda215c30086f31ce24b5c18790290e561b1c30e85632bf22aa2316c11909961fb442b92d70c021bbc37586e90d0218b4010872c8efb052c5d3472d82963072010c321061e40a439586c70c3a55a4010822312ce0bd4a4580612a2d18b613c87ed10c21e4c42b87b50d1a18b416b872d25ae0c84102830f223640a439589db04d21b1c310862b0fd2267c46588648c5b09e43f688570f6a0c8424c82d70c5a32540bc829f01564b1c59f472d86422d7465a92c702f202ac83b462d84f21fb442b92d7061e40a439586c70c3a267cafc8ab0823323bc316852305ae04642cec59d2be5046608c8db08c5b126477f459da5ae1ed413c83210b3a05e4150829f0d8e02ac81492c7169916761908ca513b62aca1d5c45719b50b0603c800707560b4c47982c109960cd430086f3248e197c3f688610f260cd47138dd90762588c16b8d5f19ca511c62e42c18996180437986810fda215c3da8dd917760b04109814b15f10b065dd83490c021ba4194864705820b421d5c079000e0eac26582d30b3a18b44a946f988ae) (ReplayFast.packedGroup 6 0x57e41f680b1015a01d414294cd00bf10f402f42df86aa52da16ec51f0996151442a92d32bfa0b5c2b3428d861a0a2e29087ce84e719ec0134139827209ae2908efe8273151c42b87b525ae3cdca3c861d169657e409c4205893251620a3cb9f003e2b8a063cd89081d026606d86850bb219d2006c099000e051c00680c70296147c265895f0a89031e682814b16320cdc4a1400d828e09ac0068bdb000e535c28f854510aa4b4c0748e3c801b001c0068147018e081413594d717b609cc08e88b305ca147c74383ed299a10e4747427384f24512135c007028e3a52102c147296d031e0a3800d013252dc0038021040a132c28f854510ae4b5c13980c70cb20a2c5bf826b05b222ca145c53f0eee132c4278e9f0c524aac62784de84d73434b288d08818f147c265854510ae4b5c19181232962193c1f688a1023a22cc2e382e513ca533433d81ff0872092c0d58225018e213c6278e90818f031c681420597ae341474b85251201051e0a88021001a02640a3820504d509de18d94cf01f909ae0ab826b0996147c2a2885725ae09dc14685db0ff109de2a588b305b2147c6a396511a9909ae22f8020828f003404c8021028e08163b08954828f001c0ab88fd0a8e215c3da92d71a76026e4a1884f16990036006814b004200340ab820501360e7c4218de9069e146419582d5028e067c12583610845026e04d8205001a055c13542738c6a27bc427962b16fd09ae28f84cb0a8a215c96b845c8137081400681570042026c3ae832b0a324c9432083a1073e249c421409b840a026400681570a3e132c2a2885725ae008432788a112c20fb4265851f1142047445982e5299a10e44fb839f1d2219ec04d87ea840b00340ab80071d2906ee6998f24801b0264003800d02a209dc28f84cb0a8a215c3da840d15e2147c265854510ae057e3da83ac801b14fc0ae8099004221e40038021001a057c13988b305b2132c28f826b0d562d5cb288b5c82bf057c3b0815f063e23f4a6782dc82bf08143d085250a8e215c3da92d702be2214483400d837621e428f84cb0a8a215c96b800d05161b9cb15828d9516213c54f426b8a8a0a2c42b92d704d658ac373400d8eca147c265854510ae4b5c42a884125a6003433d85050dd2282413580e1027a127420d824b05764892006c51f0996151442b92d704d6171c0068ae8845b34947808155166d06ee43c88fd0a8e215c3da92d7076a057e39f8b4c81f712641464099813208b40dd82df0296001c62794ed01f6147c2a2815f17b50b7e04c822d03760084a5b8351024a1c7400382df01ff07e407f840e85bf0084a5b8f7d2ad638f41678c6c841b15fc06d41c58eba204c1d085c3273e175406a41bb82ae0544286802110f20834265851f0a8a215c96b82df038a215496989b1037625b216fc2df004108360a88021000e0b7c43c820d18110b7e19090fc845b0264116884285bb151c42a885725a61ed4460939b0ee10a4671489a116b109ce265851f0a8a215c96b87b504e61e544c741c58996147c2a2885725ae215496985c7038908166038a97176a4eb4102420d8a4a1f32102c79518150266010871d0a7e026413c82050a1a4b84344812302b9081604c8007040a0834173851f0996151442b883d024609e419080210696052c62785530522072c055959f0d8e24543b342918296313c2a984cb05be0a4421c851f000e14fc26f8777225a13e41f68e868523052c16f8c4f0aa610e496b851f00420a44110861d0e560b6416e88b309f20fb45e9429186960c8413c81231f860ea40c98c4f032a1c7418381fb030a545c9ba8fa3036215e436e829085cf35ec0a58c4f17ae53b4173420d840a02640038e950996147c2a28857107a1ed442a832100421c74289820d197e12640fd83f91d1e04b458e426984f20d2c13443f984f21b6422882a6841b008428984cb0a3e151442b883d0f6a2154190834b000e0fe409685530db24d14326863d041a531c01d956926ea545c0d893e88aa72f542e38d788a27144c265851f0a8a215c96b87b510aa09e4190871d0aa632fc24c81fb0b2a268c2c98b1f0c4a42843934593907a1ed409685931d21165613c8451053d164e96b87b51ec9154e16f83f9110a35f42e38bd88a27144c1d0875d21621e3440845138996147c2a28857107a215413c8321296e1264150829f051a1b1c05585132b3e2c5a289c83d0f6a04b4a2c8e90851b1c741908cbf03f60d2c13c81251f86114415386d30db60a340c986771ac91146064845089331c741908cbf03f60614228c209081d0fe656d85c715210b7e6c085c717b909a64cf80d50e06069c9ba420582ae02641028021000e21e422f815104d21bdc265851f0a8a215c143859284d3132c28f854510ae22cc2e382d904d22bacb288ae684d30c844ed8dc2840b0084003815710f20544134800710ae11445a540998132272404c8021000e08b413b84cb0a3e151442b92d70f6a07e4102870b0fd60b7c57886130f610cde3da86791d0508b604c802110f20c7487e86528133001c04c8157045a052c1cf42c18b8e2f6a116c157066d0266116809905810eb64d08b1c8583147c265854510ae1ed458e89a11bd102660a8851f0996151442b92d7004221e418e84cb21fa1fbc2e38098845b001c160822c873f2f6c2e38d7e866f35ec35c83098a4a))) (q (ReplayFast.packedGroup 6 0x39f2107c007001a3b743c488570f6a0cba0fac19b296d07366ef95fd01e5066e0a88007001a031c76e878910ae4b5c0cd8279039a07d45988a9300ba171c563850d15bd07d613c831b0f12215c006885d1dd9073618d878910ae073442e8b2d15261d949dc85c715bd07367748bed0eca4ee42e38d968337001c00680c71dba1e2442b92d70f6a03cc45985c705b20fec447819b039a2684701805d0e56226c0fa41cd801a2cba0cdcb2f134237fa0a3c4cb06721bcc34140fb8a221b649b440c7800e00340638edf01f61e2442a92d3028e3a04afe814b17dd051e0ab80fa818f03ec00680c70d02052c5f5412d85a637ea07dc00d165e001c00680fb025a3b743c488570f6a4b1c05582cd21ba0cbc725813989223b5a096cb2f1dba3bbc3508789059a215c3da89a121ba4b5c26583350c02491c16b86eb0dde04e47768e4b190a04b439482791f76347a09cc9c31c0600c43948609112104b619a852327221fb401888570f6a269207dc00d01f6054473e40fb818e0034777868117d5031e003800d1db9022e18e94ce80bf4e7c3398fd10b860d44092871d0d7a1b0c4098307018e080a010c31f120613ac09c400d80be052c02f808b001a008400380fb0a3e132c2a2885510c24b4c3c995fd025a0cac28c81230e3a2e2c30882cd174a2f3c09c8c170c52098449e885301ba197c0e581ff249a0892096c0070042003402f808b01f6147c265854510aa4b4cafe82d716e624f40ca89f281f703ec096413987421d744938641264904b669d8c0906160b34b248e6304a6098412e8db11e62227c65140fb91fa151c42a92d318121f54473870b1cc5022e02f800d000e022c0a580fb0a3e132c2a2885510ae4b4c96b95fd055903ee47e89011e6d022e045805f001a001c8f5814b1a76147c2a2885525a657f45c5408b80be052c045800d0996147c2a2885525a657f416e8c1c8117017c006800705ae0b4c4778ca3032a386202fc0fb00be022c0068021000e2d2c16682df1616147c265854510ae21843c98ad10c222ba442d88870fbe04b4314962304c20b5c34e82e1041e2ae42f0816f24c104b628f84cb0a8a21843c98ad10c222d5c9d28ae881f70034045805f000e008407d878910ae1ed44308793025a4b1c05582cd21ba26844a1813905ae43744a182131a6a275461c8453109904e643d8cb909223312096d2c7015643744a185650426124469a40fb9a76250c3da885725923bfa04dd13d032501d612d8ace80bf022c0068021000e09cc04d84cb090e00340458007004209cc04d805f0996147c2a288570f6a250c07d807480ef14ec03b40fb8a7627546a685db00ef19ec2a8812d081d01d6265851f0a8a215c96b829880bf2b4c265851f0a8a21843c982cd10ae4b5c3da861105a620ec4c48d2b15a21c5ca3c8941012a0fb408d92c70ff618ac310807700ea017a04dc53b045a14842a388570f6a4b5c07d8227081e026c5698d3d11ea59443d0867b0aa204b612595a5268d03ee2b081cc8117001c010800d01f6051c1aa813901160b5c139819b025a03fc57441c586520a12096c4cb0a3e151442b883d0f6a215409680ff0a8a215c3da92c701560b346b68351024a0ca413c84991f860a9c13486d91891066e1398125000e008400680fb06aa04e40a3808b0652071450381f90bce066c148c3511242103a0e2c02104e614ec0928007001a03ec0a384cb0a3e15141aa81390116215c41e87b510aa0ca438e812d13420b3417385e70336374428894030c164bc42078d890e65066e0fc8351024a0ca447892f11fee246a045c4cb0a3e151442a885b110e4ca43f1833105ae25bc1f681c504b61f3c33289112586214c16682db083a022c2c7823f0736066a0e2c2d31c4e2d5c265851f0a8a215c3da92c7059a02ac4fd84911cdd051e1aa813911e607140a38db101ff0d44092871d01fd0a1613c8fc304d1051e47e81470a8e215496982d7050a2a5c55987d528922c1a142c2d7003e0b345b69449179107167988eff051a2d2a09cc53f0eba204c32383a1065205740e285c312ae1af401d85b30441017e056805e81f703ec0038021001a04e428f84cb0a8a0d5429f8777050a0b7c0928351273e170c2ea829103f223e419b817385ae05ca148c0fb001a0d5429f87770042001c09c84cb0a3e151442b92d7050a0b7c2e1939f0baa04943da827501b61c3c0fe84790fde0a443e782d312f10a161aa853f0eee04e428f84cb0a8a215c96b871d061e0b34b2882df024a0d449cf85c30baa0a141cf81f911f2147c265854510ae0c3cb2887b516ae2684713439f81b61fbc6b581fd064232fa19bc33705a62bea19bc8570f6a26841668dda84e70b7c00640fb800e0084006813901f60cdc139851f0996151442a92d32bfa307219bc0fb0042001c006813904e6147c265854510aa4b4cafe8a9d0a3e132c2a2885710aa4b4cafe87b525fe26841908bba81f7001c010800d02720b7c19b8b5d0a3e132c2a282d310ae20f43da8855025a3ca471680fb12c90cde003800d02720a14574851f0996151442b83d10996147c173c54510ae1ed44d08d5e850b147c265854510ae4b5ca3c861d20521b1c16b82d3050a2be42b18ab8850b147c2658545061e0cc4169885725ae51e4310861d2052165c1668717107a1ed44168855023604b450092c724f2) (q (ReplayFast.packedGroup 6 0x53e9718485090e005c0a5812504fe0c9438d8279069232fc1708db923de07fc0a7902085c30cd412982e11dc1121e00b875d1e85121674d848525c505a60b48b52890b09fc24283f9204230444008db8890b0fe400b827f01ce534c5058803259e3fb47834479864a3fe21fcc01704fe039c7a1432f85d615ca13fc47904fe0fe4670416982d210f213fc32f002e09fcb0e84791c9205445e5831f0ed6121458489430f664ee49698d692732393a242c15704ff11e46ea847905a609fa23cc0170dfe509200bc0171e75117613c87f50bfe42b42e7867488470e24104440d888211da1d6c42320ba36f2128d3471eea09420cdc325229a1b649a2867103360ce68b295dd03dd066e1b1840f064a35941258881067105969a286710c76048401d8d650bb24dd200bc16502a2005a0b2cd411822066c0b29471075a39a437887c711765554783432f859238820b2c017065e09e40b28157075a50249f780fb0f662d4c48c8f1e875b066c7a143058ad64d148b2824a82cb005c197840d02ae0d0413c83050f6a1f7c0b282551b710bce4e092d10759059618f871b05e60c5448c81650db24d1430e8003226910f648c89431da510360cd840c865f066c1978e211e86502416a8ca88847198ca14440d9b7a13dc785419b90f2066c97143fb8a2a0bdc09083372bc50fe61648cf287df388416fc2c91cd1066e0cd8017802e3a6a13fc2c91c71005e79d80171a8103463ba884c80f71b648b040179f2e0fbc03d80d11dc209fc80a801705bd0dd60cf863327f6092c100930c85bf3d0c9668f06802f0d2409283550a765204192827923de005c09082f72041005e28a95e3130e1b5c33f8016857f133475e427f87de01ec0688ee10a2a0afc1a4812504c240541aa871b04fe0cc4b1188050f6a1f7c886837505be43741928279076a18741fc86d922690fe679092cd1de50b7e16f82bf87de14ec03d8ee10a2a0d24092871b29020c9413c94b11ebe141c1cf840f01ea03ac22693450ce218ec090803b1aca176415f43ef81a224fa197c32f18210ed61928580866f0c941a786d7066d0eb67a190511b710dd65aa83750a522d1a1d0c53b0c76192c09080170b8607bc39794c6873f09d42c2437596aa20dc572436386c618ec325897f091a1b442b443638a2a578c66589870dae19fc303436181564cba19bc6d1066e07bc9ba84c1035a035219cc671069e145438d84c1049a092c17d83010346075411d803f08864f7c3b984850e9a101a19bc51506c213040c942f395ca13dc59c42d99cd203a479741659b4e13dc77941218c76192c0c940d19a8203440b2814b0242052ca69962310064b4c18582d90af64e6c73692cd1c9d0b660a594d32c46200c969857b027e035c16c827f256e0bca16fc2d305bd0bce16982df04f255ec4f042df861638949668e0885b315ec18584f7106e3c2a13fc30b1b7a4b346cd416581a201ec16c8ee481a33e5c0b2832b05e63da438d82df042e200c969832f04fe09e4068427f938a4e741a5812322dd034638289c50a6e0ccc140827f05a607bc704864b0ce214bc0689373027e3f7406b84292922130a197cdb909ee3c1a179c07b1dc10b9e325898685c34bb45a9412197e6211c60a407b9e763504090807b16a605960a58c1082433e5c79d8d4106aa0fdc17081650eea01ec173812116a90b9e1a3957f113a16ac08f865685c33cec19982e11a82271432f862904c2588c97c880685c3350416fc3332c46200c969879b1e5d0b761b0875683230cac28c958103210b6e179810185f609f428d40f38eba236439b40e787421d7407981010e06039a16cc8471d910ade3979128855b225c1ba412182422b3459c826111610a9e6078db7010e3c1214cc2fb06c50a1619492f084e70234488426986964dd4a8b8a130eb5059678388511b71058e0b181650fed08b633183ed011a4382113c31907dd06a60bc92e9135206a40b84213825a0aa2107c5d3049507d6264894283bb07f406a41cd86a24e7c2e181252162077450184aa8307064c3ad4139abd21154280412d8bae504c12540c3834e55aa02fc5c300be1c3a010c021001a060c0a88007001a008476e84cb1c9658ac5f540778042003400380770296054409681390186377a09cc5a105a62c4a03bc021000e003476e84cb17d601dc1648e4a80ef58ac6e6402180ee052c01040f38eba0e84317856d01e501de0068beb001a001c03b8edd11660ccc73e412d825a39ea03bc1570043031c006800700ee00841078b2f1dba1e2442b87b5039a4b1c86e80ab027107360e68e7c81cf1bf40c980e713e9073638e8325197e1d8415b85c30c2e1c0c0c980d513ea16bc7ba402180ee14fc010815d018e1d842b5402180ee031c006802115e60b4c589819b863e1d84a6740f38cee156a010c00d000e0084079878910aa215c96987b513420732079ce7b003e2f9a010c077018e0d2c38e800d000e1d8418f80211dba1e2442b87b501e6268445985c705b20fec86b8df9091e144427d86c92afa1b3c36a870b0dca045c0ea402180ee031c006800700422fac76e87890b8e215c3da83fa80ef00345978007001a031c76e878903ea083c03b8eed10ae081442b92d71a3e21247734077801a3bb410780c703ea001c006819b1dba1e24430879310ae08141098d1f0c2201dc6ca4213801a) (ReplayFast.packedGroup 6 0x103a07ac53b073e0544461827902960d4438e8125057e0c9428a82d901ea103a068c02102a214fc0ee828b041a1ddc9a280d10c3a3a1ca6b8e9d1a16093e332825510a5083629d83510e3a04949cf85c3049e0832145c15129fe052c0a88b1d0516342c290854510ae1ed448c8e8e857f0c34aeb82bf1d1223a474842bf9d0e0afc29085c5012a340a186c30d163d0afe74282bf1d190c3658d8b150b8a2b12179c1812ad90bc6485880e85c314fc271952724c90b7e04c861710c50ac61a88125273e170c06d85d503fa0ac2162c41505890b7633789e6854f0f645ab428d851a015415342d98a06448a165d2d70f6a0c6440d872b015618741b542a78fb619aa146c0550517054474340779a5a134426a80771a4509fe787897b1d5501de4bd8d1080ab01546af805500ee0154216814b15f238341468e2684af1a142eb84b884330b345774205864a08620f5c499044103d6075906081a31c7429c8125268a10148ab40758f6a4b5c10240558042052c02a8ae900aa01d4068842d1b6236fc3c488570f6a4b1c86e82cd015636a46b68d9f01ea12446e140f590ea07ac66640d1885a03d203ac05500ea034407acdc51b7e115c6cf407580aa01d4068c8c312c501d602a807501ea371406886010dd230fa068c42713ad01d602a896280bf0c842e1939f0baa26ea02ac0d10042015403a805f02960cc497786510db2401413594e1047e095c37a82d71571095e12d8257195d09ae32890050d160d44328900b030a17bc0fd83fe80eb008402a814b2b8e017c03a833104d6096c1ab8809105a4b243c48efe84d70d54b3194bb29b23cc203ac0550296571c02f853b0e3a0cc409288c304d601d459e8521272509ae1358515066209fc12d85bf06ae02ac404882d25923bdc36c93450882101c997427f8a2a0d5479196630db24d1422085bf080e0d8202ac02100aa0c840ee83510e3a0d54092853f0eee4e7c2e185d5120a4e7c0a5853b06a21c7409288c3049e27fc198898b04b616fc05a82cd1cb5015601081dd06aa14fc3bb939f0cbe0cc409d814b00aa09fc568962116ad09fe0ee83550a7e1ddc09d939f0cbe052c02a833104fe2b4c14587cf2cc64e4a13fd39f0a760d4438e8331024a230c127826b1a6a5884791424fa2ae0fc4127405595a60cc413f8d4d16ba07dc2df8357016202b4401880510121f8c3da882d27e249e4964806d00a901d612980748517147c2908d252c423bf213fc25304b63522135c331016a16fc166825304b633d2120c3d110ad08fe28f826a81a309fc0ee80d106aa14fc3ba855f00410776216802081a308fc120802101a20d5429f851502960ed456a8b5b0c3a094c3088b41100e199497c40d1861a0cc41aa853f03ba094c06882a684830b2c01083310c8a353c9a28253054d08fe120823f0296148cae3883716ad08fe1208523061a0a2c417823e8517148c1868837066234a412985bf02261bd2120c24102962b444178b3c8483148c19880210c8a4d1412083311a56251412986f484ff09fc14582cb82962d7a145c02104fe10b41868f1505163d2215fc52101290a9e18683570b7e202405a882d05334b2477d427f84fe052c0108b5d0f9610b45ab427f804210b4291830d106e0cc478682418cde05820eec1dd0f9e352a11fc33102c220dc3378d2882c3491c17881132c11015611f824102c2015210cc6d9109a3e9c3ba4205934a51e20f5d2d720521b1ca3c861d0f6a08149638d6d01560b2c6d28c5083bb148c25f41cd9f6e3f8a0a1c33b028507160cb8248818750f42b6930e8123010c1c940178186054400b809101860ca432892f1111236e46088f07010e3d0a061c01701221944a1290052041027615f8f2e812302740a89021002e024413f80910186005c04e81cd25c605e409283290e3609e41a48cbf1f86267c06a81a70b32522ca2d81ea8187005c04e809125c604941a481c504fe1dd204ec0170122030c0ee8219013a4afa10cc32906ba0bd497441dd802e02740488929257d039e17a81fd0c05030e971809d81ce21e46088091002e0ca404e81570ad6030c13c83410432077436b872f0ed61c6c5a98299030a04cc1538ca91b72096479d42a786823cec7a18f1f05e602d479790110ede0a4a14cc221002d086619486d904324d120eec2790f3e4d349d080cd0dda164400d94c8818709e4061954f03ba267a13fc6472009039e073815c845b13cc27d82dd0b35039e0488017032a4082048ce2105be005c38583ef002e5094194834101221dac1ae4091a84a054413f80911ab6387c7128bb721e2039a048d42502ae09fc04889a10f664b3c1168c0f17423054878901c845b50940ab827f01220a6413f822c853326843d992cf2b0e0eb41534289801e032a13fc879284902465958b5115ca2a644288b3880ab01541448090845b36f479f8f0b10a23b92073cdfd045a382200bc017085a039a0b4c299071a06940a7d4310051039e0738d4081e715ec9cd40e784fe005c07387ad02a21dac2b5815701e630440b48e6881e709fc00b814f01e63d0a0a7c27f01ce005c3b581570ad605443d68c1116a610f4a1c82d881cf053c74d405f8eba039c02f414fa5c60b840a7848502963b845a98943221a1ef413f884d1e3e046c38c8f2f0a5210e42cf8f0685c30fe4971405f864a4e7c079867700bd))))) (q (q (q (ReplayFast.packedGroup 6 0xa4e3e388bb0f821ed426883512b123bd2041c33b0a4a4aec2a2808d10aa215c1ab807b86360d0413c8fe310ba2d0202fc00702ae017c041807b11761f1c9cc8f1304ff1ff412b407b800e01ec26884d505623d341539589010e09fa041c15700be53c40468083000e583c19d85250e36157c97786510bde24a434586d7219a361417a85452a5e215406b92cf2b1a0a4cb158e572b12394202fc349011a017c18484c5000e01ec12b8b3d116a110436c87b528d202ac09783151a55017e1a4808d00be020e78789cf1e2d017e041884d268a58ac292854510ae1f7c42a833b023a017c59d8f111a52394438c81f7062a07361a081cc80bf273c5a08d2f1cae07dc18a825500bd020e292854510aa215c96787b506a20a9cac48d2b1232020a1a8cefb168224646974349867614940a087c7117653c403d83098692353203dc00704ae01ecaf69589010e3c3212bc945010e252a03bc00702ae14dc03b960f06120d440468361098a095c4a24361867654bc06b82ef06af58ac72889e3006a2c0a1a8c537000e0cec95d84c506a2095e220850f12b6095a1a8c33b25760f544a24309800e14dc012833b06a21104287895b04ae131495d808d0611095e220853712b2123412b821086a3001c29b8025067654440468945061354bcb1580d706a101de0038537004a0cec18484410a1e0d5c1b0836b011a2b24694897700ee00d21b5c52502824aec3e084c5044e2b421b0c357000e14dc01283090a1e110419d8361011a0dac061c4d501860dde4bd8eac86d71494a97854501ae215c17792d700ba58ac7284361867614940a092bb0f82131496b822700ba2d5a1abc0070a6e00941ab83d51a590d5e0038537004a0d221a8c2ef1ca90d267a384f71e250c2619d852506120d241ee92bb0a8a023442b8ac92c06348a1a4c525069202344a2854510ae4b5c02e8f0c86930c5c0fb87170676149408e831b02824aec3e089450f5e13dc138885d135d0c2619d85252a2202344a28ef9167e151443087bd123234b2162c2c50cde199460d42c5858a2fea029c053153501f6032814f00aa001c03e961d02ae117c60f8c1d153a148c04a8bff12f610041fe860c80fb01f4184830d000e0c6c1a48c1d12f610042a4885713b62e2a1a4c07d061a30745ff87bb01290c360ab8a9c861301f460b8bf710ea3072172cbf710ea4b242098c0080fb305c03e80070a2a17cc17287fd07622e3a172d52305b3273c60f407d800e14542f98157182e001c03e82d900f64d14200861d049e30ac5fd42d980fa548c16c8315139e151445e8c0285b301f454a85e915410b163318bf4857f01745ba406580ca0082158cef9010e3cb2146c0871ce90a2e74380871d450196216806481073bd40438f2680a72a2c02e8a9e806b0cec292952f25761514029808310ae4b5c424803484d756a49cc406580aa053ca5b826b051a0194162830880cb313c19180071ed20a2c15882bf0a4a0c8c786808727324b4c42a8545129601944c542bf867614943c0825b128a1e149c8428b8646001c1458f68851b09ac14682bf058b1e0477f42bf9a0a247474942b18676313ca7f92bb011a3a1a146cc4f051a0ac4129825b1a520f7404694ea8563313c19d85250f0225141588809105a1512158d1491a550a3662794ff1d3a0a3442a8548851b0cec29292d3259e4e6409f83d91d16035c06f88db1c6909ae604826b051a27e45ed428d989e548c5ed828d26e23072146c715101109ae19180071ed209ac145c651200a1a2a135c26b04ef09dc12d8253171109de5ec825516fd09ae62795230a9221843c98bdb066245245c54233899e07ae3c5805c839f199c2a2413d887203842688525023a150ca97885510ae0b9496988410ff60b1409e414f829e357a0b4c33f02d1053e0ee8055029e2e946df894d0042055c57481eb13ae08cc0e7850f0be625ec6e141eb8042055c5748ba50a4a0c6c29f962b0a8a07ac6b688570746370a12cc7792a0507ae18d85150ec217cc426873b04ee137c91080e101be359c0908590829f0154010842d029e35fc5d2825905ae258c0ca8c50829f053c0f58c4f04d507ae29f8777046635fc5d281eb1b7e37146668dc304c2008a0f5c3330a4a1514b1588b310c21e4c0f5939d1b61053e010814f041a09ae6bf8ba504b3007c574420d8ca2401436f414f8a7e057429f8515041a0ed431d83250eea1ce406a82051ed209640a78ba4836309849fc414f8a4a02f47d7814f03ae36a20a7c85510c24b4c9678793258a57f42c380d703d6053c374870710be36d20a7d51705860bd40d8814e84b32e546be83771b0508361068c4f296d0836119854910aa218496987931afe2e9419992c501ae1e6c2c381eb11b636bc10b8cc683d735ac10b8cba839f132c6d8405f84f211e202ac15100be01546bf405f82a2017c02a8de882cb043c08491f481eb4604082917c81b71d24a558d6481872d5c59e8ad10b8a2d7202fc28d00aa00840a8853f01860c840ee805f05621ddc97786d90186077429f81510642008402f82b10eee194480281eb0a7e137ca7f83510a760c84158877700424bbc36b907f1efa3a746368259039d017e135877700bd03462f2869a8187008429d83510a7e03440ee839f01ea030c19281648187143c0a88777273e170c06180db0c2e1854a1884110846) (q (ReplayFast.packedGroup 6 0x14fc0a887770eea02941fd834d01fe1d8c0a5832527423fd40e8411f8a2a09e419b9368814b0a1c01a8151000e122429f8775081e1ddc28a8325069a047c36c93450ce21ff49b483a1014a080a08fc53f0eea103c3bb8325069a052c01781d1023e09e415b417f82fe07a2101c2fb04fa07bc12441458e3a1c6c3b64135a7c257d40f7412195762adc55888751545047e3b1936301ff0bec490400782a2001a03ecc9d193221d4618405d852e578a025c31b277100ae055804103b62ae409783151871001e010842d0042052c02e807d000e0a1c01a802f0056012a047c34d00b34cd41258247260a4c0c2eb8196809714fc3bb8047869a04ec11484290426552c948820323da473493291b70ade15dc08f85fd25563474952402f869a04940fc8321004e37940a2402b8296017403e80070a7e24d2003c53f0eee0a1c01a834d000e444495b83ff0056011c017805907ee0d3409d82290852549c17091ed239a46dc036804b011e02043d4811f0f460e14955402f895a00ba023c1f906424322017c4c5000e14fc3bb842909c6143c0648389265e011c363817f0c0a04d4017407d8042017414380350a7e1ddc03e80ff081e170c1dc939f0cfa04ec114812104070fdc214954b23da4a4402b8081a39a49948db806d005a023c3d487a301020e1410392ab240a48e2090c287006a14fc02e8777126a01f620785c307724e7c33e834d0452001c25784b3091a0fdc2c68959256e0ffc015838b01c6170c20784af027621148f691cd24fa015c036808f0f524c8cb1f837c80bb008402e8325050e00d409d853f0a2a04843ba8205076a1ce4491863b00fa0352090c05d04aa01741928287006a0d348a6840f01fe048436c93450ce20ce41d08d650ec6066cac28250824301740a5812083a31454af18ccb0dae1b4406a81ef1aca073e2ee824a81b7018c06d41218a7e137c143803501fe103c21485490426215c3da81210a76145438d834d024a073caf18ccb014e035483d84032bd1073e325840b106657a2090ceaf16462464689405d864a1c6c14380350a7e001c1b185150eea08141da87390c76035402e80e38852549a03ec42909c601f202ec0070a7e1dd409d805d00fb47b48e6806d23da16dc1148429081604b48db963f2522012c3d590d080bb0d340039111024a1014251405988824cda026c93322fd00d601a804d029e0154265805900b901a60ab8b5c80bb0084216807d004214fc02e806901c61ff408340e380d2017403e8021091214fc07181078eda15aa071c2790a1e0c6c38d93450db219c49b4861d0c761e7c9a680c1114a038c37693e90032080c001886281c706940d3802901a60fcc29e86c080d301745e78147183d017603e80e30f12216c412885725ae1ed401084cb00ba315460b8a9d101e206ca4b861d01561b1c97d8da506e20e0c5b9806917c501763c4885725ae305c02e8b8a81c701f460e80c38ec2213203ec021063601f4b0e878910ae041c061827901c63072083c45f00fb01f426582d9182d030e0618c03028e2f1a061d63710aa4b3c3718c1e80fb030c03e40e390ba0c32061c15717fe590454e407d804201f460e83450e3a0c6c28a8761045a55f416f81210ea901f6244853f09be008407e8c1d0996145444487612afa488430e80e3179a2df41278bc480f7313c0ae404d83ba0132032c3231ed1013601a814f00aa013403282c100f6171c265851f0f1221843c9807d1536090460c407d8662096c0e886f5153d01ee62785c706421e2442b8861107a1e4c16b807b17fa2dc4166822b1cdd01ee16b832103a20b346008b7504562f42034c0690bca0f4a032c04d00aa14fc0ae820d0041013602a853f02ba015401a814f009a00d40a78489189e538402cc33b1029013624482770a3e313ca708bdb17160cc448f403583ba053c02a8065009a01ec0068059181200d476d8f3302ae2d2412a85250636073a01ac059181200841ea807d04aa3c0451d803480fb055c59b405998120084444827f00b201f43068f3480fb0084444827f04d6273c781400d87ee003203dc055029e01940268c09004201ec03e81070636030c11984d508523ad2119c3d51e020c540fb833b023a1c5c42488a3115622b43fb87e10f2209c426b906b025d030e19d92bb01860f5411942558852552a119c5250a8a215c96b805d1e0101f603e810787aa349203ec07b067601f4a5d92bb0187023477e407d84aa01f412a831503ee149408e853f1e720f644e787ff116a248c13887df109a11e49a2407d8a7e1d84426891680f7055c02fcb49159613dc59b404d829e019403e800702ae017c22f961d0186013426a807b0526021c763897b16bd01ee7a680871e25013619d8525009a4aec2a2962b011a215442b807b1ca5013619d852525761514b15808d009a2152061c0072c3a095c19d92bb011a14942a2885710aa58ac061804d00f63932061c5250a8a215c3da88552c56013403d88351605013672a804d1e2d017e02f814e81071494b158083012a203c67786271cb1020e5828ac31cde08cc58040778a4a151442b87b52c56397467c89191619017e003815700ee017c04183d50186041c26a829386ee2cf2083c4d106362cd477a8efb13b622d4ac440c387aa001c08387230185041e19d852509a20a4c59a8efb027e0c6408385cb025d) (ReplayFast.packedGroup 6 0xbc07e94a70056014c0338135031203dc0d080da80cf56cc163802907120324acd40538a7e001c00a8c4f02ba0a1c01a831b068600bc07e802b0186014c36d838708521384302848301564f0c03b40598a3e23f2029c53f000e0054627815d050e00d418d8343005e03f401580c3026a10a4270860500a6186c4c24053800e313c36393c30e6204842a2885510ae4b4c96b813b292e32940748c668057529c3b693450db200ac30e80fb269a0a8c1508003053607fc014805900cd00be29f8007002a313c0ae8287006a0d0c18d850f028a110402b816100a604a4041857103120bcc07b802f05fa068413283f308ed020e0b0837a80a70a1c01a853f000e0054627815d06360d0c02b83630a1e017436d838722c24cbc30280ab00ee076c14a8549000e215c02987b50106026c42e84fe813758ac67c40838a4a5794b158b0d03d639ba029d2d70f6a014c165812f062a2e3203bc12100ee215c2a285250a422daa03bc7b5059658ba02ec161013655340a34057828a1db49a286d90c3a18ec001802b01f64d341518307018207fc01481a1284500ae9a28671020100560718287006a00540158453005614fc02e84df00ee1ddc18d815708ba152442b87b527861cc402b8121012a246461d407780560a1c01a811f002900ae1438035002a0174003853f01fa00ac054877702ae152442b87b525ae035462280070bf24ac405580770106014a03bc81b00ee062a07bc18103d1035629f8287006a001c02e801501fa00ac054877702ae0c6c1a7814501aa57140d181a10a7e137c21492b701a617f42ef8265072a08041218655033603ac7608b251d6a590475840d5850e00d400a802b049619fc1bd81f081530d3c1928761029205740918faf015207bc6f281ff13c210a4023c21300cd00ae1438035002a14fc02e800700561ddc0ab81648057137c28a87610292057401590ad264204ac07e83f7278610a41db80eb291a011a015c34f04064da436881ef0495005629f876d0a2a1dd40ab8287006a0174003802b002a09e418d93690da2029438481ad0dda04dc9b140a584f20c6c2a0402b800e017407e870d0a7e1db40a4877502ae0a1c01a8343063605142148213256e00ac03380d301aa177c0f8802904ce09940d191ef032e112c3f8402b8a92215c3da8855259e0a1c01a82130a7e1dd41a18007181a137c30293c3014a049407581390fa60e54015817080bb14fc0a28287006a01741b18777063605fc4e282ef098e03dc06980dc82ff0a1c01a805d0a7e0d8c3bb816102ae14dc0a2800702fe10a427181290bfa169c2d192b113324de49ac895c831730641728b8c82530c6c1a785df188a07c40d08129031609f413381ef2b65062e0b0834f03aa0c1c37d8243042105fe143803500ba14fc1b1877702ae001c0b2c4290c0a14fc27185492786215c09092d702ca020e041807682cb2dc41728b6281370d3c3a586fb0135058633f87010421017629f876d0eea0a1c01a814500ba111c13c81490a2a0d0c18d93690da2058438381d5032e555c069416184f20d0c18d8675035a06ac06981d480bb14fc3b68149050e00d4214805d01ab17f4a33820e80bb14fc3ba815702c210a40b2853f0eda052414380350eea177c1ca851502ae0d0c18d8145000e26d40f881f301d606840d1812900ba56cc26082670052035401d82a308921b144cc84bb0dd214742a28855259e272c42f962b1c8d05960038287006a18149e196071936151442a8857259e1ed409282ad157a246461e405da60a4d2c02e81d482c314fc2dc41498ada15bc173414783de084209dcb71057e2d8a092c12516d504e6969944518d104965bb886716e103fe13c80dd000a0a82033c1a100cd03d619a816081e34f4442b40ebabd204e422a8471083102960528c7481b74adc01440a598c6051c63f409b832e093201bc7a724ca48e48f692ab239a082c01b408f869a4adc1ff408182ca03d203ec7f51309015e03e8c8a808f45fc8ec836f2389001e0038020805f0bec1798196800f10b40a58006802b0bdc0cf94070495001e1438035014a00540038489005e103c04794050e1a011c2148020808f122429f820c805f0084023800709120a1c01a80a5109a00ba023c287006a0d340038489002a14fc052809b01fe1d8c26f94e1008e4e849cf85c301b619fc38786bd004247b49488057273e19f48998689027608a41fb82a3064a020204dc19f0c6603c407581ff02fe00a2023c0a5000e1224a70853f09be44cc1438035069a03fc3448021014a001c24494e10a7e137c1438035024a011a00ac14b0292103c05285c3050e00d49cf867d000e12240e8867f0e3a1a241a69347048e0bb40ff809b26c600540c58020813708ac228809a845736b4aa2870e841b552c270922125221254957414982920082102d34d031221b20a4c149014a001c2448287006a00be01780478a7e10a42708046831700bc29f84df008d0526052800709120a1c01a853f109a137ca708021024b2134192871b09120d3428a873b0e7218ec04786d101aa4a4420281250292488424a92af0316073a092c125227102960528020826b07bc221813483a30bec13c8290814b14fc0a88775014a103a0cdd05503361a4434992a083374a9c34a92a2814b0a1c01a853f02a21ddc3ba80a50336001c2448287006a))) (q (ReplayFast.packedGroup 6 0x14842a388570f6a4b1c055884305a2443403384531259049e02c812904c2049a094c01f1581049e4a88af8814b01640a58bbb018a00840a380d900b2339418582612c9102861a7871d0a2e028405240d9804a01646f440c580b200d402a8bbb018a00d402c814f0f02016470640c580b2009401a8de881430d3c19380c5014207e49789553048e0a0cab940a5864e14ac0fc812710dd01661698059004a2c7403dc9a10f6a215c9648e8680bf1484743405985a601640a5802100be0cac7b480a5050e00945ed8e9d1d0e01ec685819109ee35fc95b80bf059238f416a80d918d901ee01088cf085201ec26a8e7880bf0b4c0a5802529fe3a3c5ed8e87059201ec09e8e3d1d2a4e744e282d5098e18cc636405980be052c02c82d3004a14fc5ed80691afe025c1b48e3c80d30f54743405980b2017c16980251d2a2f6ca6b85c72c5635fc71e8e8703ba272474e88751a15017e02c82d3016e00840128b1d1d1e168474a897b12e239e202cc2d31d420096012802102a2055c02c831d002a222402f80691c5a04a497f8af882531f0442b92c91762161c6e7406980b200940fc831d044618740ab806902520c4c3958983167904a6012802102ae0164444806900be0592034c059004a00840fc831d044618744448311134219240c9405f868a017c33f836c80b321e402c8069025204d60038ce510ea3832094c00703ba389a034c13900b300840ab815103ba01642448069026a1eec2a3887d025104d60c58b5680b3055c0a88059026a151c42b87b513422d2a09ac15100b2055c0ee85a116ae2d74094d64715a1017e0fc831d2626583c31f402583ba04d418f876100be01540a78021006a00942af873b0a6e18740948bb51c2e05fc66f41298996171c5dc8bb1049e2dea02fc13500be1f24010405f804204d43b080250a6e157c0d181dd02ae017c09a815700421d8418f873b0c3a157c0d184cb039204a45468a95049e2a2a0e4c15703ba2d5a0d1c135004216844d087c9004a1ecc29b92d311d904d601a813500aa053c5dd83d51c1904d60a8813502ae2cf457483d5153904d60348135004205440d1418ba7c63cc44b8818a834726843de88af0f6a215c01a92c901531eec0548eff0a8a25ec0e4406980d2064e4d087b510ae4b24789413582a2055c09a418b9e4625ec75f41358b4204d20c4c47309b904c63da813080bf017c571418187d603c20bfc4f71c0d017e02f8a9682e34d84075416585922c320a6c2731172050a0a4c7b5103602ac02288df25f5019e20792b7074208241c4893500cd051e3288284828b4d4409dc60501d504e60038e2c826b2a74094c5c715d104962d08b5f0b420e92091c2d315fd04861698b1c81b70b1406d8ba2805f00bc74f40458a1e4adc96b92ff28b2089c10d844505e20114ace936a80ef01dc6f3411f92d6071a044c51109021cf423e4085829a105c0448085104e1e1c24986bb087d046e3568c34823307e44a78263154e18cc10c4101861e14941b2845b092d03ee1a7820281ef0c6c22e40f18a5e0eca076d527208503a60a78d5a806b0a1c01a40e3866223da06ec2f5136d02ee18880ba81b70b1444a40bb8176035629280f10a89030e31880ec8183189c77840a99c1a55d477b40a5865617c204fc32b2afe18ec11d409b851a35ca041cd8307aa3a2a03fc253097901ee6bf826b1d0d01de6f08fd91bd9019e7ee933a80bb09841b2405783ee046c10a404b8326545a023c9eb1a4100de2928545114e0c2c292854527f2202c1308e6e805f3a947ec8e88805b1ac49e14015869e0c8400a960f0bcd005619081f90446269c08040078a7e0a1c01a8007002a143403d802101c6005414380352c1e0c840fc821d000a0374286802d005e4ba4b1582d718c900bea7f962b1c7900b61438035000e0054286832103f2583c974821d000a0374a844015802a0082015c5c125ae525c35b92d70e2e0c64407949707c61fdc2cb8609023100562168021050e00d400a853f000e00ac627804b02b900ae00a8287006a4adc003853f005600bc0ae812b06463da411281ab07ee14fc21484e32a4e0b848e691ed249601b401b8605254a244c3eb87a300fe00b48db40378356092c17b85d512e900be1a3887280570054017853f000e03f41438035256e00ac0ae83231ed208942148917008e015a017c287006a4adc29f8007005605741918f69044a0054017834f294214dc33e87570c060a1c01a801507ee001c29f842909c6549c1708057034206040f68711006d015ea93853f09c61814952950903c258ac632402f81c60a1c01a92b70a7e001c015815d06463da4112812b002a0fdc01781bd034210a412584e305c24c14981809f239a47b48db924b255e01b401685c912e6014e3ec807e805f001c01580150a7e10a427182e10c0a4a94a8481e10a4a151465788610d261c943c98c6f042e30f2015c287006a0d0c18d835d002b0054627853f028a001c143803502ba00ac017805308a609e41a1831b256e09ec052874b0dfa1c0c92680d3005206240ea40538a7e0a1c01a8015000e313c0ae802b04f21db407d819f060a0bda017c27906860c6c95b8057138a0bbc0b0867d040a25a2015c53f000e0054627815d050e00d401584c504aa0d0c18d844100ae256402e402b802a313c0038287006a14fc0ae831b0686) (q (ReplayFast.packedGroup 6 0x2a01bc02f02a200ac7138025005600dc37c8dea806f0094017802b006e4434706866108ae11946e44037804a00ac01b84cb007323846f14037804a148c00f8021028e00d4015854510c21e4c2308de8806b00ac1d58cd4804b00bc0158025006a05446f640358056009400f82d709ca0dd4630402f805e00ac5dd402f8056389c0178fd900563832017c025005638ba006c00d00562be2011c4cb0f12008c03a8856805700bc01a80210056131400f8025099613544d080b30f6a3eac42b86c7006e143c21480390882120423e8043011e1f942a34039934200942e58eba806f00bc01a93e313421ed442b85cb004a0a62017c035005e064a01ac02b001a008426a8429164d00be01780212c3a00ac01a8037134213543d987b5259e215c0a88045007210a475f86b51d5900e6012801f02a200843f2831f0ce201742148400806f00944a585230fa100d601780212c3a007c006805902a22d5c54e8b3d0cc23f9406f82d51616502455c402f85a601ec0068120805700bc291887f006a00ac01b82c9001a048a017c02b004a00bc4d087b510ae1514169805f02a21f9201ac02b007200d4b15800d161500d6292811d003e08a418880bb01aa151405c80af10aa215c01a8130807300ac017831101660352017c00d004a0b24587402b805e148c43f802a806b4b3c9698719067e21649a4958710be058c042402b806a00340158049221a2a72015c039004200ac287802f003e0d1c01281dd00aa0dd402981f9004e091c9829303009e05d41f888fb044101560068025024900ae02a802f0a4600ac2a2405d867e1c6c1a392cf288a1d1c2be82fb0602080437481ad03aa00fca63405580aa00d60a8802f006a003400f940905aa2ae202ac021003e051c017802503ba0dd4029c2d3004200345628b1b162a2aac2a4866104be216c214888701a22c42024c00d297100e600682d3163100de0a88035801a2a72017c02f062200944d080b30f6a035442b85450a4208fc8868bfa805f00940068b5e805700d4006c025018e001c006802b09aa10a46f9402b829607740248039005e00ac0068007006e2dec5dc805d177900de01c8037009200e4017802b001a001c671810119cd012601c802f003e052c4e489490c3a012201cc02f0072052c0294039803e272401c4053800e0034015801f004a33a47188bbf121a0ccca97825d0072035ca028c60809300ac00680070fda215c96b9479177a58ac6ed40398056001c01284e4805f0094063842d004a031c0a5801f028e00ac0068007005e00e401bc02b06160cd4291800d000e007c01b939104c22ee201cc025018e007c0a3802b001a001c1d58ce2805f00945df8e2b19d201e40d8402b800e055c0068025018e052c5d6842d00ed00361698157004a031c216800d062600ac00f8e9d00a600c430e86271292342a006c1dd001a001c421400d829600bc0068025018e007c29f877500a63a8495b82ab025608a404f889d2afe072c2db81ad0d8e11ec23a80bf009200e2029c025018e13542148e78807349f48e681b723da01b401c8053033900be5ed8025005e00ac012853f0eea031c003889d2afe5454ad6864b00760a04747801f068e148c2f581d680570094171401f80c2007c02a82d3005635fa01ac8570f6a26841698b17016e2c7a015c01f02a200d400f805500560b4c7438fed02be22d2030c151003d00d600f81510069011601292c91e2900d600f805505a60094751402b8296007e00f8ba503ba00ac19e801f004a036c613402b803e009460f401f803e053c29287d10056007c574402b803e00ac0a782d30042055c2148d771ae610b426a83971af900ae00f8025029e368c015869915d900ae00f8025029e055c1698d82803f149408e803500420cec0228061010e019c18c8681012a01a400f8e0712f637bc26a80d5248e1514b159611257602b442a8857047200aa00fc06100ce0114292801f0632021c38b833b023a00844d080b30f66589c06a92d3259e037c26a88592b0e10a47208239039a026a034c0871ded019e0308087167a00d40228061010e00840ab80671bc210a418780e309aa37ba033c15705a601a2030c045006a008403085c700ce26843d987b50f7a4b4c42b88af273202a2033c02507aa3842022c021008a019c04380831e26007c012961d0515020e01a80871c1a26843d992cf2b123c32033c3d5004a3c52022c061008a021c59e4061808a01660128b5e808b00842168045010e00d4010806108520b4c7058def00b20f62030c08702ae008421482dd1cea561c02cc4d52c3101160ab8035004a01140128082808b0b4c3c08e10804b0774003802500b2389a012c067004a01640524025818a016403380a101b20094022809700b205cc0308521059a373a030c40f03f20d3c123806100420164187817303721b2c29f8547092e215c30e92d7285a40a4166808f0d8e05246e8409785ae0b34553944915dd011616b82cd18be51246ed4025818a008402c806701420364012853f024e0c3c08c8a8f1762148496486cb092e215c5d9861d0f6a4b5c02292c720520b3405586c717564bec04b88de8233007c08c4127977a007c57d40a180b2019c06280210142029609a8e2c80cf016471380c501b202940108147024e0164033826119c9019e0108059004a14fc5dd8af91c1a) (ReplayFast.packedGroup 6 0x345445188ad17c64b3c3c8957110a23b1c6c88015134237ca06cc10117c60b5c06c8c7a824b10ac01a411982b200d206cc35505a617ec6f988011b22021c7564007800e0364042406782b22c9a02cd39900cd011602c815f1fda011207fc31b299503860fc85bb0046091a064c071060d026e1a781ef0389023e0f9956f03d100160ad8004804f009c0ea407d8142189c02e4005800a01f403ac07505aa01b203ec151023a01f4a04803880fb01f422994ce80fb0bb431940798a16005a03ac09b05aa0342021c04300ea58c464340758c4e189461640439dce30dc3188cb0805b0d1caab4021818e038c042815501b50016286831b02ae15ac0ad8017000a02ac010867505ee01d40108675035a054400288a50b22056c00b80430ad500860ad856b0a1a00b415d80790042028203cc02d033e0014055815b002e15ac0ab831b0a1a01d612180750d8e04cc93481db00f101d60cf81ab04f20a8440f80fe805b056c2b58347213a00b43a580170d521db2016c151000a01d40ad80170ad6493401689bf27d101d62ea8707249a4fa2002c00500ea17540e74075863609e400282a30d7a44f40ad8017068e065caab8118800b0c6c13c800502b6005c0a8856b0a1a19d42c882f7035606b490a80d3026e218c121804384221db4016c15b002e09e4926831b068e010c00294cb054644f408c80d30cea56540ea860f0da61ac421880ed09c6504c01680eb00e9010e0ad801704f249340a8815706360d1cad980ab27d225a4064934d0082010c363807d2b2a01e435881da80f3023c7d5807880fb0aec25b84af094a0fa40c9402182b6005c13c924d02ae0c6c28683470dda164440c81ad03d6038408c8083015605547d586c7054201f49a680d30536059ca538431085a138ca098020823309e41a38005054644f47cf80d30da60752070c279103216440ad801702a2055c18d80e1012a0464092862704de078c055913d02ee1db2070c2791032056c00b850d068e1db41778127002e0c6c070805d00da097c313903d242247bc94141eb82b6078600b814883bb1c4c122804325b5075e1c79533055d036605a80d883a3198cac48fe524460f5c45a414d85ae3a720a3c0170092051c0a641cb839631b20c1c34b0305073616b82cf1c79072e16b82cd18c907267c1948e837316c441f41b7990a2dcc6498caf10a231420a1c08d2a7a050a0d7c301035d051e034814710a2053a0a6c017029906c60d89195233106c624d83cb078a49420d1d473034649641e7925a83470f141e3925e8203054c080819d86aa01920cac15100c904060a8810082eb005c05d41718b560a82089c56d214903062ac804d809a04540899176808f011c0b88629018105c62768eea82d32b1c3138b30829723445c0862717d903d626c8be881d32b3c27a8b2c800b0bfc002829e817b005c0ab93130092049430e850d0b12048203fc05502420234074406582e205d407a82d301a2065407a82d301a2005c0a48171033a05d40508065010601fc01c833506ce4b3c05e805f105e014a05ec2f700a61ba4296407f82e206740ba889f003f05d40b880f505a603440ce80a100ca005c216801e80cb03d400b814902960474032889f00be01fc029406584f23ff400b814901ea00e4400805f0c221164401813d02d202f4032419d81ea0b4c068817102ea005c3bb819d032a028402e82612339067607a82d301a205d40b8810f002e052402e819d023a1d040ca80a0833b005c0a4805d032a028431381e30296020a0cac017029206540d48082832703ac0f8919100e9007e09e80f50106007c050419185d641ca003c00716850276003809c802f001c00b418b800e205a00ec007003905fe0038c0482fb001ca4f4175800e4b8a0b9c007216905c6003902082cb001c4c04163800e33220afc0071741053e0038dba829b001c79e4149800e3d020a3c0071dc504f60038ee08273001c6b44135800e2c22098c0071cd104be0038e6a8257001c7364129800e3c7a093c0071e5d04960038a988247001c5e54121800e2eda08ec007182104660038c0e8203001c73b40f5800e3a6a071c00719c1036e0038dfc81b3001c70940d5800e3852068c0071c41031e0038e22818b001c71240bf800e33ca05dc0071a8502e60038b86816f001c69340af800e346a054c0071a0d02960038d308143001c6a0409f800e327a04dc00718b5025e0038c4c812b001c5b7408f800e32aa042c00715ed020e0038b5280f7001c6564079800e2ad203bc007190501d60038c7680db001c6544069800e3c22033c0071c9d01860038c8e80bf001c6dc405d800e3cea02cc00717e501560038e0880a7001c7834049800e304a022c007182900ee0038f448073001c7a14037800e351201ac0071d7900c6321817c805f14bc0a6402b8b46523a013c71f0e4200ea012c34f22a1008e17494e28043001c0b88ea6803f055426d8dc2801b189c3128cfe801747041a94007800e0084216802f02a200940068037005e00ac00f800b1bce03d432f802719c6008c70b910d1319002e0128523001a00dc017800b00624434245802b1bc2277c6e44031805600e2005c00d004a148c01b8319118a00bc01083f70056007c26587890062215442b86270c46187c96787b525ae00d40978941292e009c058865f01ea1d144de86ef0dd6)))) (q (q (ReplayFast.packedGroup 6 0x1a8c0458327044607f44a480310d4e12a402781f08117022c219815c811710b421880290d4608849b0900500621aa4219831d011605440ab822303fa064c4e980dda93213840e24029886601940e5802901ba046c0d540dd8d5e4012014c433085a075435886af10e20c74218815702a207cc018822303e2064c9b0817b03f6069c0d280d90052138407780dc83ab21c4045815103aa07820e5c4330862504c0e5824b06f2017a0eac1570109072e21894130d6207c20c4c18924fa07dc8db41c58d4e03620dcc1cb0212519a0b4d36123c1032644c81c480e70324039414da72a198497e40a3985a028c6184145828a06e40b4814d24e5051693d92a1028a4a3a0e6c691255a4a7c0a192888297495c92e814324c904262d485a70b4616942fb85f90b1a06f40ff941303f210d400b819507ee08140ea81cd04021ddc0ab808309c6113c0a583810211052e91a9189029648c2084c28f03aa005c8d2810f0212078c90b835b018e0ae4150420980fa0522102c5f703f2168c2d482210407017400b80a10c4e05220fcc55903f108062d185a5253224dc0a591be83f317e40ff94130b4e15740c481f883ff17dc2fc856d12e906260c48153002a49da0fcc8e511c607de0a5929083eb14cc25885550f8507be2ab81eb91ba00947c141d183a23b3c3148d2c83cb14bc40787bf27350776220853303ba09142b680e900324d3c25d84b90e0a4d020ebd3450db252720b3c1d703ca05340b391b483cb46bc09a928e83b714cc990877f0a4d075e8dc92a102a64a4a0ead1c3253a052c943417583aa46d48d28175237107560ea927b026a49fa0eac177002a4a820e8c6270c4a345a0e7cee71e1e18c469440c98192141a0e6c1cd235e46d40a191a4839b073493d815324e5073600a814b251d05a60dc927e81d315bc1c383f4818703a4568862902d10036750800d1a12189c0618ee683971a9430241c58dda51ac33a41bf89e613c427784eb08c611bc3cf415d820205720dcc17502864a4a09cc059027104be02480df025d03e681a80f8836f0b2409741038aba040c0db815302ce4a920dbd1b1252e156409a9290835f0ba4a2741ad8eca1d520c9c08503c106268d48143236104568de81752351040e8db91bd029a46c2035c15f01d5014600589ac806746140198115245500ce0d6922d020646141f0922707b648a40288189006616f403587990f2e4c8c9d9922f1106064c2ab832c831346140d681e52459040e0d6922d230a059c91481b7035a48b48c28177244e059c91481bf20c606bc2018409093e040c8fb8559031106be0d6922d230a05dc913952b035d06deb329208835b46140d6922907ce052c9139433021e47da0d8c17300d906be08191f6835b06b4358922e835b0f7c302941303d1024e6b2809308764df40bf81ad035e08d4117920c835f475411891da835b482c909823d23ad06ae18e802306b9068e0e3806c832f0c6418b8ad0806f1edc0b2803703a202e202dc50900b501ae1dd806a83270eec1d34015879600520bbc3cd002905d61e4801482d7133400a4167878e00520a9c3c5002905361e1801482970f0400a4145877e00520a1c3bd002904ee1ce8014826b0f3c00a41338a5e050a096c31b053d00ae34f802a8233169c048410580360a2207ac01503624e140d140eb884a139c21040cb86321c5c0b5884881830054026951f2c7d029e2698014811f4c943d28734810b021408e80390a6204c415980d0810b04d41648084811307e418e8343060d01ce30c8506807f052c07a400b802e10bc00a842b02b20ca40398175011e15740a9884d014e002c09b81672c7d002e00b8159085e01cc0ba808f0aba213421580a7065201e439c93250c7a00fc367864d2c1e054c2a7814d002a1da438d80890e7a11ac07581af2612174c2e6824b05861d4c00540a7a6a24a6c00d800f01960222047c0170a9e01e400b83290b06005c2ae8079002e10bc194842b03ae05d4039801502b21da438d93250c3a18f432681530006029c04480cf053a4de40478144814f029c1fa801926dd022608280c080e7005c2ac80170a6610bc215876900f20ca438d8073088202240d7817710d611fc08c89b50266087208cc01509724c24075407380f20ca400b855d264a193431e960f0e7210bc21581d70a6600540ac87690e3601cc00c937907ea141c35f88690bda08dc1d7813a80e7005c21580790a661c6c194855d264a18f4326960f02a610bc0eb814d002a1da4096850710d201cc0c2808f043a181407594130c6e522c08c412d832626d4a099359269e04b48c881b683270054a28871101d505de00b842b00f20ca438d864d0b664c9410f854d035d05d62ac8016809b0414026414d82b6005a086c14d195d0416082810d021245ea0b3d40b03720e4a039c4fd089201cc014406980d205d20afc39b002901a603484f7029d049609882c901a103b607684e30cba033c0c5800723f904660e681ca820305440a9806481b303ac00a40a386e60052033c44128ed00d60ab8064802b0054763803501b239e201ac15b006900560808119164e00d40ad8e7900ce0054762406786aa00d40338d15014617ea033cbe3024a3aa401a80671d7e162c0ac8d91164e07d47564067806a019c0928ea910563ab200ac319006a10ac2198ea91d7e3ab40aa8c470202) (q (ReplayFast.packedGroup 6 0x13a010c1590009007e2ba801f2122460200fc111021647d200ec5590009005e1f480d8800f040c002c06502ae020c0108065003e065405e80650042001400e8017000e06dc063400780ca00840028007003a007c9f5807680430204003c02f003a00a402e8195006a020c032800500be001c08e833b03c2008406a94c50f821f1496b878f110a04f4214805500fe19940354021ac4a049a003c035005e0194002805f01060654003811d00a64e643e087b51341001e01a802f00ca00144e28007002e007402f8083032a031c0908055004e23fc4074007803a0084014805d002e03b4067865d0316001c90091f90d2a480c21481c8805f007409240278052065408e801f00ba1874312813d2626143cb07805f00a610343328180803b019400e8029002e041c00e8157005e020a00ec0310362055c041803901ae00c41a281950052007c08e801d004e0c842b582790076583c0198fc3030e060c28e814710ba1f0409f833b00bd00ee3a7874b04d100e600f960f00620d1401981850072063413c81b08073007c019818700620d14190822303fa012c0d84033803a007c1908029002e08840c88171135500c600f80211869007600f8021186a019400f960f004e0c840108029002e06c42b5827906821db47e18099138a10a400e809d01921384018928d254647a420d80608063008404e84e1278500be013801f032a00cc1e888b50f820114079807a804f007c2868064803f007c0328005006a020c0138195002e052408e805303ca04c2013c0290405007e02f8195007205f4041801f0062005c0a4811d005e02ac059802701a100e60ab801e8063058c05b8165033a02a40ca80b9002e02ec014805d10a24e640468665015e1f043e281570f6a4b5c3c78083032e26844a0880f292e206c86b80e30c3a1b1c05580ad016202943cf92fb017e0e0c01880eb00de04ec12c40278052017419d80cb0f6e09c40b7812c8043009c0108124804f019401c8157004e020c0d481e0804f009c01c81e7032a008418d80f90ba600a401d82a5009a0f9ca90403b8156055c041802f8052005c0a4820903c5008600b802100ca00e40ab8083004e079c07f80ab04f20c6c15086c71f56067c01780170072009c01080650052079c13c831b0542174ca908429125d00860328039004e067c0f3819502ae020c02f81e100420474a2c87c12732014a010c1e10072009c0cf8157032a047402f8029004e174c01b833b0106005c2148057004100e60d8802900ca03dc03a40378c0a04242fe4027804e0192017c195005e0122019c02900ba065400b8049025e00ec2da814e804f055c0ca802706860d141a0835903c2068c0f4816f006655ac0424033810600a402e8195006e017a017c02900ba005c034402780fa00cc036802f0cea00a40849309085201f4017802902ae00cc03681e9007205e4002816f010606540138146805f01f40ab803300da07a4002802f063a05ec1ae80410dc2017c0148195023a017402988510cca023404381b9085204f2043d1d3021e45d2020c02f063a0d7403e800500be00a40ca811d006601b401c944b0212017415e82c312fa05b49e4865b00a6214409e402f80fa001402f803300da07a401c81952b220104043835d005e25f43a8804c805f00a40ca811d00ba035c09b89c500a606e401784f7085202ba043c35b065e4e7409b4081805201740ca80170eda047402f80530d0e178a03ec03300da07a40148195002e01f43b6835d063a0c6cac880412802020203ec12503c2055c019806d03d205e40b78083004f0c6c084802900ba028403e87b70006078c02f80ab016a03ec0438089004e11b409440338052005c0de81c700660d643b685a920fe514c29b81730052065407b82c3026e063a044c005032a17d40b084e102fe027407e921c810f00a400b8113121e026a019c089010e00ca044c1df03a5021e0e081d9231901ee0ca81390245015e09e8057014100e601c8195023a001402f808700a501de06282c9025501060f481f10082564200ac077002a238c0bb92a4802b04d400a928080ef04548db40738c0a0424984405982121812018c0df026500a6219806502ae00c42198029010602840aa81e0806310cc216813c805310cc0328031005210b4218843302ae054402c81e110e2021202cc15701060544002805f00ee0b544d0806109920252018c31d086610c40189413005210b40a881572c1e020c02c82790ad60d040b486af0d6203640008d850446138427181bf03f625a42208073094e545a02cc50d07520784aae81b5035a504c000807b0366003c1c980592a16036202cc05909c101eeb07931305b6022202cd413036a560c02f95b70a3a0f4445a87c1008a4e6c02c4077832a036c02a807f02420fb419d852f028203c43e2866f0f1e031420f806507ca057c06a4031823e10cc014842d00ee01841f680e1012e10c403d86a70d6200c44e3826d012501ee2168433005201dc03083ed01c2025c03d80310eca019203dc42d086600a403b806107da038404b8031085a10cc014807700c20fb40708097086201ec04a852f01e202349cc865f0f8a1acc049878f0c8618e4246841f02be027a03dc433032900c603d866f01e2065404a4029886210b401486a304424d8401886a90866022c193822301de039c06e40ef8052) (ReplayFast.packedGroup 5 0x10c02381d104c60532002c56f0ada00a402280050072016c3ac82e9000e01e401e40078052001401c805b0b3601143ac82f505d2269c004804100b2000401d8659003a001a004c56f0ada00ec0209537269e594c0304007800e01940a54007a70a01a407a4005807200d402080291f06001c01d8019271a016c1a7871d000a504ca4c8247060212d2003c0412922001600e80050052010401b8016800b011438e803b00820e44008800f271a034ca488005006a141a002c04100760e4400985710052113400284a100b90016020803b270a001a000c03b005201040288077001600241b893610442007401c8033004200d40009385071e0e44274856d26060044007934f0e3a4e3406981670a0e030c0dd8437014e0dfa000c03500660024028803b0052010400085b108ce0e4c008800f271a034c98c95bf0d7e1c7417c8303004e1a1a000c01d00760104004805119820004027875f000d00060148041000200d40198039003a0024028803b012211a49818f83069e016c002850701ca0c04123802d0342017c6d6400580a200a4020803b001202447c180392606016c080801d005e001407480711b5a18cc0864009803a0104037800b00ee014432f803b005201041cc9499033252440258019007204040108035271a002434382751f0600dc0ba802b004a583c01184b50ead00ae449808e801300a4028803b0082524400c938d006a0084080803900c65264025819928260e6400580770cbe00bc0d7800925e2009400184b513224de402640259dce030c0e7803f07da14bc20e88310f6a437496381bb0156014a005c051007600a40208039006250f49a5834f004a002ca31865921da01e41af82ed003a58e400b400b808200ec0148051006250f49a5834f001600aca4785ad00f6007400b407ba8264efa03bc029005e3a7201bc5cd006d01d6020801d000d0056020801d0029014600e8051008201d4a09800680eb01d401c837880eb092c0148dbe80a300a402080750ba2173c2e9801d049601448ee8dbe80a3544c0b580511e6101d60148041006d01ce00e806f80720622036c031006d019e025806680d7012c01b807313b9014e220805280cf0124033406982ce066c34a8691252a054c8dd4065828a1a5494b92a502864a02002c1dd000901860fa800480bf076c002405d83de001202dc1eb0009015ea57800480ab016c0024053a9520012012c0250009014615a8004809f4b6c002404b8a660012024c5090009011629a8004808310bc002403b8856001201cc55d000900d62aa80048067153c0024015800a157400a403180a2045a017c15b0009009e123824d2606))) (q (ReplayFast.packedGroup 3 0x460058041007600a40368039008200ec002838f0002004400e814b039a4a74943814325550046005804126b6547c00d800f003a0084066801e801b0024959400b808200ec002838f0029001e95c869324d500160008029000a4c0c01c800700120104006800b256500360008029000a4c0c01c8007001201040068693001649aa006c001005200149818039000e002402092b90017203400a400980121a3c34a926c80134ad43489266800f00e400285e10b4616944e3810900ae00240178006801300bc2d18039008204244e385a90b4e000401d923d250e474493582070146098c67e8cfe800f000401d8029001a) (q (ReplayFast.packedGroup 2 0x4a4c81992922110400c800f00aa4e3408285072a92075c001960f038607b40214001806600e400e80050092000401d802900820024003800300624d3c154801900ce1104ad1871b0a0d001e0068009000d001601080410022001401d838f00164de4a48807280170104005800500760e3c00e80390181) (ReplayFast.packedGroup 1 0x8200a4002801d0002000cb0d844100d5000e02080010076007403780390232590a000c075004200cc00e8005009200ec01480412826)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39635 : (runProg 6 (evenMask 217) (s39635,get4 s39635 0) p39635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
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
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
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
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h46 h60 h64 h72 h76 h80 h88 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39635 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R Z6154 u71 71),(R u1 Z3 1)⟩,⟨(R u93 Z1083 93),Z4540,Z7280,(R u93 Z1083 93)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5296,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z2677,(R (R Z5622 u60 60) u124 124),Z2677,Z2677⟩⟩,⟨⟨(R Z270 u8 8),Z3823,Z6392,(R Z270 u8 8)⟩,⟨(R u93 Z1293 93),(R (R Z4724 u60 60) u124 124),(R Z7758 u64 64),(R u93 Z1293 93)⟩,⟨Z2185,(R Z5382 u103 103),Z2185,Z2185⟩,⟨(R Z2834 u103 103),Z5724,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z563 u76 76),Z4194,Z6578,(R Z563 u76 76)⟩,⟨(R u93 Z1496 93),Z5128,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),(R Z5456 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3042,(R Z5826 u103 103),Z3042,Z3042⟩⟩,⟨⟨Z924,Z4349,(R (R Z6778 u64 64) u68 68),Z924⟩,⟨Z1737,Z5213,Z1737,Z1737⟩,⟨(R u113 Z2516 113),Z5540,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3321,(R Z5989 u68 68),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,Z6210,(R u65 Z28 65)⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z4592 u103 103),(R Z7382 u64 64),(R (R Z1144 u70 70) u88 88)⟩,⟨(R Z2000 u40 40),Z5312,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2742,(R (R Z5644 u60 60) u124 124),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z440 65),Z3868,Z6434,(R u65 Z440 65)⟩,⟨(R Z1355 u92 92),Z5072,Z7818,(R Z1355 u92 92)⟩,⟨Z2218,Z5404,Z2218,Z2218⟩,⟨Z2868,(R (R Z5750 u60 60) u124 124),Z2868,Z2868⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4232,Z6636,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1531 93),Z5147,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2384 45),Z5480,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z5846,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z968,Z4383,(R Z6841 u68 68),Z968⟩,⟨Z1786,Z5230,Z1786,Z1786⟩,⟨(R u49 Z2532 49),(R Z5564 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3372,(R Z6020 u68 68),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,Z6253,(R u65 Z69 65)⟩,⟨Z1172,(R Z4636 u103 103),(R Z7572 u88 88),Z1172⟩,⟨(R u109 Z2110 109),Z5328,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2771,(R Z5664 u103 103),Z2771,Z2771⟩⟩,⟨⟨Z495,Z3926,(R Z6474 u88 88),Z495⟩,⟨(R Z1409 u92 92),Z5089,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2240,Z5422,Z2240,Z2240⟩,⟨(R u113 Z2933 113),Z5784,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4274,Z6666,(R Z748 u16 16)⟩,⟨(R u93 Z1580 93),(R Z5171 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2456 u40 40) u46 46) u64 64),(R (R Z5500 u60 60) u124 124),(R (R (R Z2456 u40 40) u46 46) u64 64),(R (R (R Z2456 u40 40) u46 46) u64 64)⟩,⟨Z3228,(R (R Z5866 u60 60) u124 124),Z3228,Z3228⟩⟩,⟨⟨(R u28 Z991 28),Z4432,(R Z6876 u68 68),(R u28 Z991 28)⟩,⟨Z1822,Z5247,Z1822,Z1822⟩,⟨(R u49 Z2586 49),Z5583,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3462,(R (R Z6056 u70 70) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,Z6350,(R u65 Z128 65)⟩,⟨Z1216,Z4692,(R Z7668 u88 88),Z1216⟩,⟨(R Z2162 u46 46),Z5351,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2795,Z5694,Z2795,Z2795⟩⟩,⟨⟨(R u12 Z519 12),Z4156,Z6546,(R u12 Z519 12)⟩,⟨(R u29 Z1474 29),(R Z5107 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5438,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z2995 u124 124),(R (R Z5808 u60 60) u124 124),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4313,Z6694,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5192,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2493 49),Z5519,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3294,Z5942,Z3294,Z3294⟩⟩,⟨⟨(R u28 Z1007 28),Z4476,(R (R Z7111 u71 71) u88 88),(R u28 Z1007 28)⟩,⟨(R u104 Z1855 104),Z5273,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2628,(R Z5600 u103 103),Z2628,Z2628⟩,⟨Z3531,(R (R Z6100 u64 64) u70 70),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3618,(R (R Z6168 u64 64) u71 71),(R u1 Z11 1)⟩,⟨Z1108,Z4548,(R Z7308 u88 88),Z1108⟩,⟨(R u104 Z1961 104),(R (R Z5300 u60 60) u124 124),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u49 Z2682 49),(R Z5627 u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z318,Z3830,(R Z6402 u88 88),Z318⟩,⟨Z1316,Z5057,(R Z7765 u64 64),Z1316⟩,⟨Z2189,Z5389,Z2189,Z2189⟩,⟨(R Z2838 u103 103),(R Z5730 u103 103),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4204,Z6586,(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1501 29),Z5133,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),Z5460,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3046 u124 124),(R Z5830 u103 103),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z929,(R (R Z4357 u60 60) u124 124),(R Z6801 u68 68),Z929⟩,⟨Z1756,Z5218,Z1756,Z1756⟩,⟨(R u113 Z2520 113),Z5544,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3328,(R Z5994 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,Z6218,(R u65 Z34 65)⟩,⟨Z1148,Z4602,(R Z7503 u88 88),Z1148⟩,⟨(R u104 (R u72 Z2069 72) 104),Z5316,(R u104 (R u72 Z2069 72) 104),(R u104 (R u72 Z2069 72) 104)⟩,⟨Z2750,Z5648,Z2750,Z2750⟩⟩,⟨⟨Z455,Z3876,Z6442,Z455⟩,⟨(R Z1359 u92 92),Z5076,Z7825,(R Z1359 u92 92)⟩,⟨Z2222,(R (R Z5409 u60 60) u124 124),Z2222,Z2222⟩,⟨(R u104 Z2874 104),(R (R Z5758 u60 60) u124 124),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4243 u60 60) u124 124),Z6646,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),(R Z5157 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2394 45),(R Z5484 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z5850 u60 60) u124 124),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z972,Z4395,(R (R Z6847 u64 64) u68 68),Z972⟩,⟨Z1791,Z5234,Z1791,Z1791⟩,⟨(R u113 Z2552 113),(R (R Z5569 u60 60) u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3384,(R (R Z6028 u64 64) u68 68),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3735,Z6260,Z88⟩,⟨(R Z1196 u88 88),(R Z4647 u103 103),Z7615,(R Z1196 u88 88)⟩,⟨(R u109 Z2122 109),Z5333,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2776,Z5675,Z2776,Z2776⟩⟩,⟨⟨Z505,Z4124,(R Z6482 u88 88),Z505⟩,⟨(R u28 (R u12 Z1416 12) 28),(R Z5094 u103 103),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u12 Z2246 12),Z5426,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2965,(R Z5791 u103 103),Z2965,Z2965⟩⟩,⟨⟨(R Z776 u71 71),Z4293,Z6674,(R Z776 u71 71)⟩,⟨(R u93 Z1591 93),Z5179,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),Z5504,(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩,⟨(R Z3235 u64 64),(R (R Z5870 u60 60) u124 124),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z995,(R Z4439 u103 103),(R (R (R Z6981 u64 64) u70 70) u88 88),Z995⟩,⟨Z1832,Z5252,Z1832,Z1832⟩,⟨(R u49 Z2590 49),Z5587,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3467,(R Z6074 u70 70),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3773,Z6364,(R u12 Z161 12)⟩,⟨(R Z1224 u8 8),(R (R Z4699 u60 60) u124 124),(R Z7680 u88 88),(R Z1224 u8 8)⟩,⟨Z2171,Z5362,Z2171,Z2171⟩,⟨Z2802,(R (R Z5699 u60 60) u124 124),Z2802,Z2802⟩⟩,⟨⟨Z531,Z4164,Z6554,Z531⟩,⟨(R u93 Z1484 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u45 Z2312 45) u46 46),Z5442,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z2999,Z5812,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4319,Z6702,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5198,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2502 49),Z5527,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3304,(R (R Z5958 u68 68) u71 71),Z3304,Z3304⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R Z4501 u60 60) u124 124),(R Z7152 u71 71),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨(R Z1868 u68 68),Z5281,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R Z2650 u60 60),(R (R Z5605 u60 60) u124 124),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3546,(R Z6118 u71 71),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R Z6186 u88 88),(R u65 Z20 65)⟩,⟨Z1118,Z4568,(R Z7338 u88 88),Z1118⟩,⟨(R Z1975 u70 70),(R (R Z5304 u60 60) u124 124),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u113 Z2713 113),(R Z5631 u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3847,Z6414,(R Z322 u8 8)⟩,⟨(R u28 Z1323 28),Z5062,(R Z7781 u64 64),(R u28 Z1323 28)⟩,⟨Z2203,(R Z5393 u103 103),Z2203,Z2203⟩,⟨Z2844,Z5736,Z2844,Z2844⟩⟩,⟨⟨(R u12 Z580 12),Z4212,Z6594,(R u12 Z580 12)⟩,⟨(R u29 Z1506 29),Z5138,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2361 109),(R Z5465 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3050 u124 124),(R Z5834 u103 103),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z934,Z4368,(R Z6812 u68 68),Z934⟩,⟨Z1760,Z5222,Z1760,Z1760⟩,⟨(R u49 Z2524 49),(R (R Z5548 u60 60) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3337,(R Z6004 u68 68),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3682,Z6228,(R u1 Z38 1)⟩,⟨Z1155,(R (R Z4612 u60 60) u124 124),Z7526,Z1155⟩,⟨(R u104 (R u72 Z2075 72) 104),Z5320,(R u104 (R u72 Z2075 72) 104),(R u104 (R u72 Z2075 72) 104)⟩,⟨Z2754,Z5652,Z2754,Z2754⟩⟩,⟨⟨(R u12 Z470 12),Z3880,(R Z6454 u88 88),(R u12 Z470 12)⟩,⟨(R u28 Z1370 28),(R Z5080 u103 103),Z7835,(R u28 Z1370 28)⟩,⟨Z2229,Z5413,Z2229,Z2229⟩,⟨(R u104 Z2883 104),Z5770,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4254,(R Z6651 u64 64),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1555 29),Z5163,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),Z5489,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3197,(R (R Z5857 u60 60) u124 124),Z3197,Z3197⟩⟩,⟨⟨Z982,Z4408,(R (R Z6855 u64 64) u68 68),Z982⟩,⟨(R Z1812 u103 103),(R Z5239 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2556 113),(R (R Z5574 u60 60) u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3434,(R Z6036 u70 70),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3741,Z6274,(R u1 Z92 1)⟩,⟨(R Z1200 u71 71),(R (R Z4663 u60 60) u124 124),(R Z7643 u88 88),(R Z1200 u71 71)⟩,⟨Z2146,(R (R Z5337 u60 60) u124 124),Z2146,Z2146⟩,⟨Z2780,(R Z5683 u103 103),Z2780,Z2780⟩⟩,⟨⟨(R Z509 u76 76),Z4133,(R (R Z6490 u64 64) u88 88),(R Z509 u76 76)⟩,⟨(R u28 Z1424 28),(R (R Z5099 u60 60) u124 124),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u12 Z2255 12),Z5430,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2979,(R Z5795 u103 103),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4301 u60 60) u124 124),Z6681,(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1595 93),Z5183,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2473,Z5508,Z2473,Z2473⟩,⟨Z3254,(R Z5879 u70 70),Z3254,Z3254⟩⟩,⟨⟨Z999,Z4445,(R (R Z7030 u64 64) u70 70),Z999⟩,⟨(R Z1840 u40 40),Z5256,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2604 113),Z5591,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3495,(R Z6082 u70 70),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3795,Z6376,(R u65 Z239 65)⟩,⟨Z1254,(R (R Z4711 u60 60) u124 124),Z7735,Z1254⟩,⟨Z2176,(R Z5374 u103 103),Z2176,Z2176⟩,⟨Z2810,(R (R Z5705 u60 60) u124 124),Z2810,Z2810⟩⟩,⟨⟨Z555,Z4176,Z6562,Z555⟩,⟨(R u93 Z1488 93),Z5116,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2316 109),Z5448,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3017,Z5816,Z3017,Z3017⟩⟩,⟨⟨Z894,Z4333,(R Z6712 u64 64),Z894⟩,⟨Z1712,Z5204,Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z5531,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3313 u124 124),(R Z5966 u68 68),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z4508,(R (R Z7169 u64 64) u71 71),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨(R u109 Z1905 109),(R Z5286 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2654 u60 60),Z5611,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3559,(R Z6130 u71 71),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,Z6198,(R u65 Z24 65)⟩,⟨Z1128,(R (R Z4580 u60 60) u124 124),Z7363,Z1128⟩,⟨Z1995,Z5308,Z1995,Z1995⟩,⟨(R u113 Z2726 113),(R (R Z5640 u60 60) u124 124),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3855,Z6426,(R u1 Z415 1)⟩,⟨Z1343,Z5068,Z7788,Z1343⟩,⟨Z2211,Z5399,Z2211,Z2211⟩,⟨(R (R Z2864 u40 40) u64 64),Z5742,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z618,Z4220,(R Z6600 u64 64),Z618⟩,⟨(R u29 Z1510 29),Z5142,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2365 109),Z5474,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z5839,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z959,Z4376,(R (R Z6822 u68 68) u88 88),Z959⟩,⟨Z1765,Z5226,Z1765,Z1765⟩,⟨(R u49 Z2528 49),(R Z5560 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3352,(R Z6012 u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3704,Z6242,(R u1 Z42 1)⟩,⟨Z1164,(R Z4624 u103 103),(R Z7551 u64 64),Z1164⟩,⟨(R u45 Z2084 45),(R (R Z5324 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2764,Z5658,Z2764,Z2764⟩⟩,⟨⟨Z476,Z3884,(R Z6466 u88 88),Z476⟩,⟨Z1400,(R (R Z5085 u60 60) u124 124),(R Z7845 u64 64),Z1400⟩,⟨Z2236,Z5418,Z2236,Z2236⟩,⟨(R u49 Z2901 49),Z5777,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z722 u70 70),Z4259,Z6658,(R Z722 u70 70)⟩,⟨(R u29 Z1566 29),(R Z5167 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2421 109),Z5495,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3207,(R (R Z5861 u60 60) u124 124),Z3207,Z3207⟩⟩,⟨⟨Z986,Z4416,(R Z6869 u68 68),Z986⟩,⟨(R Z1817 u103 103),Z5243,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2576 49),(R (R Z5578 u60 60) u124 124),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3455,(R Z6048 u70 70),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3760,Z6286,(R u1 Z102 1)⟩,⟨Z1208,Z4680,(R Z7653 u88 88),Z1208⟩,⟨Z2156,Z5342,Z2156,Z2156⟩,⟨Z2784,Z5689,Z2784,Z2784⟩⟩,⟨⟨(R u12 Z513 12),Z4147,Z6536,(R u12 Z513 12)⟩,⟨(R u29 Z1468 29),Z5103,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2270,Z5434,Z2270,Z2270⟩,⟨Z2991,Z5801,Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4306,(R Z6686 u64 64),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u80 Z1642 80),Z5188,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u104 (R u80 Z2479 80) 104),Z5515,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,⟨Z3261,Z5926,Z3261,Z3261⟩⟩,⟨⟨(R u28 Z1003 28),(R (R Z4459 u60 60) u124 124),(R Z7061 u71 71),(R u28 Z1003 28)⟩,⟨Z1847,Z5264,Z1847,Z1847⟩,⟨(R u113 Z2614 113),(R (R Z5595 u60 60) u124 124),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3501,(R Z6090 u70 70),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z266,Z3811,Z6384,Z266⟩,⟨(R u93 Z1281 93),Z4717,Z7748,(R u93 Z1281 93)⟩,⟨Z2180,Z5378,Z2180,Z2180⟩,⟨Z2820,(R (R Z5714 u60 60) u124 124),Z2820,Z2820⟩⟩,⟨⟨(R Z559 u76 76),Z4183,(R Z6567 u64 64),(R Z559 u76 76)⟩,⟨(R u93 Z1492 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2320 109),Z5452,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3025,(R Z5821 u103 103),Z3025,Z3025⟩⟩,⟨⟨Z920,(R Z4338 u103 103),(R Z6755 u68 68),Z920⟩,⟨Z1733,Z5208,Z1733,Z1733⟩,⟨(R u113 Z2512 113),Z5535,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3317,(R Z5978 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4524 u103 103),(R Z7235 u88 88),(R u93 Z1070 93)⟩,⟨Z1931,(R Z5290 u103 103),Z1931,Z1931⟩,⟨Z2670,Z5618,Z2670,Z2670⟩,⟨Z3591,(R Z6146 u71 71),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R Z6156 u71 71),(R u1 Z5 1)⟩,⟨Z1091,(R (R Z4542 u60 60) u124 124),Z7284,Z1091⟩,⟨(R u104 Z1951 104),Z5297,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2678 u124 124),Z5623,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z314,Z3826,Z6396,Z314⟩,⟨(R u93 Z1299 93),(R (R Z4727 u60 60) u124 124),Z7760,(R u93 Z1299 93)⟩,⟨Z2186,Z5385,Z2186,Z2186⟩,⟨Z2835,(R Z5726 u103 103),Z2835,Z2835⟩⟩,⟨⟨(R u12 Z567 12),Z4196,Z6580,(R u12 Z567 12)⟩,⟨(R u93 Z1497 93),(R Z5130 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),Z5457,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3043,(R Z5827 u103 103),Z3043,Z3043⟩⟩,⟨⟨Z925,Z4350,(R Z6793 u68 68),Z925⟩,⟨Z1749,(R Z5214 u103 103),Z1749,Z1749⟩,⟨(R u113 Z2517 113),Z5541,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3323,(R Z5990 u68 68),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,Z6212,(R u65 Z30 65)⟩,⟨(R (R Z1145 u70 70) u88 88),Z4595,Z7390,(R (R Z1145 u70 70) u88 88)⟩,⟨(R Z2001 u40 40),Z5313,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2745,Z5645,Z2745,Z2745⟩⟩,⟨⟨(R u65 Z441 65),Z3873,Z6436,(R u65 Z441 65)⟩,⟨(R Z1356 u92 92),Z5073,Z7819,(R Z1356 u92 92)⟩,⟨Z2219,(R (R Z5405 u60 60) u124 124),Z2219,Z2219⟩,⟨(R u104 Z2869 104),(R (R Z5751 u60 60) u124 124),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4235,Z6638,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),Z5151,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2385 45),(R Z5481 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3158,(R (R Z5847 u60 60) u124 124),Z3158,Z3158⟩⟩,⟨⟨Z969,Z4384,(R Z6842 u68 68),Z969⟩,⟨Z1787,Z5231,Z1787,Z1787⟩,⟨(R u113 Z2549 113),(R Z5565 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3373,(R Z6022 u68 68),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,Z6254,(R u65 Z70 65)⟩,⟨Z1187,(R (R (R Z4639 u60 60) u103 103) u124 124),(R (R Z7577 u64 64) u88 88),Z1187⟩,⟨(R u109 Z2115 109),Z5330,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2773,Z5668,Z2773,Z2773⟩⟩,⟨⟨Z502,Z3950,(R Z6476 u88 88),Z502⟩,⟨(R Z1410 u92 92),Z5090,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2241,(R Z5423 u103 103),Z2241,Z2241⟩,⟨(R u113 Z2934 113),Z5785,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z750,Z4278,Z6668,Z750⟩,⟨(R u93 Z1581 93),Z5173,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u46 46),Z5501,(R (R (R Z2457 u16 16) u40 40) u46 46),(R (R (R Z2457 u16 16) u40 40) u46 46)⟩,⟨Z3229,(R (R Z5867 u60 60) u124 124),Z3229,Z3229⟩⟩,⟨⟨Z992,Z4433,(R (R Z6877 u64 64) u68 68),Z992⟩,⟨Z1826,Z5248,Z1826,Z1826⟩,⟨(R u49 Z2587 49),(R (R Z5584 u60 60) u124 124),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3463,(R Z6062 u70 70),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R Z6354 u88 88),(R u65 Z129 65)⟩,⟨Z1219,Z4693,(R Z7669 u88 88),Z1219⟩,⟨Z2165,Z5353,Z2165,Z2165⟩,⟨Z2796,(R (R Z5695 u60 60) u124 124),Z2796,Z2796⟩⟩,⟨⟨(R u12 Z522 12),(R Z4159 u103 103),Z6548,(R u12 Z522 12)⟩,⟨(R u29 Z1475 29),Z5109,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z5439,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z2996 u124 124),Z5809,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4314,Z6696,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5193,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2494 49),Z5520,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3298,(R Z5950 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z1008,(R Z4481 u103 103),(R (R (R Z7117 u64 64) u71 71) u88 88),Z1008⟩,⟨(R u104 Z1856 104),(R (R Z5274 u60 60) u124 124),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2644,Z5602,Z2644,Z2644⟩,⟨Z3536,(R Z6102 u71 71),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3619,Z6178,(R u1 Z14 1)⟩,⟨Z1111,Z4552,(R Z7320 u88 88),Z1111⟩,⟨(R u104 Z1962 104),Z5301,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u49 Z2687 49),(R Z5628 u103 103),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z319,Z3842,(R Z6404 u88 88),Z319⟩,⟨Z1317,Z5058,(R Z7768 u64 64),Z1317⟩,⟨Z2191,(R Z5390 u103 103),Z2191,Z2191⟩,⟨(R Z2839 u103 103),(R Z5731 u103 103),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u12 Z574 12),Z4207,Z6588,(R u12 Z574 12)⟩,⟨(R u29 Z1502 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),(R (R Z5461 u60 60) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3047 u124 124),(R Z5831 u103 103),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z931,(R (R Z4359 u60 60) u124 124),(R (R Z6805 u64 64) u68 68),Z931⟩,⟨Z1757,(R (R Z5219 u60 60) u124 124),Z1757,Z1757⟩,⟨(R u113 Z2521 113),Z5545,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3331,(R Z5996 u68 68),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z35,Z3675,Z6220,Z35⟩,⟨Z1151,Z4604,(R Z7505 u88 88),Z1151⟩,⟨(R u104 (R u72 Z2071 72) 104),Z5317,(R u104 (R u72 Z2071 72) 104),(R u104 (R u72 Z2071 72) 104)⟩,⟨Z2751,Z5649,Z2751,Z2751⟩⟩,⟨⟨Z459,Z3877,Z6444,Z459⟩,⟨Z1360,Z5077,(R Z7826 u64 64),Z1360⟩,⟨Z2223,Z5410,Z2223,Z2223⟩,⟨Z2877,(R Z5764 u103 103),Z2877,Z2877⟩⟩,⟨⟨Z671,(R (R Z4244 u60 60) u124 124),Z6648,Z671⟩,⟨(R u93 Z1536 93),Z5160,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z5851 u60 60) u124 124),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z979,Z4396,(R Z6849 u68 68),Z979⟩,⟨Z1799,Z5235,Z1799,Z1799⟩,⟨(R u113 Z2553 113),Z5571,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3385,(R (R Z6030 u70 70) u71 71),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3737,Z6268,(R u1 Z89 1)⟩,⟨(R (R Z1197 u71 71) u88 88),(R Z4648 u103 103),(R Z7617 u64 64),(R (R Z1197 u71 71) u88 88)⟩,⟨(R u109 Z2128 109),Z5334,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2777,(R (R Z5677 u60 60) u124 124),Z2777,Z2777⟩⟩,⟨⟨(R Z506 u76 76),Z4125,(R Z6484 u88 88),(R Z506 u76 76)⟩,⟨(R u28 Z1418 28),Z5096,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u12 Z2249 12),Z5427,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2967 u60 60),(R Z5792 u103 103),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4296,Z6676,(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1592 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2468 80),Z5505,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3242,Z5871,Z3242,Z3242⟩⟩,⟨⟨Z996,(R Z4440 u103 103),(R (R Z7000 u64 64) u70 70),Z996⟩,⟨Z1833,Z5253,Z1833,Z1833⟩,⟨(R u49 Z2591 49),Z5588,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3488,(R Z6076 u70 70),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3774,Z6366,(R Z164 u8 8)⟩,⟨(R Z1225 u8 8),(R (R Z4700 u60 60) u124 124),(R (R Z7681 u64 64) u88 88),(R Z1225 u8 8)⟩,⟨Z2172,Z5367,Z2172,Z2172⟩,⟨Z2804,Z5700,Z2804,Z2804⟩⟩,⟨⟨Z550,Z4168,Z6556,Z550⟩,⟨(R u93 Z1485 93),Z5113,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),Z5443,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3011,Z5813,Z3011,Z3011⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4320,(R Z6706 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5200 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),Z5528,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3305,(R (R Z5960 u68 68) u71 71),Z3305,Z3305⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z4502 u60 60) u124 124),(R Z7154 u71 71),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1871,(R (R Z5282 u60 60) u124 124),Z1871,Z1871⟩,⟨Z2651,Z5606,Z2651,Z2651⟩,⟨Z3547,(R Z6120 u71 71),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,Z6193,(R u65 Z21 65)⟩,⟨Z1119,Z4573,(R Z7339 u88 88),Z1119⟩,⟨Z1989,Z5305,Z1989,Z1989⟩,⟨(R u113 Z2714 113),Z5633,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3850,Z6416,(R Z323 u8 8)⟩,⟨Z1327,Z5064,Z7782,Z1327⟩,⟨Z2205,(R (R (R Z5394 u60 60) u103 103) u124 124),Z2205,Z2205⟩,⟨Z2847,Z5739,Z2847,Z2847⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4213,Z6596,(R u28 (R u12 Z581 12) 28)⟩,⟨(R u29 Z1507 29),Z5139,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2362 109),Z5467,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3051,(R (R (R Z5835 u60 60) u103 103) u124 124),Z3051,Z3051⟩⟩,⟨⟨Z936,Z4369,(R (R Z6817 u64 64) u68 68),Z936⟩,⟨Z1761,Z5223,Z1761,Z1761⟩,⟨(R u49 Z2525 49),Z5550,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3339,(R Z6006 u68 68),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,(R Z6232 u64 64),(R u1 Z39 1)⟩,⟨Z1156,Z4616,(R Z7530 u64 64),Z1156⟩,⟨(R u104 (R u72 Z2076 72) 104),Z5321,(R u104 (R u72 Z2076 72) 104),(R u104 (R u72 Z2076 72) 104)⟩,⟨Z2756,Z5654,Z2756,Z2756⟩⟩,⟨⟨(R u12 Z471 12),Z3881,(R Z6456 u88 88),(R u12 Z471 12)⟩,⟨Z1376,Z5082,(R Z7836 u64 64),Z1376⟩,⟨Z2231,Z5414,Z2231,Z2231⟩,⟨(R Z2888 u88 88),(R (R Z5771 u60 60) u124 124),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u80 Z709 80),Z4255,(R Z6652 u64 64),(R u80 Z709 80)⟩,⟨(R u29 Z1556 29),Z5164,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),Z5490,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3198,Z5858,Z3198,Z3198⟩⟩,⟨⟨Z983,(R (R Z4409 u60 60) u124 124),(R Z6863 u68 68),Z983⟩,⟨(R Z1813 u103 103),Z5240,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),Z5575,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3451,(R Z6038 u70 70),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3756,Z6276,(R u1 Z99 1)⟩,⟨Z1203,(R (R Z4664 u60 60) u124 124),(R Z7645 u88 88),Z1203⟩,⟨Z2150,Z5338,Z2150,Z2150⟩,⟨Z2781,(R (R (R Z5684 u60 60) u103 103) u124 124),Z2781,Z2781⟩⟩,⟨⟨Z510,Z4136,(R (R Z6492 u64 64) u88 88),Z510⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5100,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u12 Z2257 12),Z5431,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2982,Z5797,Z2982,Z2982⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4302 u60 60) u124 124),Z6682,(R u80 (R u72 Z812 72) 80)⟩,⟨Z1604,(R (R Z5184 u60 60) u124 124),Z1604,Z1604⟩,⟨(R u80 Z2474 80),Z5511,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3258,Z5886,Z3258,Z3258⟩⟩,⟨⟨(R u28 Z1000 28),Z4452,(R Z7049 u71 71),(R u28 Z1000 28)⟩,⟨(R Z1844 u40 40),(R Z5260 u103 103),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2605 113),Z5592,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3496,(R Z6084 u70 70),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3797,Z6378,(R (R Z244 u70 70) u71 71)⟩,⟨(R u29 Z1255 29),(R (R Z4712 u60 60) u124 124),Z7736,(R u29 Z1255 29)⟩,⟨Z2177,Z5375,Z2177,Z2177⟩,⟨Z2815,(R (R Z5706 u60 60) u124 124),Z2815,Z2815⟩⟩,⟨⟨Z556,(R (R Z4178 u60 60) u124 124),Z6564,Z556⟩,⟨(R u93 Z1489 93),Z5118,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),Z5449,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3018,(R Z5818 u103 103),Z3018,Z3018⟩⟩,⟨⟨Z904,Z4334,(R (R Z6738 u68 68) u71 71),Z904⟩,⟨Z1723,(R (R Z5205 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u113 Z2509 113),Z5532,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3314,(R Z5968 u68 68),Z3314,Z3314⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z4512,Z7181,(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨(R u109 Z1906 109),(R Z5287 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2661,(R (R Z5614 u60 60) u124 124),Z2661,Z2661⟩,⟨Z3561,(R Z6132 u71 71),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,Z6200,(R u65 Z25 65)⟩,⟨Z1139,Z4584,Z7365,Z1139⟩,⟨Z1996,Z5309,Z1996,Z1996⟩,⟨Z2731,Z5641,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z421 1),Z3856,Z6428,(R u1 Z421 1)⟩,⟨Z1350,Z5069,Z7789,Z1350⟩,⟨Z2212,(R (R Z5400 u60 60) u124 124),Z2212,Z2212⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z5744 u60 60) u124 124),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4224 u103 103),Z6630,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1527 93),Z5144,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2381,Z5476,Z2381,Z2381⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z5840 u60 60) u124 124),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z960,Z4380,(R (R Z6823 u68 68) u88 88),Z960⟩,⟨Z1770,(R Z5227 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2529 49),(R Z5561 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3353,(R Z6014 u68 68),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3706,Z6244,(R u1 Z43 1)⟩,⟨Z1165,(R Z4625 u103 103),Z7559,Z1165⟩,⟨(R u45 Z2090 45),Z5325,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2768,Z5659,Z2768,Z2768⟩⟩,⟨⟨Z478,Z3885,(R Z6468 u88 88),Z478⟩,⟨Z1406,Z5086,Z7846,Z1406⟩,⟨Z2237,Z5419,Z2237,Z2237⟩,⟨(R u49 Z2907 49),Z5778,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z724,Z4260,Z6660,Z724⟩,⟨(R u29 Z1567 29),(R Z5168 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2424 109),(R (R Z5496 u60 60) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3208,(R (R Z5863 u60 60) u124 124),Z3208,Z3208⟩⟩,⟨⟨Z988,Z4420,(R Z6870 u68 68),Z988⟩,⟨Z1818,(R (R Z5244 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2577 49),Z5579,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3456,(R Z6050 u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,Z6288,(R u1 Z103 1)⟩,⟨Z1210,(R (R Z4683 u60 60) u124 124),(R Z7654 u88 88),Z1210⟩,⟨(R Z2157 u46 46),Z5347,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2785,(R (R Z5690 u60 60) u124 124),Z2785,Z2785⟩⟩,⟨⟨(R u12 Z515 12),Z4148,Z6541,(R u12 Z515 12)⟩,⟨(R u29 Z1470 29),Z5104,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2279,(R Z5435 u103 103),Z2279,Z2279⟩,⟨Z2992,Z5803,Z2992,Z2992⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4308,(R Z6688 u64 64),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u80 Z1648 80),Z5189,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u80 Z2480 80),Z5516,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3263,Z5930,Z3263,Z3263⟩⟩,⟨⟨(R u28 Z1004 28),(R (R Z4460 u60 60) u124 124),(R Z7064 u71 71),(R u28 Z1004 28)⟩,⟨(R u104 Z1849 104),(R (R Z5265 u60 60) u124 124),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2615 113),Z5596,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3505,(R Z6092 u70 70),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z267,Z3813,Z6386,Z267⟩,⟨(R u93 Z1286 93),Z4720,Z7749,(R u93 Z1286 93)⟩,⟨Z2182,(R (R Z5379 u60 60) u124 124),Z2182,Z2182⟩,⟨Z2822,Z5719,Z2822,Z2822⟩⟩,⟨⟨(R Z560 u76 76),Z4184,(R Z6568 u64 64),(R Z560 u76 76)⟩,⟨(R u93 Z1493 93),Z5125,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),Z5453,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3037,(R Z5822 u103 103),Z3037,Z3037⟩⟩,⟨⟨Z921,(R Z4340 u103 103),(R Z6757 u68 68),Z921⟩,⟨Z1734,Z5209,Z1734,Z1734⟩,⟨(R u113 Z2513 113),Z5536,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3318,(R Z5980 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u93 Z1076 93),Z4528,(R (R Z7237 u64 64) u88 88),(R u93 Z1076 93)⟩,⟨Z1934,(R Z5291 u103 103),Z1934,Z1934⟩,⟨Z2673,Z5619,Z2673,Z2673⟩,⟨Z3593,(R Z6148 u71 71),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R Z6158 u71 71),(R u1 Z6 1)⟩,⟨Z1095,(R (R Z4543 u60 60) u124 124),Z7285,Z1095⟩,⟨(R u104 Z1953 104),Z5298,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2679 u124 124),Z5624,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z315,Z3827,(R Z6398 u64 64),Z315⟩,⟨Z1304,(R (R Z4728 u60 60) u124 124),Z7761,Z1304⟩,⟨Z2187,(R (R Z5387 u60 60) u124 124),Z2187,Z2187⟩,⟨(R Z2836 u103 103),(R Z5728 u103 103),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4200,Z6582,(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1498 93),Z5131,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2326 109),Z5458,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3044,(R Z5828 u103 103),Z3044,Z3044⟩⟩,⟨⟨Z926,Z4352,(R (R Z6794 u68 68) u88 88),Z926⟩,⟨Z1753,Z5216,Z1753,Z1753⟩,⟨(R u113 Z2518 113),Z5542,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3325,(R Z5992 u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,Z6214,(R u65 Z31 65)⟩,⟨(R Z1146 u70 70),Z4596,(R Z7394 u64 64),(R Z1146 u70 70)⟩,⟨(R Z2002 u40 40),Z5314,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2748,Z5646,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z446 65),Z3874,Z6438,(R u65 Z446 65)⟩,⟨(R Z1357 u92 92),Z5074,(R Z7822 u64 64),(R Z1357 u92 92)⟩,⟨Z2220,Z5406,Z2220,Z2220⟩,⟨Z2871,Z5752,Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4236,Z6640,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1533 93),Z5153,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2386 45),(R Z5482 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3176,Z5848,Z3176,Z3176⟩⟩,⟨⟨Z970,Z4388,(R Z6843 u68 68),Z970⟩,⟨Z1788,(R (R Z5232 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u113 Z2550 113),Z5566,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3375,(R Z6024 u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3724,Z6256,(R u65 Z71 65)⟩,⟨Z1192,(R (R (R Z4640 u60 60) u103 103) u124 124),Z7599,Z1192⟩,⟨(R u109 Z2116 109),Z5331,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2774,(R (R Z5669 u60 60) u124 124),Z2774,Z2774⟩⟩,⟨⟨Z503,Z3958,(R Z6478 u88 88),Z503⟩,⟨(R Z1411 u92 92),Z5091,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2242,Z5424,Z2242,Z2242⟩,⟨Z2942,(R (R Z5786 u60 60) u124 124),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z757 80),Z4280,(R Z6670 u64 64),(R u80 Z757 80)⟩,⟨(R u93 Z1583 93),Z5174,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z5502,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨(R Z3232 u64 64),Z5868,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z993,Z4435,(R Z6925 u70 70),Z993⟩,⟨Z1827,(R Z5250 u103 103),Z1827,Z1827⟩,⟨(R u49 Z2588 49),(R (R Z5585 u60 60) u124 124),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3464,(R Z6066 u70 70),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R Z6356 u88 88),(R u65 Z130 65)⟩,⟨(R Z1222 u8 8),Z4694,(R (R Z7672 u64 64) u88 88),(R Z1222 u8 8)⟩,⟨Z2166,(R (R Z5360 u60 60) u124 124),Z2166,Z2166⟩,⟨Z2797,Z5696,Z2797,Z2797⟩⟩,⟨⟨Z524,(R Z4160 u103 103),Z6550,Z524⟩,⟨(R u29 Z1476 29),Z5110,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2302 45),(R (R Z5440 u60 60) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2997,Z5810,Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4315,(R Z6698 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5194,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2497 49),Z5522,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3299,(R (R Z5954 u68 68) u70 70),Z3299,Z3299⟩⟩,⟨⟨(R u28 Z1009 28),(R Z4484 u103 103),(R Z7132 u71 71),(R u28 Z1009 28)⟩,⟨Z1858,Z5276,Z1858,Z1858⟩,⟨Z2647,Z5603,Z2647,Z2647⟩,⟨Z3542,(R Z6106 u71 71),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z6180,(R u1 Z18 1)⟩,⟨Z1114,Z4556,Z7328,Z1114⟩,⟨(R u104 Z1964 104),Z5302,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u49 Z2693 49),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z320,Z3843,Z6410,Z320⟩,⟨(R u28 Z1321 28),Z5059,Z7776,(R u28 Z1321 28)⟩,⟨Z2197,(R Z5391 u103 103),Z2197,Z2197⟩,⟨Z2840,Z5734,Z2840,Z2840⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4208,Z6590,(R u28 (R u12 Z575 12) 28)⟩,⟨(R u29 Z1503 29),Z5136,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2359 109),Z5462,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3048 u124 124),(R (R (R Z5832 u60 60) u103 103) u124 124),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z932,(R (R Z4360 u60 60) u124 124),(R (R Z6806 u68 68) u88 88),Z932⟩,⟨Z1758,Z5220,Z1758,Z1758⟩,⟨Z2522,Z5546,Z2522,Z2522⟩,⟨Z3333,(R Z6001 u68 68),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3677,Z6222,(R u1 Z36 1)⟩,⟨Z1152,Z4608,(R Z7506 u88 88),Z1152⟩,⟨(R u104 (R u72 Z2072 72) 104),Z5318,(R u104 (R u72 Z2072 72) 104),(R u104 (R u72 Z2072 72) 104)⟩,⟨Z2752,(R (R Z5650 u60 60) u124 124),Z2752,Z2752⟩⟩,⟨⟨(R u12 Z460 12),Z3878,(R Z6446 u64 64),(R u12 Z460 12)⟩,⟨(R u28 Z1368 28),Z5078,(R Z7829 u64 64),(R u28 Z1368 28)⟩,⟨Z2224,Z5411,Z2224,Z2224⟩,⟨(R u104 Z2878 104),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4248,(R Z6649 u64 64),(R (R Z693 u16 16) u46 46)⟩,⟨Z1553,Z5161,Z1553,Z1553⟩,⟨(R u45 Z2396 45),(R Z5486 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3183 u46 46),Z5852,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z980,Z4400,(R Z6850 u68 68),Z980⟩,⟨Z1800,Z5236,Z1800,Z1800⟩,⟨(R u113 Z2554 113),Z5572,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3388,(R (R Z6032 u70 70) u71 71),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3738,Z6270,(R u1 Z90 1)⟩,⟨(R (R Z1198 u71 71) u88 88),Z4659,Z7625,(R (R Z1198 u71 71) u88 88)⟩,⟨Z2133,Z5335,Z2133,Z2133⟩,⟨Z2778,(R Z5680 u103 103),Z2778,Z2778⟩⟩,⟨⟨(R Z507 u76 76),Z4126,(R Z6486 u88 88),(R Z507 u76 76)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5097,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u12 Z2251 12),(R (R Z5428 u60 60) u124 124),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2970 u60 60),(R (R (R Z5793 u60 60) u103 103) u124 124),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 Z806 80),Z4297,Z6678,(R u80 Z806 80)⟩,⟨(R u93 Z1593 93),Z5181,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u104 Z2469 104),(R (R Z5506 u60 60) u124 124),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3243,(R (R Z5872 u60 60) u124 124),Z3243,Z3243⟩⟩,⟨⟨(R u28 Z997 28),Z4443,(R (R Z7021 u64 64) u70 70),(R u28 Z997 28)⟩,⟨Z1834,Z5254,Z1834,Z1834⟩,⟨(R u113 Z2602 113),Z5589,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3489,(R Z6078 u70 70),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3793,Z6368,(R u1 Z195 1)⟩,⟨(R Z1226 u8 8),Z4708,(R (R Z7684 u64 64) u88 88),(R Z1226 u8 8)⟩,⟨Z2174,(R (R Z5370 u60 60) u124 124),Z2174,Z2174⟩,⟨Z2805,Z5701,Z2805,Z2805⟩⟩,⟨⟨Z551,Z4171,Z6558,Z551⟩,⟨(R u93 Z1486 93),Z5114,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),(R Z5446 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3012,(R (R Z5814 u60 60) u124 124),Z3012,Z3012⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4328,(R Z6708 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5202,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z5529 u60 60) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3311 u124 124),(R Z5962 u68 68),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R (R Z4503 u60 60) u124 124),(R (R Z7157 u64 64) u71 71),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u45 Z1873 45),Z5283,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2652 u60 60),Z5607,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3550,(R (R Z6122 u71 71) u88 88),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,Z6194,(R u65 Z22 65)⟩,⟨Z1120,Z4576,(R (R Z7342 u64 64) u88 88),Z1120⟩,⟨Z1990,Z5306,Z1990,Z1990⟩,⟨(R u113 Z2719 113),Z5638,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z326,Z3852,Z6422,Z326⟩,⟨Z1341,(R Z5065 u103 103),Z7783,Z1341⟩,⟨Z2209,(R Z5395 u103 103),Z2209,Z2209⟩,⟨Z2853,(R (R Z5740 u60 60) u124 124),Z2853,Z2853⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4216,(R Z6598 u64 64),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u29 Z1508 29),(R Z5140 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2363 109),(R (R Z5470 u60 60) u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3105,(R (R (R Z5836 u60 60) u103 103) u124 124),Z3105,Z3105⟩⟩,⟨⟨Z955,Z4372,(R (R Z6819 u68 68) u88 88),Z955⟩,⟨Z1762,Z5224,Z1762,Z1762⟩,⟨(R u49 Z2526 49),(R (R Z5556 u60 60) u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3340,(R Z6008 u68 68),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3697,Z6238,(R u1 Z40 1)⟩,⟨Z1158,Z4620,Z7534,Z1158⟩,⟨(R u104 (R Z2077 u103 103) 104),Z5322,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨Z2757,(R Z5655 u103 103),Z2757,Z2757⟩⟩,⟨⟨(R u12 Z472 12),Z3882,(R Z6458 u88 88),(R u12 Z472 12)⟩,⟨Z1380,Z5083,(R Z7839 u64 64),Z1380⟩,⟨Z2232,(R (R Z5415 u60 60) u124 124),Z2232,Z2232⟩,⟨Z2893,Z5775,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z710 80),Z4256,Z6654,(R u80 Z710 80)⟩,⟨(R u29 Z1557 29),(R Z5165 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2411 109),(R (R Z5491 u60 60) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3205,Z5859,Z3205,Z3205⟩⟩,⟨⟨Z984,(R (R Z4411 u60 60) u124 124),(R Z6864 u68 68),Z984⟩,⟨(R Z1814 u103 103),Z5241,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2558 113),Z5576,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3452,(R Z6040 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,Z6278,(R u1 Z100 1)⟩,⟨Z1205,Z4668,(R Z7646 u88 88),Z1205⟩,⟨Z2151,Z5339,Z2151,Z2151⟩,⟨Z2782,(R Z5685 u103 103),Z2782,Z2782⟩⟩,⟨⟨(R Z511 u76 76),Z4137,Z6533,(R Z511 u76 76)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5101,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u12 Z2260 12),Z5432,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2989,Z5798,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4304 u60 60) u124 124),Z6683,(R u80 Z813 80)⟩,⟨Z1606,Z5186,Z1606,Z1606⟩,⟨(R u104 (R u80 Z2476 80) 104),Z5512,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨Z3259,Z5890,Z3259,Z3259⟩⟩,⟨⟨Z1001,Z4455,(R Z7055 u71 71),Z1001⟩,⟨(R u104 Z1845 104),Z5261,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2612 113),Z5593,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3498,(R Z6086 u70 70),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z256,Z3799,Z6380,Z256⟩,⟨(R u29 Z1266 29),Z4713,Z7737,(R u29 Z1266 29)⟩,⟨Z2178,Z5376,Z2178,Z2178⟩,⟨Z2817,(R Z5709 u103 103),Z2817,Z2817⟩⟩,⟨⟨Z557,(R (R Z4179 u60 60) u124 124),(R Z6565 u64 64),Z557⟩,⟨(R u93 Z1490 93),(R Z5119 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),Z5450,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3021 u60 60),(R Z5819 u103 103),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z906,Z4336,(R (R Z6744 u68 68) u71 71),Z906⟩,⟨Z1729,Z5206,Z1729,Z1729⟩,⟨(R u113 Z2510 113),Z5533,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3315 u124 124),(R Z5974 u68 68),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z1042,Z4516,(R Z7187 u64 64),Z1042⟩,⟨(R Z1920 u103 103),(R Z5288 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2664,Z5616,Z2664,Z2664⟩,⟨Z3575,(R Z6134 u71 71),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,Z6206,(R u65 Z26 65)⟩,⟨(R (R Z1142 u70 70) u88 88),Z4588,Z7378,(R (R Z1142 u70 70) u88 88)⟩,⟨(R Z1998 u40 40),(R (R Z5310 u60 60) u124 124),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2734,Z5642,Z2734,Z2734⟩⟩,⟨⟨Z429,Z3861,Z6430,Z429⟩,⟨Z1353,(R (R Z5070 u60 60) u124 124),(R Z7790 u64 64),Z1353⟩,⟨Z2214,Z5401,Z2214,Z2214⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z5747 u60 60) u124 124),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4227,Z6632,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1528 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2382,Z5477,Z2382,Z2382⟩,⟨(R u109 (R u93 Z3147 93) 109),Z5841,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z962,Z4381,(R (R (R Z6828 u64 64) u68 68) u88 88),Z962⟩,⟨Z1772,Z5228,Z1772,Z1772⟩,⟨(R u49 Z2530 49),(R Z5562 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3357,(R Z6016 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R Z6246 u88 88),(R u1 Z44 1)⟩,⟨Z1167,(R Z4628 u103 103),(R Z7560 u64 64),Z1167⟩,⟨(R u45 Z2095 45),Z5326,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2769,(R (R Z5660 u60 60) u124 124),Z2769,Z2769⟩⟩,⟨⟨Z491,Z3886,(R Z6470 u88 88),Z491⟩,⟨(R Z1407 u92 92),Z5087,(R Z7847 u64 64),(R Z1407 u92 92)⟩,⟨Z2238,Z5420,Z2238,Z2238⟩,⟨(R u113 Z2921 113),(R (R Z5780 u60 60) u124 124),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4265,Z6662,(R Z746 u16 16)⟩,⟨(R u29 Z1568 29),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2433 u103 103),Z5497,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3209,Z5864,Z3209,Z3209⟩⟩,⟨⟨Z989,Z4425,(R (R Z6873 u64 64) u68 68),Z989⟩,⟨Z1820,Z5245,Z1820,Z1820⟩,⟨(R u49 Z2578 49),Z5580,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3458,(R Z6052 u70 70),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R Z6290 u64 64),(R u1 Z104 1)⟩,⟨Z1212,(R (R Z4684 u60 60) u124 124),(R (R Z7659 u64 64) u88 88),Z1212⟩,⟨(R Z2158 u46 46),(R (R Z5349 u60 60) u124 124),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2786,Z5691,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z517 12),Z4152,Z6542,(R u12 Z517 12)⟩,⟨(R u29 Z1471 29),Z5105,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2290 u76 76),Z5436,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z2993 u124 124),(R (R Z5804 u60 60) u124 124),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4309,Z6690,(R u80 (R Z826 u76 76) 80)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5190 u60 60) u124 124),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u104 (R u80 Z2481 80) 104),Z5517,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨Z3292,Z5934,Z3292,Z3292⟩⟩,⟨⟨Z1005,Z4468,(R Z7100 u71 71),Z1005⟩,⟨(R u104 Z1850 104),Z5266,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2616 113),Z5597,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3506,(R Z6094 u70 70),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z3816,Z6388,(R Z268 u8 8)⟩,⟨(R u93 Z1287 93),(R (R Z4722 u60 60) u124 124),(R Z7753 u64 64),(R u93 Z1287 93)⟩,⟨Z2183,Z5380,Z2183,Z2183⟩,⟨Z2828,(R (R Z5722 u60 60) u124 124),Z2828,Z2828⟩⟩,⟨⟨(R Z561 u76 76),Z4187,Z6574,(R Z561 u76 76)⟩,⟨(R u93 Z1494 93),Z5126,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),Z5454,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3038,(R Z5824 u103 103),Z3038,Z3038⟩⟩,⟨⟨Z922,Z4344,(R (R Z6763 u64 64) u68 68),Z922⟩,⟨Z1735,Z5210,Z1735,Z1735⟩,⟨(R u113 Z2514 113),Z5538,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3319,(R (R Z5982 u68 68) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u93 Z1077 93),Z4529,Z7275,(R u93 Z1077 93)⟩,⟨Z1943,Z5294,Z1943,Z1943⟩,⟨(R Z2675 u124 124),Z5620,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3595,(R Z6150 u71 71),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3617,(R Z6160 u71 71),(R u1 Z8 1)⟩,⟨Z1107,(R (R Z4544 u60 60) u124 124),(R Z7286 u64 64),Z1107⟩,⟨Z1956,Z5299,Z1956,Z1956⟩,⟨(R Z2680 u124 124),(R Z5626 u103 103),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z317,Z3829,(R Z6400 u64 64),Z317⟩,⟨Z1307,Z4732,(R Z7762 u64 64),Z1307⟩,⟨Z2188,Z5388,Z2188,Z2188⟩,⟨(R Z2837 u103 103),(R (R (R Z5729 u60 60) u103 103) u124 124),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u12 Z569 12),Z4203,Z6584,(R u12 Z569 12)⟩,⟨(R u93 Z1499 93),Z5132,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2328 109),Z5459,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3045,(R (R (R Z5829 u60 60) u103 103) u124 124),Z3045,Z3045⟩⟩,⟨⟨Z927,Z4356,(R Z6800 u68 68),Z927⟩,⟨Z1755,Z5217,Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R Z5543 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3327,(R Z5993 u68 68),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,Z6216,(R u65 Z32 65)⟩,⟨(R (R Z1147 u70 70) u88 88),Z4600,(R Z7502 u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u104 Z2068 104),Z5315,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2749,(R (R Z5647 u60 60) u124 124),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z447 65),Z3875,Z6440,(R u65 Z447 65)⟩,⟨Z1358,Z5075,Z7823,Z1358⟩,⟨Z2221,Z5408,Z2221,Z2221⟩,⟨(R u104 Z2872 104),Z5756,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4240,Z6644,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2393 45),(R Z5483 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R (R Z3179 u46 46) u64 64),Z5849,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z971,(R Z4392 u103 103),(R Z6844 u68 68),Z971⟩,⟨Z1789,Z5233,Z1789,Z1789⟩,⟨(R u113 Z2551 113),Z5567,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3382,(R (R Z6026 u64 64) u68 68),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3733,Z6258,(R (R Z87 u68 68) u70 70)⟩,⟨(R (R Z1195 u71 71) u88 88),(R Z4644 u103 103),Z7614,(R (R Z1195 u71 71) u88 88)⟩,⟨(R u109 Z2121 109),(R Z5332 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2775,Z5671,Z2775,Z2775⟩⟩,⟨⟨Z504,Z4123,(R Z6480 u88 88),Z504⟩,⟨Z1412,Z5093,Z1412,Z1412⟩,⟨Z2243,Z5425,Z2243,Z2243⟩,⟨Z2946,(R (R Z5787 u60 60) u124 124),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z760 80),(R Z4284 u103 103),(R Z6672 u64 64),(R u80 Z760 80)⟩,⟨(R u93 Z1590 93),Z5178,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R Z5503 u60 60) u124 124),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩,⟨(R Z3234 u64 64),(R (R Z5869 u60 60) u124 124),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u28 Z994 28),Z4436,(R (R Z6977 u70 70) u88 88),(R u28 Z994 28)⟩,⟨Z1828,Z5251,Z1828,Z1828⟩,⟨(R u49 Z2589 49),Z5586,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3465,(R Z6068 u70 70),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3771,Z6362,(R (R Z139 u68 68) u71 71)⟩,⟨Z1223,Z4696,(R (R Z7677 u64 64) u88 88),Z1223⟩,⟨Z2170,Z5361,Z2170,Z2170⟩,⟨Z2801,Z5697,Z2801,Z2801⟩⟩,⟨⟨Z525,Z4163,Z6552,Z525⟩,⟨(R u29 Z1483 29),Z5111,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2303 45),Z5441,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2998 u124 124),(R (R Z5811 u60 60) u124 124),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4316,(R Z6700 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5196,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2498 49),Z5526,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3300,(R (R Z5956 u68 68) u70 70),Z3300,Z3300⟩⟩,⟨⟨Z1019,Z4492,(R (R Z7136 u64 64) u71 71),Z1019⟩,⟨(R u104 Z1861 104),Z5279,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2649 u60 60),Z5604,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3545,(R Z6114 u71 71),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,Z6182,(R u65 Z19 65)⟩,⟨Z1117,Z4564,(R Z7336 u88 88),Z1117⟩,⟨Z1967,Z5303,Z1967,Z1967⟩,⟨(R u113 Z2708 113),(R Z5630 u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3845,Z6412,(R Z321 u8 8)⟩,⟨(R u28 Z1322 28),Z5060,Z7777,(R u28 Z1322 28)⟩,⟨Z2198,(R Z5392 u103 103),Z2198,Z2198⟩,⟨Z2841,(R (R Z5735 u60 60) u124 124),Z2841,Z2841⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4211,Z6592,(R u28 (R u12 Z579 12) 28)⟩,⟨(R u29 Z1504 29),Z5137,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2360 109),Z5464,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3049 u124 124),(R Z5833 u103 103),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z933,Z4364,(R Z6808 u68 68),Z933⟩,⟨Z1759,Z5221,Z1759,Z1759⟩,⟨(R u49 Z2523 49),Z5547,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3335,(R Z6002 u68 68),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,Z6224,(R u1 Z37 1)⟩,⟨Z1154,(R (R Z4611 u60 60) u124 124),(R (R Z7511 u64 64) u88 88),Z1154⟩,⟨(R u104 (R u72 Z2074 72) 104),(R Z5319 u103 103),(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,⟨Z2753,(R (R Z5651 u60 60) u124 124),Z2753,Z2753⟩⟩,⟨⟨Z465,Z3879,(R Z6448 u64 64),Z465⟩,⟨(R u28 Z1369 28),Z5079,(R Z7832 u64 64),(R u28 Z1369 28)⟩,⟨Z2225,(R (R Z5412 u60 60) u124 124),Z2225,Z2225⟩,⟨(R u104 Z2880 104),Z5768,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4252,(R Z6650 u64 64),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1554 29),(R (R Z5162 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2397 45),(R Z5487 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3195,(R (R Z5854 u60 60) u124 124),Z3195,Z3195⟩⟩,⟨⟨Z981,Z4404,(R Z6851 u68 68),Z981⟩,⟨Z1811,Z5238,Z1811,Z1811⟩,⟨(R u113 Z2555 113),Z5573,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3405,(R Z6034 u70 70),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,Z6272,(R u1 Z91 1)⟩,⟨(R (R Z1199 u71 71) u88 88),Z4660,(R Z7629 u64 64),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2136,Z5336,Z2136,Z2136⟩,⟨Z2779,(R Z5682 u103 103),Z2779,Z2779⟩⟩,⟨⟨(R Z508 u76 76),Z4132,(R Z6488 u88 88),(R Z508 u76 76)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5098,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨Z2253,Z5429,Z2253,Z2253⟩,⟨Z2978,(R Z5794 u103 103),Z2978,Z2978⟩⟩,⟨⟨(R u80 Z807 80),Z4300,Z6680,(R u80 Z807 80)⟩,⟨(R u93 Z1594 93),Z5182,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u104 (R u80 Z2470 80) 104),(R (R Z5507 u60 60) u124 124),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨Z3245,(R Z5875 u68 68),Z3245,Z3245⟩⟩,⟨⟨(R u28 Z998 28),Z4444,(R Z7029 u70 70),(R u28 Z998 28)⟩,⟨Z1838,(R (R Z5255 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u113 Z2603 113),(R Z5590 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3491,(R Z6080 u70 70),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3794,Z6374,(R u1 Z201 1)⟩,⟨(R Z1227 u8 8),(R (R Z4709 u60 60) u124 124),Z7734,(R Z1227 u8 8)⟩,⟨Z2175,Z5372,Z2175,Z2175⟩,⟨Z2807,(R (R Z5702 u60 60) u124 124),Z2807,Z2807⟩⟩,⟨⟨Z554,Z4175,Z6560,Z554⟩,⟨(R u93 Z1487 93),Z5115,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),Z5447,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3016,(R (R Z5815 u60 60) u124 124),Z3016,Z3016⟩⟩,⟨⟨Z883,Z4332,(R Z6710 u64 64),Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5203,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z5530,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3312 u124 124),(R Z5964 u68 68),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R (R Z4504 u60 60) u124 124),(R Z7165 u71 71),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1894,Z5284,Z1894,Z1894⟩,⟨(R Z2653 u60 60),(R Z5609 u103 103),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3553,(R (R Z6124 u71 71) u88 88),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,Z6196,(R u65 Z23 65)⟩,⟨Z1121,(R (R Z4577 u60 60) u124 124),Z7357,Z1121⟩,⟨Z1993,(R (R Z5307 u60 60) u124 124),Z1993,Z1993⟩,⟨(R u113 Z2720 113),Z5639,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3854,Z6424,(R u1 Z408 1)⟩,⟨Z1342,Z5067,(R Z7786 u64 64),Z1342⟩,⟨Z2210,(R Z5396 u103 103),Z2210,Z2210⟩,⟨(R (R Z2861 u40 40) u64 64),Z5741,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4219,(R Z6599 u64 64),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1509 29),Z5141,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2364 109),(R Z5473 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z5837 u103 103),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z957,Z4373,(R (R Z6820 u68 68) u88 88),Z957⟩,⟨Z1763,Z5225,Z1763,Z1763⟩,⟨(R u49 Z2527 49),Z5557,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3351,(R Z6010 u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3703,Z6240,(R u1 Z41 1)⟩,⟨Z1160,(R Z4623 u103 103),(R Z7538 u64 64),Z1160⟩,⟨Z2083,Z5323,Z2083,Z2083⟩,⟨Z2762,Z5657,Z2762,Z2762⟩⟩,⟨⟨(R u12 Z475 12),Z3883,(R Z6460 u88 88),(R u12 Z475 12)⟩,⟨Z1386,Z5084,Z7844,Z1386⟩,⟨Z2235,(R (R Z5416 u60 60) u124 124),Z2235,Z2235⟩,⟨(R u49 Z2895 49),(R (R Z5776 u60 60) u124 124),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z713 80),Z4257,Z6656,(R u80 Z713 80)⟩,⟨(R u29 Z1565 29),(R Z5166 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2420 109),Z5493,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3206,(R (R Z5860 u60 60) u124 124),Z3206,Z3206⟩⟩,⟨⟨Z985,(R (R Z4412 u60 60) u124 124),(R (R Z6868 u64 64) u68 68),Z985⟩,⟨Z1815,Z5242,Z1815,Z1815⟩,⟨Z2575,Z5577,Z2575,Z2575⟩,⟨Z3454,(R Z6046 u70 70),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3759,Z6280,(R u1 Z101 1)⟩,⟨Z1206,Z4672,(R (R Z7651 u64 64) u88 88),Z1206⟩,⟨Z2152,Z5340,Z2152,Z2152⟩,⟨Z2783,(R Z5686 u103 103),Z2783,Z2783⟩⟩,⟨⟨Z512,Z4140,Z6534,Z512⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5102,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨Z2269,Z5433,Z2269,Z2269⟩,⟨Z2990,(R (R Z5799 u60 60) u124 124),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4305,Z6684,(R u80 (R u72 Z817 72) 80)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5187 u60 60) u124 124),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u104 Z2478 104),Z5514,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3260,Z5902,Z3260,Z3260⟩⟩,⟨⟨Z1002,(R (R Z4458 u60 60) u124 124),(R (R Z7056 u71 71) u88 88),Z1002⟩,⟨Z1846,Z5262,Z1846,Z1846⟩,⟨(R u113 Z2613 113),Z5594,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3500,(R Z6088 u70 70),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z265,Z3800,Z6382,Z265⟩,⟨Z1278,Z4716,(R Z7740 u64 64),Z1278⟩,⟨Z2179,Z5377,Z2179,Z2179⟩,⟨Z2818,Z5712,Z2818,Z2818⟩⟩,⟨⟨Z558,(R (R Z4180 u60 60) u124 124),(R Z6566 u64 64),Z558⟩,⟨(R u93 Z1491 93),Z5122,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),(R (R Z5451 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3023 u60 60),(R (R (R Z5820 u60 60) u103 103) u124 124),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z907,(R Z4337 u103 103),(R Z6748 u68 68),Z907⟩,⟨Z1730,Z5207,Z1730,Z1730⟩,⟨(R u113 Z2511 113),(R Z5534 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3316 u124 124),(R Z5976 u68 68),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u29 Z1044 29),Z4520,(R Z7203 u88 88),(R u29 Z1044 29)⟩,⟨Z1924,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1924,Z1924⟩,⟨Z2667,(R Z5617 u103 103),Z2667,Z2667⟩,⟨Z3589,(R Z6142 u71 71),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,Z6208,(R u65 Z27 65)⟩,⟨(R Z1143 u88 88),(R Z4591 u103 103),Z7379,(R Z1143 u88 88)⟩,⟨(R Z1999 u40 40),(R (R Z5311 u60 60) u124 124),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2736,Z5643,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z434 65),Z3866,Z6432,(R u65 Z434 65)⟩,⟨(R Z1354 u92 92),Z5071,(R Z7793 u64 64),(R Z1354 u92 92)⟩,⟨Z2217,Z5403,Z2217,Z2217⟩,⟨Z2867,Z5748,Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4231,Z6634,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1530 93),Z5146,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2383 45),(R (R Z5478 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z5844 u60 60) u124 124),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z967,Z4382,(R Z6839 u68 68),Z967⟩,⟨Z1785,Z5229,Z1785,Z1785⟩,⟨(R u49 Z2531 49),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3359,(R Z6018 u68 68),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R Z6248 u88 88),(R u1 Z45 1)⟩,⟨Z1170,(R Z4632 u103 103),(R Z7571 u88 88),Z1170⟩,⟨Z2107,Z5327,Z2107,Z2107⟩,⟨Z2770,Z5661,Z2770,Z2770⟩⟩,⟨⟨Z492,Z3918,(R Z6472 u88 88),Z492⟩,⟨(R Z1408 u92 92),Z5088,(R Z7848 u64 64),(R Z1408 u92 92)⟩,⟨Z2239,Z5421,Z2239,Z2239⟩,⟨(R u113 Z2927 113),(R (R Z5783 u60 60) u124 124),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4273,Z6664,(R Z747 u16 16)⟩,⟨(R u29 Z1569 29),(R Z5170 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2435,Z5498,Z2435,Z2435⟩,⟨Z3211,Z5865,Z3211,Z3211⟩⟩,⟨⟨Z990,Z4428,(R Z6875 u68 68),Z990⟩,⟨Z1821,Z5246,Z1821,Z1821⟩,⟨(R u49 Z2579 49),(R (R Z5581 u60 60) u124 124),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3460,(R (R Z6054 u70 70) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z113,Z3763,(R Z6292 u64 64),Z113⟩,⟨Z1214,Z4688,(R Z7667 u88 88),Z1214⟩,⟨(R Z2159 u46 46),Z5350,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2787,Z5693,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z518 12),Z4155,Z6544,(R u12 Z518 12)⟩,⟨(R u29 Z1472 29),Z5106,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5437,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z2994 u124 124),Z5806,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4312,Z6692,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1659,(R (R Z5191 u60 60) u124 124),Z1659,Z1659⟩,⟨(R u49 Z2490 49),(R (R Z5518 u60 60) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3293,Z5935,Z3293,Z3293⟩⟩,⟨⟨(R u28 Z1006 28),Z4472,(R (R Z7106 u64 64) u71 71),(R u28 Z1006 28)⟩,⟨Z1852,(R Z5269 u103 103),Z1852,Z1852⟩,⟨(R u113 Z2617 113),Z5599,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3528,(R Z6096 u70 70),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),Z3818,Z6390,(R Z269 u8 8)⟩,⟨(R u93 Z1292 93),(R (R Z4723 u60 60) u124 124),Z7754,(R u93 Z1292 93)⟩,⟨Z2184,Z5381,Z2184,Z2184⟩,⟨Z2831,Z5723,Z2831,Z2831⟩⟩,⟨⟨(R Z562 u76 76),Z4188,Z6576,(R Z562 u76 76)⟩,⟨(R u93 Z1495 93),Z5127,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),Z5455,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3041,(R (R (R Z5825 u60 60) u103 103) u124 124),Z3041,Z3041⟩⟩,⟨⟨Z923,Z4348,(R Z6772 u68 68),Z923⟩,⟨Z1736,Z5211,Z1736,Z1736⟩,⟨(R u113 Z2515 113),(R (R Z5539 u60 60) u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3320,(R (R Z5984 u68 68) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u93 Z1082 93),Z4532,(R Z7277 u64 64),(R u93 Z1082 93)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z5295 u60 60) u124 124),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R Z2676 u124 124),Z5621,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3596,(R Z6152 u71 71),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39635 ok39635)
