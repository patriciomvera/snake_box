import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s28211 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375437) (lf 972885277557686320) (lf 90117)) (node (lf 7046897703) (lf 138550143057966) (lf 7046897703) (lf 7046897703)) (node (lf 48933703852041) (lf 882790748511567884) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912794663) (lf 8707601871202370748430) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268778629) (lf 11544059948) (lf 8707908145663846449220) (lf 10268778629)) (node (lf 11216124835161333678124) (lf 7822284265248361283614) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14430150867) (lf 1071946881670430756) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090799) (lf 8560262109091584475156) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 954862087250813074) (lf 1135002774548742190) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362543157) (lf 1135002771931070510) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 7305577260705321746440) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 107756703318048) (lf 16577650871) (lf 16577650871))) (node (node (lf 972878684850651272) (lf 7527046284777389129752) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564847) (lf 7896125303430559924288) (lf 1564847) (lf 1564847)) (node (lf 6376054815) (lf 7969885227341442498568) (lf 6376054815) (lf 6376054815)) (node (lf 3162383) (lf 7969822192339821985828) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3424597) (lf 1044953867785797680) (lf 1597579)) (node (lf 15772000427) (lf 117660629778496) (lf 15772000427) (lf 15772000427)) (node (lf 100344237589254090412032012) (lf 1044920335231418382) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 860233) (lf 8707754993589701623822) (lf 860233) (lf 860233))) (node (node (lf 13758472331) (lf 1597518) (lf 9003056051943247773766) (lf 13758472331)) (node (lf 134702322573477) (lf 8855392005370522796062) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400518164) (lf 114359611818032) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584194665) (lf 7305649325995941199894) (lf 7584194665) (lf 7584194665))) (node (node (lf 87421443301511) (lf 1008913531800387648) (lf 87421443301511) (lf 87421443301511)) (node (lf 105565532881048) (lf 7527136372163099492404) (lf 105565532881048) (lf 105565532881048)) (node (lf 53332287234073) (lf 74770012176392) (lf 53332287234073) (lf 53332287234073)) (node (lf 7852466233) (lf 936856480001851424) (lf 7852466233) (lf 7852466233))) (node (node (lf 999903581552459926) (lf 819738699897421848) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 614467) (lf 8855446067257749012544) (lf 614467) (lf 614467)) (node (lf 123709890961617) (lf 9076861008551869251592) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522847) (lf 7969930278730879074340) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 9002893914660080746552) (lf 13221568645)) (node (lf 846771849111306380) (lf 15033172046) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854107422429315212) (lf 738675561106538518) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930637) (lf 828743699054985236) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 783713206178758790) (lf 878296495940796446) (lf 9076843038133824847960) (lf 783713206178758790)) (node (lf 65424767508503) (lf 9298023798844391161900) (lf 65424767508503) (lf 65424767508503)) (node (lf 8117540287063797563540) (lf 1044942872669356059) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919587536) (lf 8707745990788493377558) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13745439023113) (lf 117660831105102) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466539) (lf 9298113875234985246772) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 9002749773083725561864) (lf 680011) (lf 680011)) (node (lf 16577847487) (lf 1044953867785797664) (lf 16577847487) (lf 16577847487))) (node (node (lf 1466531) (lf 8265105198911463276568) (lf 1466531) (lf 1466531)) (node (lf 1026932878448541828) (lf 1135030259721961550) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925351) (lf 1044912086343614476) (lf 1925351) (lf 1925351)) (node (lf 3522863) (lf 828753594659766310) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764917767) (lf 3219847) (lf 9076861034940148318264) (lf 4764917767)) (node (lf 131403384938639) (lf 8855211861385427648542) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434569) (lf 107760394469408) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057627309) (lf 7231952420594004721684) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7748434236364146507923) (lf 94568939372588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 9298167914032467279916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415315) (lf 1062977065811017832) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664576181) (lf 882795691481792544) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 48932092911641) (lf 94568200896536) (lf 48932092911641) (lf 48932092911641)) (node (lf 1135012671898681516) (lf 8265060179407863906358) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510321741) (lf 1071931485487235080) (lf 6510321741) (lf 6510321741)) (node (lf 3219847) (lf 8560036937906308562980) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120685952352403462) (lf 98967589650476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 85221278351368) (lf 48933166964805) (lf 48933166964805)) (node (lf 6778560549) (lf 8559964868217642598414) (lf 6778560549) (lf 6778560549)) (node (lf 3375425) (lf 8560226090190170095654) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 1098986069003108400) (lf 77978150488493595035746308)) (node (lf 7046832165) (lf 123157382692916) (lf 7046832165) (lf 7046832165)) (node (lf 99135164195684672269221896) (lf 1062934733606715404) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257831) (lf 7969741115451901263886) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 12080144436) (lf 8781713136357328388164) (lf 9597722763)) (node (lf 12148170899) (lf 9298023791147809767454) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 882796796832153638) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 738672804677025814) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 1080962877555081268) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 1008901980485697582) (lf 3825639449) (lf 3825639449)) (node (lf 5973401685) (lf 8707529810309797806088) (lf 5973401685) (lf 5973401685)) (node (lf 7986913369) (lf 127550328537120) (lf 7986913369) (lf 7986913369))) (node (node (lf 1269907) (lf 783709902878392344) (lf 1269907) (lf 1269907)) (node (lf 4362543153) (lf 954868679756595264) (lf 4362543153) (lf 4362543153)) (node (lf 15101321375) (lf 9076689871766028861448) (lf 15101321375) (lf 15101321375)) (node (lf 3293455) (lf 7674728330355460833316) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1089541) (lf 3424599) (lf 1062977062656868400) (lf 1089541)) (node (lf 1417261) (lf 13690830920) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 85222083526676) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638249700) (lf 8707908115977032499214) (lf 15638249700) (lf 15638249700))) (node (node (lf 918828891447050372) (lf 14362894422) (lf 8560262142076933308496) (lf 918828891447050372)) (node (lf 134702591025317) (lf 6641611587432091074604) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 130852286480432) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584194609) (lf 8781388851895389683734) (lf 7584194609) (lf 7584194609))) (node (node (lf 118207768879239) (lf 1135012670153392192) (lf 118207768879239) (lf 118207768879239)) (node (lf 1007679) (lf 8265006135112823734324) (lf 1007679) (lf 1007679)) (node (lf 123709622509781) (lf 936823494652723208) (lf 123709622509781) (lf 123709622509781)) (node (lf 7047159865) (lf 1071964470836232224) (lf 7047159865) (lf 7047159865))) (node (node (lf 53328528793625) (lf 864774696573861912) (lf 53328528793625) (lf 53328528793625)) (node (lf 1663171) (lf 117653516173384) (lf 1663171) (lf 1663171)) (node (lf 123709958095056) (lf 882782497342226444) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211559) (lf 9002947946860493013028) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3178861) (lf 8560181064089500958776) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 131955623329876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028331806735) (lf 882790749182656534) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016382146554406048989228) (lf 1044916484389994516) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14026907785) (lf 107212987547678) (lf 8781713156148537688168) (lf 14026907785)) (node (lf 93696104730989123407855638) (lf 1135001672419442732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834291348) (lf 1071964473856475204) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1990771) (lf 8707754997987748134934) (lf 1990771) (lf 1990771))) (node (node (lf 31338296188951) (lf 138551552344142) (lf 31338296188951) (lf 31338296188951)) (node (lf 1548349) (lf 9298239976024551850036) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 7305658325498614562824) (lf 1810643) (lf 1810643)) (node (lf 15973728446) (lf 1062977062656868384) (lf 15973728446) (lf 15973728446))) (node (node (lf 88255274414894044026257412) (lf 95668115193886) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630687948871) (lf 9298167936022699835476) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990891) (lf 8707691942095406694412) (lf 1990891) (lf 1990891)) (node (lf 3424565) (lf 1044926379994775590) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208302727) (lf 3441021) (lf 8560181070686570725444) (lf 11208302727)) (node (lf 1071961176664260750) (lf 8855220868584682405918) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192781) (lf 118757658394656) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167116) (lf 8560117993903508357140) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46730922074117) (lf 1135001675037114412) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653869361651826838) (lf 9297969756748374245422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881943) (lf 1071986464089030764) (lf 122610110881943) (lf 122610110881943)) (node (lf 1135041812513980628) (lf 1044925280483049504) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 101715094462613) (lf 10201186328) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592287) (lf 8855401025763917086774) (lf 4362592287) (lf 4362592287)) (node (lf 8389369933) (lf 7674674271766769500168) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 882795691481890852) (lf 3449251) (lf 3449251))) (node (node (lf 1035927981531652258) (lf 112161729380396) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874311) (lf 936833943771676680) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 882783596853854222) (lf 15638241445) (lf 15638241445)) (node (lf 3195205) (lf 8781623047872106397734) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 1044943972181000240) (lf 1335429)) (node (lf 3825606665) (lf 12214403126) (lf 3825606665) (lf 3825606665)) (node (lf 15772246155) (lf 738675560569667598) (lf 15772246155) (lf 15772246155)) (node (lf 16577781959) (lf 972855590743572494) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624500363) (lf 13087801408) (lf 8707800060372300988486) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 1080950779504295966) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 46734814781461) (lf 1044926383417786406) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584211053) (lf 972859988789952534) (lf 7584211053) (lf 7584211053))) (node (node (lf 47832447049751) (lf 107215269199936) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719541) (lf 8855446057362144362542) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348761) (lf 7305586267904576503816) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986815065) (lf 882806686598234144) (lf 7986815065) (lf 7986815065))) (node (node (lf 86440483642843358226989070) (lf 6715425574329711493144) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 106115624304824) (lf 1135012667535769664) (lf 106115624304824) (lf 106115624304824)) (node (lf 1843297) (lf 9002947931467330224136) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 9002893903664964468772) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3277145) (lf 1071986461069115440) (lf 1409392645)) (node (lf 59926403915789) (lf 15033172040) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 828743703551475732) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 675621310113693716) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593097067773902854) (lf 15033983072) (lf 9003056057440805912656) (lf 9961593097067773902854)) (node (lf 6936804533563976614036) (lf 7822230229749414133804) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510599237781) (lf 891813891691561016) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129454063665) (lf 882787994900496406) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6715326495144419672198) (lf 10939383880) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 94905178124558540946620442) (lf 954862082686779444) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123159866687700) (lf 1107960283042938888) (lf 123159866687700) (lf 123159866687700)) (node (lf 8389566573) (lf 972886377069330464) (lf 8389566573) (lf 8389566573))) (node (node (lf 1297089471455674392) (lf 8855301930079440338968) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 97926090784102505085681668) (lf 1135024762163740744) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843811) (lf 1107962482066194444) (lf 843811) (lf 843811)) (node (lf 3326247) (lf 8781623046772594769956) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3285391) (lf 8707800052675719594040) (lf 1006706695)) (node (lf 61026184060967) (lf 138552827412566) (lf 61026184060967) (lf 61026184060967)) (node (lf 100948774286038799349235726) (lf 1071941933532561430) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873069) (lf 6125057704176870785044) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13959807116) (lf 878297596391964716) (lf 9076870070726705397868) (lf 13959807116)) (node (lf 105015777091735) (lf 8265060173910305767468) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426915254295) (lf 1062958374113345606) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880243) (lf 8707908120375079010326) (lf 16577880243) (lf 16577880243))) (node (node (lf 18143619751945) (lf 1135023667417153620) (lf 18143619751945) (lf 18143619751945)) (node (lf 8389107765) (lf 7822284278442500816950) (lf 8389107765) (lf 8389107765)) (node (lf 1827019) (lf 9002758780282980319240) (lf 1827019) (lf 1827019)) (node (lf 1024065) (lf 1108016358136594464) (lf 1024065) (lf 1024065))) (node (node (lf 125906229436549) (lf 112160789856286) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768159698950) (lf 9298240000213807661152) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990819) (lf 8560181039900245147660) (lf 1990819) (lf 1990819)) (node (lf 3473719) (lf 7969876236634862157862) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13355835527) (lf 10201096216) (lf 7969930296323065118788) (lf 13355835527)) (node (lf 62125695688749) (lf 810734799580200990) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716473473078771784) (lf 747687708499165220) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 9298226494919463764140) (lf 7674728321559367811092) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516071190675) (lf 95668450951214) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825655861) (lf 8264961095818015064110) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 7231763262812585050120) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041811574325428) (lf 1107975676205760544) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 101715094446217) (lf 138548666662936) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575607) (lf 105558351347776) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 7305793433487435923464) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 1044925280483147812) (lf 3211529) (lf 3211529))) (node (node (lf 3288653861) (lf 123156845821996) (lf 3288653861) (lf 3288653861)) (node (lf 57729259986953) (lf 1107970729612066824) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 6125057700878335901710) (lf 16443547845) (lf 16443547845)) (node (lf 3162439) (lf 9076861025044543668262) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 1044949469739221040) (lf 1335431)) (node (lf 1400875) (lf 12885491776) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 882790748645785614) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 8560172033800502018062) (lf 1908841) (lf 1908841))) (node (node (lf 1207006482449645572) (lf 13690830915) (lf 8707836089169320017990) (lf 1207006482449645572)) (node (lf 93091568025198314593337380) (lf 8265060166213724373022) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 1098969578946330662) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 6125057705276382412822) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84023517546408279781031942) (lf 954868685058244672) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105565532897460) (lf 819754093060210740) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510288981) (lf 8707538817509052563464) (lf 6510288981) (lf 6510288981)) (node (lf 958553) (lf 1044936275599491104) (lf 958553) (lf 958553))) (node (node (lf 86441664369572064459407374) (lf 7822230218754297856024) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953551032) (lf 9298113881832055013440) (lf 12953551032) (lf 12953551032)) (node (lf 6510288929) (lf 8707908112678497615880) (lf 6510288929) (lf 6510288929)) (node (lf 3424537) (lf 8707755005684329529380) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3473755) (lf 7674728341350577111096) (lf 4630683653)) (node (lf 103915460010125) (lf 116561923440716) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 972862741596012564) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943787) (lf 7969669061156398088212) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 16912769148) (lf 9076861048134287851600) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 7527136367765052981292) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206597) (lf 1071957876786708536) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192074449) (lf 8560117995003019984918) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7896026205551489900678) (lf 138551552344136) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548443) (lf 9298077846437966217268) (lf 1548443) (lf 1548443)) (node (lf 123159866671256) (lf 7674584199774221926408) (lf 123159866671256) (lf 123159866671256)) (node (lf 139104597278908) (lf 972891874627551264) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 319523) (lf 1080947480969412632) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 9298113888429124780108) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 7674584201973245181964) (lf 1925349) (lf 1925349)) (node (lf 3408175) (lf 8781695104366632828964) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1543626759) (lf 3252619) (lf 9076770962947600744504) (lf 1543626759)) (node (lf 91277957943850287122169894) (lf 6420241643651337650206) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523156041) (lf 10402267168) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057823949) (lf 8560027921910960783380) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10134659219) (lf 107213927022636) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 9298113870836938735660) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151126) (lf 1071971070926241872) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566517) (lf 9076861016248450646038) (lf 8389566517) (lf 8389566517))) (node (node (lf 48929945329673) (lf 1135030264486920288) (lf 48929945329673) (lf 48929945329673)) (node (lf 16980123837) (lf 9298023804341949300790) (lf 16980123837) (lf 16980123837)) (node (lf 1663131) (lf 936823494652854280) (lf 1663131) (lf 1663131)) (node (lf 794689) (lf 7231871364596804927524) (lf 794689) (lf 794689))) (node (node (lf 1026919682161262724) (lf 123155906297886) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 126457193447558) (lf 698140414741495816) (lf 126457193447558) (lf 126457193447558)) (node (lf 7047258181) (lf 8707908114877520871436) (lf 7047258181) (lf 7047258181)) (node (lf 3391803) (lf 9076680881059448520742) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 107212584894488) (lf 9076734940747651481668) (lf 1122313)) (node (lf 4362477613) (lf 8264961087021922041886) (lf 4362477613) (lf 4362477613)) (node (lf 16174948557) (lf 891802896575283236) (lf 16174948557) (lf 16174948557)) (node (lf 13503521126143666995246) (lf 8560181044298291658772) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 117108257235077) (lf 107214061289518) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362543159) (lf 7896071250339426730030) (lf 4362543159) (lf 4362543159)) (node (lf 8191327264458147414166) (lf 666607513789169672) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880279) (lf 1044926379994693664) (lf 16577880279) (lf 16577880279))) (node (node (lf 828746454143238280) (lf 711652309242986520) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819292335) (lf 1080969471201968192) (lf 12819292335) (lf 12819292335)) (node (lf 6510338135) (lf 8707745983091911983112) (lf 6510338135) (lf 6510338135)) (node (lf 3195149) (lf 1107975676205858852) (lf 3195149) (lf 3195149))) (node (node (lf 3825606695) (lf 105564793733166) (lf 3825606695) (lf 3825606695)) (node (lf 57730333745221) (lf 738675560435449868) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 7305649321597894688782) (lf 7047274567) (lf 7047274567)) (node (lf 3293511) (lf 1044936275599491120) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 1044942872669356080) (lf 155653)) (node (lf 7046750217) (lf 105565196386356) (lf 7046750217) (lf 7046750217)) (node (lf 57729796874249) (lf 891797947766325260) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 8781388847497343172622) (lf 16040927463) (lf 16040927463))) (node (node (lf 83572078723204) (lf 13087637548) (lf 8781695121958818873412) (lf 83572078723204)) (node (lf 1466419) (lf 7896071241543333707806) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 1107975678689460260) (lf 16309199059) (lf 16309199059)) (node (lf 16175194343) (lf 8707908119275567382548) (lf 16175194343) (lf 16175194343))) (node (node (lf 7822230218758660702340) (lf 98966985834548) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953542169) (lf 8855355985369596788782) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777753) (lf 7674512142180183867400) (lf 1777753) (lf 1777753)) (node (lf 1112522164304265398) (lf 108856349163552) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 253979) (lf 8855211858086892765208) (lf 253979) (lf 253979)) (node (lf 1564831) (lf 8265060184905422045248) (lf 1564831) (lf 1564831)) (node (lf 6375989279) (lf 8560181037701221892104) (lf 6375989279) (lf 6375989279)) (node (lf 3211535) (lf 8560118002699601379364) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3473749) (lf 1062968266563715120) (lf 1335443)) (node (lf 11745452171) (lf 123158187999296) (lf 11745452171) (lf 11745452171)) (node (lf 100344827885064449117683724) (lf 1062934733740933134) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131957033582820) (lf 9002902898769591320590) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11610988677) (lf 14227767363) (lf 9076843028238220197958) (lf 11610988677)) (node (lf 103916265447589) (lf 8265105202209998159902) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530437) (lf 118757658394672) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129722695761) (lf 7674584207470803320854) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 100615985504407) (lf 1080969474624847936) (lf 100615985504407) (lf 100615985504407)) (node (lf 516157) (lf 864790089736650804) (lf 516157) (lf 516157)) (node (lf 6510288921) (lf 828737101985218568) (lf 6510288921) (lf 6510288921)) (node (lf 860249) (lf 972885277557686304) (lf 860249) (lf 860249))) (node (node (lf 999903581552459918) (lf 819738700300075032) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 680003) (lf 9298167925027583557696) (lf 680003) (lf 680003)) (node (lf 1013431976714764496) (lf 8559964867118130970636) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178785) (lf 8560226089090658467876) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 9076680890955053170744) (lf 10000375941)) (node (lf 1062952877763674276) (lf 16107044942) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898083468) (lf 747682760361295894) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930605) (lf 882786895388737556) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9597722761) (lf 107212987498526) (lf 8781713147352444665944) (lf 9597722761)) (node (lf 65424633159703) (lf 918828887084433452) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834406036) (lf 1044942876092203076) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507124990160) (lf 9002893895968383074326) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 31337759301653) (lf 123156241842254) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466523) (lf 8265105214304626065460) (lf 1466523) (lf 1466523)) (node (lf 1007699) (lf 747672308155727880) (lf 1007699) (lf 1007699)) (node (lf 16510730462) (lf 1071975465952673824) (lf 16510730462) (lf 16510730462))) (node (node (lf 1351717) (lf 9298167903037351002136) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 8265105231896812109908) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990887) (lf 1098955282677366796) (lf 1990887) (lf 1990887)) (node (lf 3309873) (lf 882796790993518630) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 9076897063737167347768) (lf 4765048839)) (node (lf 855780147877691534) (lf 7084333437505344225310) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62128917192783) (lf 108856349032475) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590605) (lf 7305739396888977145876) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1220629) (lf 107213927071788) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 9298239971626505338924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748119) (lf 1071984265065775208) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664461525) (lf 891802890870751264) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 48932092846089) (lf 95667712540696) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564735) (lf 954863182198456374) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 1098953083654111240) (lf 8389402717) (lf 8389402717)) (node (lf 3227907) (lf 8707610890496253411364) (lf 3227907) (lf 3227907))) (node (node (lf 100617059360903) (lf 100067101294636) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 828747552714588168) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 738668406630514702) (lf 15906709733) (lf 15906709733)) (node (lf 3408193) (lf 8707800042780114944038) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 1107993268392067120) (lf 1106053)) (node (lf 3825508361) (lf 131953475846196) (lf 3825508361) (lf 3825508361)) (node (lf 5302231115) (lf 1071941932861472780) (lf 5302231115) (lf 5302231115)) (node (lf 16577847527) (lf 828740400520232974) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 12214362166) (lf 9076861041537218084932) (lf 13624254603)) (node (lf 16308936883) (lf 86866653675550) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 891803996086911014) (lf 16309182611) (lf 16309182611)) (node (lf 1080995317913796782) (lf 82466593570838) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 30238650343447) (lf 107214598111286) (lf 30238650343447) (lf 30238650343447)) (node (lf 532537) (lf 1080959575597367342) (lf 532537) (lf 532537)) (node (lf 48934106603545) (lf 675614713043927048) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986913337) (lf 129749620228128) (lf 7986913337) (lf 7986913337))) (node (node (lf 1269899) (lf 783709903281045528) (lf 1269899) (lf 1269899)) (node (lf 4362543137) (lf 963875879145553984) (lf 4362543137) (lf 4362543137)) (node (lf 1827031) (lf 7969930263337716285448) (lf 1827031) (lf 1827031)) (node (lf 3326223) (lf 7969876235535350530084) (lf 3326223) (lf 3326223)))) (node (node (node (lf 872488965) (lf 3473751) (lf 1071984262045827120) (lf 872488965)) (node (lf 26941055082509) (lf 639048) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 747682760227078164) (lf 114912724082829) (lf 114912724082829)) (node (lf 16108036326) (lf 8781695092272004923406) (lf 16108036326) (lf 16108036326))) (node (node (lf 1171471) (lf 15033172003) (lf 8707836094666878156880) (lf 1171471)) (node (lf 134702591025301) (lf 7527055302971760164908) (lf 134702591025301) (lf 134702591025301)) (node (lf 117112149942421) (lf 134150821412912) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129722499121) (lf 9002749780780306956310) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 118208171532435) (lf 1135012667535679552) (lf 118208171532435) (lf 118208171532435)) (node (lf 417835) (lf 8855301945472603127860) (lf 417835) (lf 417835)) (node (lf 119311441764505) (lf 972852292208558088) (lf 119311441764505) (lf 119311441764505)) (node (lf 1024123) (lf 1098986069003108384) (lf 1024123) (lf 1024123))) (node (node (lf 53330676293663) (lf 7822284261949826400280) (lf 53330676293663) (lf 53330676293663)) (node (lf 1728707) (lf 123151745400904) (lf 1728707) (lf 1728707)) (node (lf 123709958062288) (lf 891789696731185164) (lf 123709958062288) (lf 123709958062288)) (node (lf 3227943) (lf 9076734923155465437220) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3309933) (lf 8707755016679445807160) (lf 13221666949)) (node (lf 1062952877763625100) (lf 138552693194836) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 52232104501263) (lf 891797948437413910) (lf 52232104501263) (lf 52232104501263)) (node (lf 110016824881924623227781164) (lf 1062930883167911956) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 9530605704) (lf 1134993975838007326) (lf 9003074085033454960744) (lf 9530605704)) (node (lf 93696104703966975552176150) (lf 918828887218683948) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 936857584546742342) (lf 1761367) (lf 1761367)) (node (lf 16577896691) (lf 8560226081394077073430) (lf 16577896691) (lf 16577896691))) (node (node (lf 48930482233367) (lf 963886881576763476) (lf 48930482233367) (lf 48930482233367)) (node (lf 4362575925) (lf 864791188845625398) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 7969741112153366380552) (lf 1810635) (lf 1810635)) (node (lf 135255903944894) (lf 1071984262045827104) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 99517413499013) (lf 98966650126366) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834057990151) (lf 9298239993616737894484) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925315) (lf 7305793435686459179020) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 1098969576328527910) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3473789) (lf 8707755023276515573828) (lf 13355786375)) (node (lf 1071961176664227982) (lf 9297942726354516951070) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192777) (lf 127553751547936) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368016167084) (lf 8707691946493453205524) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46732801155093) (lf 1135014320024813612) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 7084369475098456277038) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 1099008061853302892) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041812513980596) (lf 1062939679260966944) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 101715094462601) (lf 117657945423896) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309039) (lf 9298167919530025418806) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 7969822176946659196936) (lf 15101305045) (lf 15101305045)) (node (lf 3482023) (lf 891802890870849572) (lf 3482023) (lf 3482023))) (node (node (lf 1035923583015338118) (lf 11543363628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 1044920334828765192) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443613413) (lf 1044913185855111182) (lf 16443613413) (lf 16443613413)) (node (lf 3227973) (lf 9002983976757023670310) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3539279) (lf 1062958370958917680) (lf 1597573)) (node (lf 7046897713) (lf 123157516910646) (lf 7046897713) (lf 7046897713)) (node (lf 1053954476615417994) (lf 747682759824424974) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781927) (lf 1044913185855242254) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 1335368) (lf 9002947965552190685254) (lf 7453250302387237781643)) (node (lf 1482805) (lf 1134993975838048286) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 1044926381270302758) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946257) (lf 1044917583901622294) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 84022336846697872777953286) (lf 918841539252813888) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107974297) (lf 9298167915131978907694) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973401673) (lf 7674521149379438624776) (lf 5973401673) (lf 5973401673)) (node (lf 7986815033) (lf 891813885987192864) (lf 7986815033) (lf 7986815033))) (node (node (lf 86441664234464075638292494) (lf 7084360455804573614104) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 106115624304824) (lf 7896161332227578953792) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510338081) (lf 9076734907762302648328) (lf 6510338081) (lf 6510338081)) (node (lf 3162391) (lf 7674737337554715590692) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 1099008059235991600) (lf 2483134469)) (node (lf 90671650296583557193433100) (lf 16107044936) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724033677) (lf 882790749048438804) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 6051207677487115059220) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961593105863866925062) (lf 16107462768) (lf 9076843033735778336848) (lf 9961593105863866925062)) (node (lf 9002857885867424759972) (lf 8855247897879028072492) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771141) (lf 936849887965347896) (lf 134704738771141) (lf 134704738771141)) (node (lf 7583965233) (lf 1044917583901753366) (lf 7583965233) (lf 7583965233))) (node (node (lf 7895918115861830975622) (lf 131954482479176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564861) (lf 963869282075738164) (lf 1564861) (lf 1564861)) (node (lf 1008925627905638552) (lf 738665108900970504) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 114852565098911132447113276) (lf 1044943972181000224) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10625756967207516225560) (lf 9298023787849274884120) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 97926681079912863791333380) (lf 1080987063388209224) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942187) (lf 738667307924226060) (lf 942187) (lf 942187)) (node (lf 3375405) (lf 9002983975657512042532) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1543577607) (lf 3309935) (lf 9002947957855609290808) (lf 1543577607)) (node (lf 61026184060943) (lf 131956428636256) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929465358) (lf 1098963531296833558) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639757) (lf 738671705970737172) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13959807112) (lf 810742501865848876) (lf 9076897092324469669996) (lf 13959807112)) (node (lf 135802505339063) (lf 9298077842039919706156) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426780905495) (lf 1071965573368102982) (lf 65426780905495) (lf 65426780905495)) (node (lf 1108019665060905138) (lf 8781695096670051434518) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 31338296188949) (lf 1008923977362178134) (lf 31338296188949) (lf 31338296188949)) (node (lf 8389107757) (lf 7896071254737473241142) (lf 8389107757) (lf 8389107757)) (node (lf 1826971) (lf 828737101985349640) (lf 1826971) (lf 1826971)) (node (lf 8389533761) (lf 1108019656671526944) (lf 8389533761) (lf 8389533761))) (node (node (lf 810742502000967812) (lf 10603839518) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 127008023044231) (lf 698134917183275016) (lf 127008023044231) (lf 127008023044231)) (node (lf 8929278100447367282850) (lf 8707754992490189996044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506487) (lf 8560172046994641551398) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208417415) (lf 13087473688) (lf 8560226106682844512324) (lf 11208417415)) (node (lf 4362477615) (lf 7084369466302363254814) (lf 4362477615) (lf 4362477615)) (node (lf 12396716473473078755400) (lf 90170355744804) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9298240007367613317292) (lf 8560172037099036901396) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117108257235091) (lf 107214061240366) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772813337) (lf 7527136368864564609070) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804653068487) (lf 8559928836122088685576) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 91262686642208) (lf 2023543) (lf 2023543))) (node (node (lf 119307280490633) (lf 6346391613663047041048) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575599) (lf 954868679756546112) (lf 12953575599) (lf 12953575599)) (node (lf 16980353237) (lf 7674728314962298044424) (lf 16980353237) (lf 16980353237)) (node (lf 3326217) (lf 1062939679261065252) (lf 3326217) (lf 3326217))) (node (node (lf 3825524773) (lf 131952938975276) (lf 3825524773) (lf 3825524773)) (node (lf 48933703852101) (lf 698136016963354636) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547813) (lf 738668407435853838) (lf 16443547813) (lf 16443547813)) (node (lf 3211591) (lf 882806686598234160) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3342673) (lf 1062963868517138480) (lf 1597575)) (node (lf 3154485291) (lf 112163071557696) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 891797947900542990) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584161865) (lf 8707745986390446866446) (lf 7584161865) (lf 7584161865))) (node (node (lf 9887797121270128132100) (lf 13691805772) (lf 9002983994349209714758) (lf 9887797121270128132100)) (node (lf 93091568025198314593337364) (lf 8855355976573503766558) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632900) (lf 101165472088112) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 738672805482364950) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 87421443301523) (lf 954870336271843392) (lf 87421443301523) (lf 87421443301523)) (node (lf 864792845495992472) (lf 819754093462863924) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973385289) (lf 9002686722688942260232) (lf 5973385289) (lf 5973385289)) (node (lf 958521) (lf 1062950674377408544) (lf 958521) (lf 958521))) (node (node (lf 122606218043535) (lf 8264952076524132401176) (lf 122606218043535) (lf 122606218043535)) (node (lf 1597507) (lf 8265105220901695832128) (lf 1597507) (lf 1597507)) (node (lf 6510223393) (lf 8781695088973470040072) (lf 6510223393) (lf 6510223393)) (node (lf 3359007) (lf 8781541981979301953572) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 7969876246530466807864) (lf 9463472261)) (node (lf 130304812884133) (lf 123158993305676) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 1044920335634071572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772246187) (lf 8559964871516177481748) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671480967) (lf 16912449603) (lf 8707908156658962727000) (lf 10671480967)) (node (lf 9002857885867424645268) (lf 864785691690139692) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330671253) (lf 891820488761327684) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057856721) (lf 7305793441184017317910) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7896026205551422750854) (lf 112163272900684) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564851) (lf 1008905279020580916) (lf 1564851) (lf 1564851)) (node (lf 761939) (lf 7969732104954111623176) (lf 761939) (lf 761939)) (node (lf 139104060407996) (lf 1044949469739221024) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 1351843) (lf 8855355973274968883224) (lf 1351843) (lf 1351843)) (node (lf 125908377182341) (lf 8265105227498765598796) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990885) (lf 8560027917512914272268) (lf 1990885) (lf 1990885)) (node (lf 3440943) (lf 9003056033251550101540) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2617368583) (lf 3342711) (lf 8707908139066776682552) (lf 2617368583)) (node (lf 91277957943850287122169870) (lf 7084324430306089467934) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750412365) (lf 101165472088096) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823917) (lf 828743699055116308) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161191059) (lf 918828887084204067) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 8265105209906579554348) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511405016791359471638) (lf 1098992668690514000) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852433461) (lf 747687700647411744) (lf 7852433461) (lf 7852433461))) (node (node (lf 48932092846101) (lf 1135039058432458864) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685058221) (lf 100060793208886) (lf 12685058221) (lf 12685058221)) (node (lf 999920077649821850) (lf 972852292208689160) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3162371) (lf 7305658340891777351716) (lf 3162371) (lf 3162371))) (node (node (lf 8412526040113556504708) (lf 131951999451166) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 85221278220296) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693637) (lf 9076861010750892507148) (lf 7315693637) (lf 7315693637)) (node (lf 3440955) (lf 7969885243834116915238) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4899151881) (lf 10940039198) (lf 8560262135479863541828) (lf 4899151881)) (node (lf 7583703085) (lf 864777994706092062) (lf 7583703085) (lf 7583703085)) (node (lf 16175079633) (lf 936838892849070116) (lf 16175079633) (lf 16175079633)) (node (lf 110620845065368920025317422) (lf 8560226080294565445652) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136316053) (lf 954870335063883822) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825655833) (lf 8265006131814288850990) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571222) (lf 6051198663690790535176) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 1071947978161569824) (lf 16577880247) (lf 16577880247))) (node (node (lf 972861642219094152) (lf 7895918115857467949080) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819292319) (lf 1135012667535720512) (lf 12819292319) (lf 12819292319)) (node (lf 6510338127) (lf 9002893888271801679880) (lf 6510338127) (lf 6510338127)) (node (lf 3244301) (lf 7231952429390097743908) (lf 3244301) (lf 3244301))) (node (node (lf 3288653833) (lf 11677532206) (lf 3288653833) (lf 3288653833)) (node (lf 48933166948361) (lf 747682759690207244) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 7674584203072756809742) (lf 7047274535) (lf 7047274535)) (node (lf 3342663) (lf 1062950674377408560) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90119) (lf 3440973) (lf 1062957271447273520) (lf 90119)) (node (lf 3825606693) (lf 12080185396) (lf 3825606693) (lf 3825606693)) (node (lf 57730333745161) (lf 936833944040112140) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 9002749776382260445198) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 13087653934) (lf 9003056050843736145988) (lf 1006739467)) (node (lf 3691421747) (lf 8265006123018195828766) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 91269867372582) (lf 14295916691) (lf 14295916691)) (node (lf 16175194287) (lf 8781695095570539806740) (lf 16175194287) (lf 16175194287))) (node (node (lf 954862087049461892) (lf 98966985883700) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543157) (lf 954858784151945262) (lf 4362543157) (lf 4362543157)) (node (lf 53332287348821) (lf 7969660047360073564168) (lf 53332287348821) (lf 53332287348821)) (node (lf 974965) (lf 114354578391072) (lf 974965) (lf 974965))) (node (node (lf 221195) (lf 6641611576436974796824) (lf 221195) (lf 221195)) (node (lf 1581121) (lf 8855355995265201438784) (lf 1581121) (lf 1581121)) (node (lf 15101321431) (lf 8707754990291166740488) (lf 15101321431) (lf 15101321431)) (node (lf 3244303) (lf 8707691955289546227748) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3359063) (lf 1071975465952673840) (lf 1597587)) (node (lf 15772016811) (lf 131954281152576) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947084) (lf 1071941932995690510) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957033582820) (lf 8560262105793049591822) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13758472325) (lf 14228676692) (lf 8781713137456840015942) (lf 13758472325)) (node (lf 103916265447573) (lf 8855446048566051340318) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771155) (lf 127553751547952) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129722695729) (lf 7969732112650693017622) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118208171548823) (lf 1080969471201927232) (lf 118208171548823) (lf 118208171548823)) (node (lf 499739) (lf 7822284277342989189172) (lf 499739) (lf 499739)) (node (lf 5973286937) (lf 882780298318970888) (lf 5973286937) (lf 5973286937)) (node (lf 860217) (lf 1044942872669356064) (lf 860217) (lf 860217))) (node (node (lf 8191210140077751713934) (lf 8264961083723387158552) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 9298239982621621616704) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764496) (lf 738667307118886924) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277089) (lf 8707800041680603316260) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074117765) (lf 3162467) (lf 7674737348549831868472) (lf 11074117765)) (node (lf 1062944631225090188) (lf 16912449614) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028331806791) (lf 85222217875478) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722466349) (lf 891794094777696276) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14026924173) (lf 918841536971112478) (lf 9076861052532334362712) (lf 14026924173)) (node (lf 93694038668630720082395158) (lf 963864884029227052) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9002984002601856041108) (lf 1044942873944719428) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507124957392) (lf 7674737329858134196246) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 48929945346069) (lf 123158389325902) (lf 48929945346069) (lf 48929945346069)) (node (lf 1400987) (lf 9298122882434240004148) (lf 1400987) (lf 1400987)) (node (lf 104576584825608356753915930) (lf 6789149491433807593480) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16510730430) (lf 1098997064119549984) (lf 16510730430) (lf 16510730430))) (node (node (lf 3557138469) (lf 9298239960631389061144) (lf 3557138469) (lf 3557138469)) (node (lf 1630279) (lf 8855401042256591503444) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 7231952416195958210572) (lf 1892547) (lf 1892547)) (node (lf 3375413) (lf 936839987327270950) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9597689991) (lf 3391869) (lf 7674737355146901635140) (lf 9597689991)) (node (lf 1071961176664260774) (lf 7527055295275178770462) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395977) (lf 108862053597216) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590573) (lf 7674674278363839266836) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 29138736029715) (lf 1008900885470511148) (lf 29138736029715) (lf 29138736029715)) (node (lf 9076653869361651925142) (lf 7084360467899201519662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881991) (lf 1099005862830047336) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664461493) (lf 936838887815544864) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 84628054252200188107210760) (lf 105563317338136) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4362592311) (lf 1008906378532208694) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 7231952413996934955016) (lf 6241820749) (lf 6241820749)) (node (lf 3260675) (lf 9002758795676143108132) (lf 3260675) (lf 3260675))) (node (node (lf 127005875364007) (lf 105564659515436) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 882790748243132424) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 747675606019473422) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 8560262118987189125158) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 936857579513495600) (lf 1138821)) (node (lf 7046897701) (lf 138550545711156) (lf 7046897701) (lf 7046897701)) (node (lf 15772262603) (lf 1098963530625744908) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 882783596853985294) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 12886237248) (lf 7969930297422576746566) (lf 11476787339)) (node (lf 12282388627) (lf 954849988058873886) (lf 12282388627) (lf 12282388627)) (node (lf 8929188018558074372242) (lf 936839992360697894) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1974385) (lf 828744798566613014) (lf 1974385) (lf 1974385))) (node (node (lf 47830836387863) (lf 107214598160438) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543129) (lf 8855392014166615818286) (lf 4362543129) (lf 4362543129)) (node (lf 53332287348809) (lf 6789077433839769534472) (lf 53332287348809) (lf 53332287348809)) (node (lf 974953) (lf 130849266073632) (lf 974953) (lf 974953))) (node (node (lf 1302559) (lf 8855220865286147522584) (lf 1302559) (lf 1302559)) (node (lf 4362477601) (lf 1008911876090347584) (lf 4362477601) (lf 4362477601)) (node (lf 14967038111) (lf 8560226073697495678984) (lf 14967038111) (lf 14967038111)) (node (lf 3178773) (lf 8560172045895129923620) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 1099005860212703280) (lf 1409359877)) (node (lf 59926672416805) (lf 14227767368) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713566560397) (lf 85222083657748) (lf 112713566560397) (lf 112713566560397)) (node (lf 16108036324) (lf 9003056021156922195982) (lf 16108036324) (lf 16108036324))) (node (node (lf 43433863667727) (lf 15033720928) (lf 8707908152260916215888) (lf 43433863667727)) (node (lf 134702859460773) (lf 783720898397323308) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510599237829) (lf 135250333057072) (lf 121510599237829) (lf 121510599237829)) (node (lf 7584161873) (lf 9076536757075279380502) (lf 7584161873) (lf 7584161873))) (node (node (lf 118208171532423) (lf 1135014321366990912) (lf 118208171532423) (lf 118208171532423)) (node (lf 417819) (lf 9298023803242437673012) (lf 417819) (lf 417819)) (node (lf 123709622509721) (lf 1044909887320227848) (lf 123709622509721) (lf 123709622509721)) (node (lf 1007731) (lf 1107993268392067104) (lf 1007731) (lf 1007731))) (node (node (lf 53330676293657) (lf 7896071238244798824472) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613893) (lf 963886874261880904) (lf 1613893) (lf 1613893)) (node (lf 123709823844560) (lf 1044912086343483404) (lf 123709823844560) (lf 123709823844560)) (node (lf 3260711) (lf 8560262117887677497380) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3162479) (lf 9002902921859335503928) (lf 13221798021)) (node (lf 1433647) (lf 123159664394326) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 1044920335768289302) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091627) (lf 1098959680723746836) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 114358739894408) (lf 1135014319085289502) (lf 9076861061328427384936) (lf 114358739894408)) (node (lf 93696104730989123407757334) (lf 7822338316140471222316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254343) (lf 972886381565771846) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662547) (lf 8707800033984021921814) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759301641) (lf 1008922877850550356) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575917) (lf 7527136373262611120182) (lf 4362575917) (lf 4362575917)) (node (lf 1810587) (lf 8560036922513145774088) (lf 1810587) (lf 1810587)) (node (lf 1024113) (lf 1108013059601661984) (lf 1024113) (lf 1024113))) (node (node (lf 125906229502117) (lf 105563719991326) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 9298167937122211463254) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925283) (lf 8560172032700990390284) (lf 1925283) (lf 1925283)) (node (lf 3408183) (lf 7231952430489609371686) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10134610055) (lf 3383707) (lf 9002902928456405270596) (lf 10134610055)) (node (lf 3288719405) (lf 7084360459103108497438) (lf 3288719405) (lf 3288719405)) (node (lf 12396716465226540220488) (lf 129752774836256) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8855504637150434525356) (lf 9002839851673342902292) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10182981044251920580612) (lf 810743601377476654) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1515577) (lf 819750794927980590) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 1108015261108060268) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513849524) (lf 1071946878649925664) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 119307280507017) (lf 123155503644696) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228309023) (lf 9298239977124063477814) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 8560117987306438590472) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 936838887815643172) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981061849222) (lf 116559775957036) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745223) (lf 1062934733338279944) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676933) (lf 1071934784021987342) (lf 15906676933) (lf 15906676933)) (node (lf 3293509) (lf 8707908129171172032550) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 1071965570347876400) (lf 1138823)) (node (lf 7046832137) (lf 131953610063926) (lf 7046832137) (lf 7046832137)) (node (lf 1679437) (lf 85221681004558) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 8560117990604973473806) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 589891) (lf 9076734941847163109446) (lf 1155085)) (node (lf 64325255864341) (lf 918821190637289502) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972254741) (lf 1062940781927301158) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946225) (lf 1062931982679539734) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 84023517438318590189256710) (lf 105564055650368) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115288719513) (lf 9298239972726016966702) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973401625) (lf 7969669054559328321544) (lf 5973401625) (lf 5973401625)) (node (lf 7986683961) (lf 936849882931986464) (lf 7986683961) (lf 7986683961))) (node (node (lf 86441664369572614550798358) (lf 7527082313574408159256) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953567420) (lf 8265096213702441074752) (lf 12953567420) (lf 12953567420)) (node (lf 6510321697) (lf 8560262102494514708488) (lf 6510321697) (lf 6510321697)) (node (lf 3211543) (lf 7969885242734605287460) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 1108015258624950320) (lf 4630618117)) (node (lf 95119232770189) (lf 16912449608) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 891797948303196180) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726059) (lf 6789077440436839301140) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961593105864873598982) (lf 16107044931) (lf 8781713142954398154832) (lf 9961593105864873598982)) (node (lf 9002857885867424759956) (lf 9297969755648862617644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307415701) (lf 1044936279022436408) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107241) (lf 1071939182068629526) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7896026205551489900690) (lf 138549404860488) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548467) (lf 1135006070465953844) (lf 1548467) (lf 1548467)) (node (lf 119311374647448) (lf 7231862342004387381256) (lf 119311374647448) (lf 119311374647448)) (node (lf 139104597410012) (lf 1062958370958917664) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 1297089473536073752) (lf 83568118792216) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 97926681115941660810297348) (lf 1008918473160114252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 6789140486433576091660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440941) (lf 9076770951952484466724) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2617319431) (lf 3342703) (lf 8560262128882793775160) (lf 2617319431)) (node (lf 61026049777679) (lf 138553498501216) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644899552838074382) (lf 90170355646496) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127639725) (lf 7305649324896429572116) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13959790728) (lf 864785697394393132) (lf 13959790728) (lf 13959790728)) (node (lf 101717107859607) (lf 1080958476085739564) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 1044949473161969744) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 9003056025554968707094) (lf 2007157) (lf 2007157))) (node (node (lf 48930482233365) (lf 1135024766928781398) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953559221) (lf 8265006136212335362102) (lf 12953559221) (lf 12953559221)) (node (lf 1728715) (lf 882780298319101960) (lf 1728715) (lf 1728715)) (node (lf 925793) (lf 747687701318516772) (lf 925793) (lf 925793))) (node (node (lf 1026919682631049378) (lf 116558836432926) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 126458200121538) (lf 698136016694919176) (lf 126458200121538) (lf 126458200121538)) (node (lf 1876069) (lf 8560226075896518934540) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 8707745999584586399782) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355901063) (lf 878297595049787416) (lf 8707800059272789360708) (lf 13355901063)) (node (lf 7583703087) (lf 7527091324072197799966) (lf 7583703087) (lf 7583703087)) (node (lf 132506252353741) (lf 828752501791981604) (lf 132506252353741) (lf 132506252353741)) (node (lf 1957999) (lf 8707745989688981749780) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 918841538044854318) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825655861) (lf 864786791201767470) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 8707502788712033533960) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 882796790993436704) (lf 7986667575) (lf 7986667575))) (node (node (lf 119309428007061) (lf 7084261376612771282968) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575583) (lf 963875879145504832) (lf 12953575583) (lf 12953575583)) (node (lf 16980353229) (lf 7969876220142187741192) (lf 16980353229) (lf 16980353229)) (node (lf 3391755) (lf 1071946878650023972) (lf 3391755) (lf 3391755))) (node (node (lf 2617548809) (lf 138550008840236) (lf 2617548809) (lf 2617548809)) (node (lf 57729796874309) (lf 698139315498287116) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 6789140487533087719438) (lf 15369543845) (lf 15369543845)) (node (lf 3227975) (lf 891813885987192880) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204363) (lf 3375445) (lf 1071971067906097200) (lf 1204363)) (node (lf 11745468587) (lf 12885540928) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 936833944174329870) (lf 59928551661581) (lf 59928551661581)) (node (lf 925801) (lf 9002893891570336563214) (lf 925801) (lf 925801))) (node (node (lf 1207006484530044932) (lf 1335374) (lf 8707908146763358076998) (lf 1207006484530044932)) (node (lf 93091568025198314593222676) (lf 9298077834343338311710) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762089264516544363790356) (lf 107762541953072) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584210993) (lf 6789140491931134230550) (lf 7584210993) (lf 7584210993))) (node (node (lf 100615582834835) (lf 963877535526600768) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717040857240) (lf 8264961099116549947444) (lf 101717040857240) (lf 101717040857240)) (node (lf 5973385241) (lf 738665108095631368) (lf 5973385241) (lf 5973385241)) (node (lf 7852597337) (lf 1107986671322202144) (lf 7852597337) (lf 7852597337))) (node (node (lf 855771350710796430) (lf 8855247886883911794712) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 565315) (lf 8855401031261475225664) (lf 565315) (lf 565315)) (node (lf 106389051217826615441096736) (lf 9003056017858387312648) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3440927) (lf 9002902910864219226148) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 8560172056890246201400) (lf 10000343173)) (node (lf 130303739076749) (lf 131955086458956) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 1062934734143586324) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1071986469458493610) (lf 8707538824106122330132) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 11745222791) (lf 16913031292) (lf 8781695132953935151192) (lf 11745222791)) (node (lf 1499191) (lf 7896071249239915102252) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 936856485035114564) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919587536) (lf 7674728322658879438870) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1253401) (lf 1080976073842098252) (lf 1253401) (lf 1253401)) (node (lf 1564843) (lf 1135006070466002996) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 8560027915313891016712) (lf 761931) (lf 761931)) (node (lf 1139544861982818492) (lf 1062963868517138464) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1368227) (lf 7896161310237346398232) (lf 1368227) (lf 1368227)) (node (lf 1026937276964839618) (lf 9298122895628379537484) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1876163) (lf 9002749775282748817420) (lf 1876163) (lf 1876163)) (node (lf 3457327) (lf 9076843009546522525732) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764852231) (lf 3449251) (lf 9003056044246666379320) (lf 4764852231)) (node (lf 96218744414351) (lf 7527046288075924013086) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434573) (lf 101163324604448) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091597) (lf 1044916484390125588) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12013723795) (lf 918828892922937388) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418967) (lf 8855401020266358947884) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215052822) (lf 1044953871208480856) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329169461) (lf 90163174998048) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31338296188937) (lf 1135039060579942512) (lf 31338296188937) (lf 31338296188937)) (node (lf 16980091061) (lf 1135007169977581622) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 1044909887320358920) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 7674593222366639472676) (lf 3187075) (lf 3187075))) (node (node (lf 1368103) (lf 138549069316126) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 738675560167014408) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 6051198666989325418510) (lf 7852564549) (lf 7852564549)) (node (lf 3473723) (lf 8560181054193896308774) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9740205143286557491204) (lf 10603749406) (lf 8707836088069808390212) (lf 9740205143286557491204)) (node (lf 62126769446957) (lf 7527136360068471586846) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 1044925283906158628) (lf 1728595) (lf 1728595)) (node (lf 13503521126143398363182) (lf 8707800032884510294036) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 810731505810817156) (lf 1008901984982138926) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 466999) (lf 8855301942174068244526) (lf 466999) (lf 466999)) (node (lf 9076770979996205891734) (lf 6124985639985762959368) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 1107976775717404704) (lf 16577781975) (lf 16577781975))) (node (node (lf 972878684850667668) (lf 8264852997332330070040) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564855) (lf 918839882334961728) (lf 1564855) (lf 1564855)) (node (lf 6510338079) (lf 9076680864566774104072) (lf 6510338079) (lf 6510338079)) (node (lf 3260685) (lf 7305739405685070168100) (lf 3260685) (lf 3260685))) (node (node (lf 7046832167) (lf 123156980039726) (lf 7046832167) (lf 7046832167)) (node (lf 57729259970569) (lf 85221546786828) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 7969732108252646506510) (lf 7449927751) (lf 7449927751)) (node (lf 3375433) (lf 891820483057057840) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 155659) (lf 3457357) (lf 1071964470836232240) (lf 155659)) (node (lf 3288637449) (lf 112162266251316) (lf 3288637449) (lf 3288637449)) (node (lf 99135754527527676485877828) (lf 1044920335097200652) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 9076536752677232869390) (lf 15638257863) (lf 15638257863))) (node (node (lf 80396297311661228071944203) (lf 12080930868) (lf 9076843027138708570180) (lf 80396297311661228071944203)) (node (lf 12282405043) (lf 8855301933377975222302) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 828753601303609382) (lf 16309215443) (lf 16309215443)) (node (lf 16040943791) (lf 9076861015148939018260) (lf 16040943791) (lf 16040943791))) (node (node (lf 954862087250813060) (lf 1008905283517022260) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 466997) (lf 963865983540903982) (lf 466997) (lf 466997)) (node (lf 48934106603593) (lf 8559955857719852957704) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986913385) (lf 118753161773088) (lf 7986913385) (lf 7986913385))) (node (node (lf 1302683) (lf 7084333434206809341976) (lf 1302683) (lf 1302683)) (node (lf 35737953509409) (lf 9298077853035035983936) (lf 35737953509409) (lf 35737953509409)) (node (lf 1843423) (lf 9002902895471056437256) (lf 1843423) (lf 1843423)) (node (lf 3260687) (lf 7305793448880598712356) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 1098997064119550000) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 138551351017536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114897932) (lf 698140415546802196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131957033582820) (lf 8781623034677966864398) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13758734477) (lf 14362001475) (lf 9076861042636729712710) (lf 13758734477)) (node (lf 101716973625493) (lf 9298239963929923944478) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530389) (lf 129752774836272) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584194641) (lf 8560027923010472411158) (lf 7584194641) (lf 7584194641))) (node (node (lf 100615582834823) (lf 1080971125838446656) (lf 100615582834823) (lf 100615582834823)) (node (lf 516147) (lf 7896071253637961613364) (lf 516147) (lf 516147)) (node (lf 103971162662587912732344344) (lf 891787497707929608) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 729145) (lf 1062957271447273504) (lf 729145) (lf 729145))) (node (node (lf 35736342749209) (lf 7527136356769936703512) (lf 35736342749209) (lf 35736342749209)) (node (lf 1630403) (lf 112155421147208) (lf 1630403) (lf 1630403)) (node (lf 123709958095064) (lf 76969035431948) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309861) (lf 8781587017975575740452) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3309923) (lf 7969885253729721565240) (lf 13221601413)) (node (lf 1062952877763674252) (lf 123159530176596) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535523106831) (lf 828747553654112278) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792233005) (lf 972858889278324756) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14026924169) (lf 89620801503262) (lf 9076897081329353392216) (lf 14026924169)) (node (lf 93696104730989123407855654) (lf 1080958476085690412) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 1062957274601717828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132506990739664) (lf 8560181045397803286550) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 18143619768329) (lf 138546787237955) (lf 18143619768329) (lf 18143619768329)) (node (lf 855787295240175770) (lf 9298167918430513791028) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827037) (lf 7231871349203642138632) (lf 1827037) (lf 1827037)) (node (lf 16510599358) (lf 1108004263508508704) (lf 16510599358) (lf 16510599358))) (node (node (lf 55528894341157) (lf 94568603549726) (lf 55528894341157) (lf 55528894341157)) (node (lf 47834058006599) (lf 9298122900026426048596) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892515) (lf 7674674273965792755724) (lf 1892515) (lf 1892515)) (node (lf 3391797) (lf 972868784883105830) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 7969885260326791331908) (lf 10134560903)) (node (lf 1071952929991475342) (lf 783713201815928862) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843418185) (lf 114359611818016) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127393965) (lf 7969822183543728963604) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46732801122323) (lf 1080971124496269356) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076626847213796245654) (lf 8855247898978539700270) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653084887) (lf 1108013062084804712) (lf 135804653084887) (lf 135804653084887)) (node (lf 139104664330421) (lf 972867685371379744) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 84122774184073) (lf 10201137176) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592303) (lf 8265105215404137693238) (lf 4362592303) (lf 4362592303)) (node (lf 8389369941) (lf 7305739390291907379208) (lf 8389369941) (lf 8389369941)) (node (lf 3293443) (lf 828752495148138532) (lf 3293443) (lf 3293443))) (node (node (lf 819750800901554310) (lf 11543314476) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852103) (lf 891797947497889800) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241477) (lf 78068547059726) (lf 15638241477) (lf 15638241477)) (node (lf 3178821) (lf 8707836071577133973542) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 972886377069330480) (lf 1204357)) (node (lf 7046733833) (lf 105565330604086) (lf 7046733833) (lf 7046733833)) (node (lf 13758980235) (lf 698140415144149006) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 891790796242944014) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 12885450816) (lf 8560226107782356140102) (lf 13624270987)) (node (lf 16308953267) (lf 963857187447832606) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 972868789379727398) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 891795194289324054) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832447000599) (lf 1008913531129298998) (lf 47832447000599) (lf 47832447000599)) (node (lf 466969) (lf 8855401021365870575662) (lf 466969) (lf 466969)) (node (lf 6510288983) (lf 7231799291609604079624) (lf 6510288983) (lf 6510288983)) (node (lf 974905) (lf 135247849455648) (lf 974905) (lf 974905))) (node (node (lf 18144022421519) (lf 9297942723055982067736) (lf 18144022421519) (lf 18144022421519)) (node (lf 96716463925156082222497824) (lf 1080969471202017344) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1826975) (lf 8707800026287440527368) (lf 1826975) (lf 1826975)) (node (lf 3195157) (lf 8707745998485074772004) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3539287) (lf 1108013059601662000) (lf 4630585349)) (node (lf 59926672416781) (lf 14362001480) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871693) (lf 828743699054944276) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 9076861011850404134926) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961448981879698046982) (lf 15033172035) (lf 8781695128555888640080) (lf 9961448981879698046982)) (node (lf 134702322458773) (lf 7527082324569524437036) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007239381) (lf 882806692436803640) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584161841) (lf 8707610882799672016918) (lf 7584161841) (lf 7584161841))) (node (node (lf 118209782210711) (lf 112163272884296) (lf 118209782210711) (lf 118209782210711)) (node (lf 1007667) (lf 98961281581108) (lf 1007667) (lf 1007667)) (node (lf 123709622493337) (lf 1062924286098145288) (lf 123709622493337) (lf 123709622493337)) (node (lf 1007723) (lf 936857579513495584) (lf 1007723) (lf 1007723))) (node (node (lf 1297071879269629976) (lf 8265006119719660945432) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 46734412161093) (lf 1008923970718318664) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 1062926485121400844) (lf 843877) (lf 843877)) (node (lf 3309863) (lf 8707836070477622345764) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3244399) (lf 8560226100085774745656) (lf 1105927)) (node (lf 26941189316623) (lf 131955757547606) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 1062934734277804054) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873101) (lf 1107966880112705556) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 114358739894408) (lf 783720904101576748) (lf 9076897090125446414440) (lf 114358739894408)) (node (lf 101717107957911) (lf 7896125292435443646508) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 1044943975603830854) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 8560262110191096102934) (lf 16577880275) (lf 16577880275))) (node (node (lf 48929945346057) (lf 1135023662652096579) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094074925) (lf 864791189248278582) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 8707610875103090622472) (lf 1827027) (lf 1827027)) (node (lf 1024097) (lf 1108015258624950304) (lf 1024097) (lf 1024097))) (node (node (lf 125905692565637) (lf 10603790366) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821732469624815622) (lf 9298239994716249522262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 8707745985290935238668) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 8560118003799113007142) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208351879) (lf 1597475) (lf 9076689904751377694788) (lf 11208351879)) (node (lf 35737416622125) (lf 810734799177547806) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396716473473078771788) (lf 135250333057056) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 9298240007368015970476) (lf 7305793440084505690132) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 83418980840614172431630340) (lf 864786796906020910) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953558581) (lf 7896026214343152943150) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415255) (lf 639585917098639368) (lf 135804250415255) (lf 135804250415255)) (node (lf 1103514964915290292) (lf 1098968476816801824) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 119309428007063) (lf 131951596797976) (lf 119309428007063) (lf 119309428007063)) (node (lf 4228243487) (lf 918839882200711232) (lf 4228243487) (lf 4228243487)) (node (lf 16980386013) (lf 8707691939896383438856) (lf 16980386013) (lf 16980386013)) (node (lf 3178761) (lf 972867685371478052) (lf 3178761) (lf 3178761))) (node (node (lf 8486322024707295297670) (lf 117659287601196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 1071941932593037320) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676901) (lf 1107963581577822222) (lf 15906676901) (lf 15906676901)) (node (lf 3342661) (lf 9003056034351061729318) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1098987168514752560) (lf 1204359)) (node (lf 7046897673) (lf 138550679928886) (lf 7046897673) (lf 7046897673)) (node (lf 59928820162629) (lf 828747553117241358) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 7305793436785970806798) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1206988890263601156) (lf 1597512) (lf 8560262136579375169606) (lf 1206988890263601156)) (node (lf 64324987297813) (lf 7896125284738862252062) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 1071947981182058534) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584211049) (lf 1107967979624333334) (lf 7584211049) (lf 7584211049))) (node (node (lf 84023517546404981246148614) (lf 107215269249088) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288703129) (lf 7084369478396991160372) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287332425) (lf 8559964864919107715080) (lf 53332287332425) (lf 53332287332425)) (node (lf 958569) (lf 972878680487821344) (lf 958569) (lf 958569))) (node (node (lf 86441664369572614550798350) (lf 810731501045317656) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953567416) (lf 8855392024062220468288) (lf 12953567416) (lf 12953567416)) (node (lf 53332287299617) (lf 8707836055084459556872) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277079) (lf 8560181053094384680996) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 7305793459875714990136) (lf 2483200005)) (node (lf 130303739125925) (lf 13690847308) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 936833944576983060) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 7305586274501646270484) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671480971) (lf 16107724912) (lf 9003074071839315427408) (lf 10671480971)) (node (lf 9002839869819446395028) (lf 8264961094718503436332) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771093) (lf 1062950677531951160) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192107217) (lf 1098960780235505686) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7896026202252887867526) (lf 138546787188803) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548459) (lf 8265060178308352278580) (lf 1548459) (lf 1548459)) (node (lf 123159866687640) (lf 7305649318299359805448) (lf 123159866687640) (lf 123159866687640)) (node (lf 139104597409980) (lf 1107994367903711264) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 303139) (lf 963853888912949272) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 8855392030659290234956) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 7305649320498383061004) (lf 1892581) (lf 1892581)) (node (lf 3359023) (lf 8707908128071660404772) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 9002983986652628320312) (lf 4764803079)) (node (lf 91276186993368266130636814) (lf 138554572243056) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1712209) (lf 91269867290656) (lf 1712209) (lf 1712209)) (node (lf 139104396091621) (lf 7674584206371291693076) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1543675923) (lf 94568939323436) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 8855392013067104190508) (lf 135802102669479) (lf 135802102669479)) (node (lf 103366625961301253300994070) (lf 1062963871671484496) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389566549) (lf 9076843001849941131286) (lf 8389566549) (lf 8389566549))) (node (node (lf 31337759285257) (lf 1135030262339436640) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559213) (lf 8855301946572114755638) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 891787497708060680) (lf 1728667) (lf 1728667)) (node (lf 925761) (lf 6789149506826970382372) (lf 925761) (lf 925761))) (node (node (lf 1026915284114751620) (lf 117658348077086) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117661100425350) (lf 698139315229851656) (lf 117661100425350) (lf 117661100425350)) (node (lf 7852597349) (lf 8560262104693537964044) (lf 7852597349) (lf 7852597349)) (node (lf 3359035) (lf 9002893904764476096550) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 918841536568459288) (lf 9002947964452679057476) (lf 13356032135)) (node (lf 62126769446959) (lf 819741998834958366) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101206733) (lf 882795697320525860) (lf 15101206733) (lf 15101206733)) (node (lf 62129856700463) (lf 7674737328758622568468) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 99516071190661) (lf 95668451000366) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543159) (lf 7822284274044454305838) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571270) (lf 5534689829625983565832) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13798700558169410289718) (lf 972868784883023904) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 119309428007049) (lf 711652308840333336) (lf 119309428007049) (lf 119309428007049)) (node (lf 1581247) (lf 1008911876090298432) (lf 1581247) (lf 1581247)) (node (lf 1135030266232471756) (lf 8560172030501967134728) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3178765) (lf 1098968476816900132) (lf 3178765) (lf 3178765))) (node (node (lf 7046750245) (lf 100067235512366) (lf 7046750245) (lf 7046750245)) (node (lf 44535120437257) (lf 85221546655756) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 7231862345302922264590) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 936849882931986480) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335435) (lf 3391829) (lf 1098992666072973360) (lf 1335435)) (node (lf 11611234443) (lf 116561118134336) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 972862741193359374) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584161865) (lf 8560181040999756775438) (lf 7584161865) (lf 7584161865))) (node (node (lf 11610988683) (lf 639043) (lf 8781695123058330501190) (lf 11610988683)) (node (lf 101716973740197) (lf 1080950779504345118) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 108862053597232) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856716849) (lf 7231862349700968775702) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118207768879251) (lf 1008911880586788928) (lf 118207768879251) (lf 118207768879251)) (node (lf 105565532897432) (lf 864790089333997620) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510288969) (lf 747672307484590088) (lf 6510288969) (lf 6510288969)) (node (lf 7852597305) (lf 891820483057057824) (lf 7852597305) (lf 7852597305))) (node (node (lf 999886538786652302) (lf 7084369463003828371480) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 581699) (lf 9298122889031309770816) (lf 581699) (lf 581699)) (node (lf 123710025179345) (lf 9003074032256896827400) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473695) (lf 9076689887159191650340) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 8707746009480191049784) (lf 11074084997)) (node (lf 130304812884109) (lf 138552156323916) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 85222217744406) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 738671705165398036) (lf 1941613) (lf 1941613))) (node (node (lf 11745353871) (lf 774708756708950046) (lf 9003056061838852423768) (lf 11745353871)) (node (lf 31339772698647) (lf 8855301941074556616748) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406084) (lf 972885282054144068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507124990184) (lf 8560172038198548529174) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 18143619768341) (lf 1135019269370642508) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564827) (lf 8265096207105371308084) (lf 1564827) (lf 1564827)) (node (lf 778267) (lf 8707601867903835865096) (lf 778267) (lf 778267)) (node (lf 16577847519) (lf 1107999865461932064) (lf 16577847519) (lf 16577847519))) (node (node (lf 1400995) (lf 8265096191712208519192) (lf 1400995) (lf 1400995)) (node (lf 954875284410613892) (lf 1135024762163740750) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1876131) (lf 828739301008605196) (lf 1876131) (lf 1876131)) (node (lf 3506479) (lf 9076861023945032040484) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617434119) (lf 3187075) (lf 9076843020541638803512) (lf 2617434119)) (node (lf 131403384971407) (lf 8264916051025648255006) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750412361) (lf 107762541953056) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091565) (lf 1062930883168043028) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161207443) (lf 918841537910636588) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 9298122878036193493036) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748167) (lf 1062968269717995608) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664576213) (lf 828752495148040224) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 48930482233353) (lf 86871619387416) (lf 48930482233353) (lf 48930482233353)) (node (lf 16980091053) (lf 7896125297933001785398) (lf 16980091053) (lf 16980091053)) (node (lf 6510321749) (lf 1062924286098276360) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 7969741127546529169444) (lf 3195139) (lf 3195139))) (node (node (lf 3691372583) (lf 95669054717996) (lf 3691372583) (lf 3691372583)) (node (lf 44535120453701) (lf 747682759421771784) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564517) (lf 6051207674188580175886) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 8707755006783841157158) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10268778631) (lf 13087522846) (lf 9002983993249698086980) (lf 10268778631)) (node (lf 7583834161) (lf 864777995108745246) (lf 7583834161) (lf 7583834161)) (node (lf 5839167571) (lf 1062939682415673380) (lf 5839167571) (lf 5839167571)) (node (lf 16175194347) (lf 9002947938064399990804) (lf 16175194347) (lf 16175194347))) (node (node (lf 954846693886673028) (lf 1008913530592428078) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825655833) (lf 9298023799943902789678) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061472918) (lf 6789068426640514777096) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781943) (lf 101158828245024) (lf 16577781943) (lf 16577781943))) (node (node (lf 972878684850667656) (lf 7084324427007554584600) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819226783) (lf 7822338327135587500096) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 7674737322161552801800) (lf 6376054863) (lf 6376054863)) (node (lf 3293453) (lf 7674674287159932289060) (lf 3293453) (lf 3293453))) (node (node (lf 3825524745) (lf 131953073193006) (lf 3825524745) (lf 3825524745)) (node (lf 57730333810761) (lf 828747552983023628) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798663) (lf 8560027918612425900046) (lf 7986798663) (lf 7986798663)) (node (lf 3457353) (lf 936856480001851440) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p28211 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ac126839f0c5618a434685e31f4a10741d987ed107a1f0c7b6822f239e0a02905cf7f24163d74906c1f91ed9482e30481bd03d607b41bc803b1efe31ec0418629018617947b68ee51bf63ea41c3920b1d460b7c3858faaa41704240c7819d14f643e41838a6ea4130cdc131520786e20b8419a8390a40b18248f447e78072125406b83b5022e1f9c3c9c85f0f2510d61d28434a3f312d425b91f91f1119263178648a4071b441a35201890a156a8dfc5c50b8e009a21bd1bf0ff110d60238436885b10d4216855a89e313c42ad51ff89de04da8fec4991f5147ee3048628a3f317747d451f78e1e3dfa21bc437078147d62a885a88007000c7d151f3837a07b28f8c60723d3179c3144003a2623e4c8f48f7f000647be7ae91ed83f63db28d1cfa9005f1c147d5400380ae0e7c0de8609229207b475182bd05ae3eac2ff84d30fe21fdc42f88510ede1e5c0178fa1029e01f40018116805f015c01791a300f947ae00e80a8a3d308447b651e78c6219b28f2c2d703d94506318868a82d305a48a051e38d6a180c34551e1812a03528ebc3a523ad477e35a868aa3bb13fc33451db84a23db28ecc18f1dc9475e02583c2a3ab1c3c7d547758c124522043c775010d474e24784b5076a3e228e7c3871dc900be014802f005a473a8e8c3830b1e1d1a8e7ce571f1212d48e6c3a50bce0f0a8e5c3832393163c0d051c78016006c2f884b30785471641687f28207002c00b84b70556040a8e1c70d1f554706381860b084d46fe41e87aea37b04f40bb81711f42395c26780d7022946ee2a8843889d313a4271855a89ff172437444fd89fa153c27f51b980ee446a8dbc48109f546d636585f10ba546ce24a83b4a36317c425991768f830e943e051a3828e3b9208ac39f079e04548d187f68bff17fc26983cea35f05b41edc06701050ba6308806b07b50b9e173833b05d146b602c818f022946ae2f28628a35321643c251a7801e002c09851a5801604ca1eac3a707a9468e4288796857701c41ec42b785760cd415b51a18ad616142d2482580ee20928cfc4eb07a946762a3919b86fa1d1a0b1c1391c82056478b413982ae058c72341358272005c09a5199837601140e946f1861e0c2c4c946ed81b203f2339c6f10b761bb2337c6730b7219ba8cbc3330e912e6636c86db1731465610d825aa32717d40ed44ab8956156a8c8c6cb0be21baa0d1c339066616240d141ef86f60dfc0f7518f81b204ca8c6c3750725462e36586eea03b406c80e868f203146261ba8394a1e3061c878855aa30f184c0f745ad866e0cf41ca45ab8b5a151c2d547cf90ba1f3a241c4830da5431e0df821f004d418e30083cd873e0f3282cd0630e3e1c7482c5063a0c61ca486347098e161c2482a5185837a183c2e9518381be138c2465181810645fe03280d0a2fb128c8bb517ba2e620528bcc869104321744105177874a01041e149b98c4226e28bac39d076545ce42f87f0a2e345c48b98ef903e23ba28b9c20903fa3b6a8b8cedd1e1207dc7794e3582a2051c0ae8e34a2df31ac61d8151027e2fac0338c4c97af45bc5ec813f17ad45be0a88147184d45b63018622a2d731bc634871118d545a61ce85d907ea0eca8b3c6cd0ab545963738738a2c7163c1c18748908b0dec42251618b161c043a3515f8e8a0b5c135515d83060db40858194a2b7060c1b780ad032d456637186df0ba506860c381a08a7b0ddc2c387470c160d642b7873b0c62041a213c58722ad108e211853d084d455e1bb8748a2ab13648a9c7690f3945462ba873a820f1ce439d86cb0bd6174a080c101001e041a1ccc1bb007e17cc15481d8872f0e6419983968ec3012c1df475f80121d843af47998c6e104a1eec07507b913d642e879887bb0e9c27a861107b9453e1c0874aa29b179c1de514b8bd2189a8a4c1bd05aa07b225cc37d0e8912a625484b90ab5451e36582d90e0545161478346a2870e9c30383da85c70a1c171514181b204da1ebc3a707ad44fe1d281bb009a009a89ec4810ab544ee10e8240a27321843c7484d90be2132612cc250ab544de2fa804d078144d641e87eca2671b2c38143d789da0f5a898c607225544be02482af0205024e0c5809290632144418512d874e0f5a895c3a707b144a630691278c2a099288dc3a72235444e00e813a8f37444c3cd512588a2448e3b5879ea24317bc336511f83de183c88ec6130e95446e30a83d8a233184c0f65117837a07ba88ac0d90261444e436883ea2230874134510f874e0f72886c3a70c2a0f72885c7eb0ef721643bd510986b20e52404c86d10111e464288790a20f15bc51f51058d961ba2881c56d087544062b790ff86ba1cea416c8610fd1209630a81ec901f21b4412476b8ed6203a414c84310591da63b48828a1fb20b442187d2a1f718740e28f708c5b0874132462b8c5616dc31650f9862e436a87bc1bf03820d1a87ac21d048d43ce1b290e6a1e3037c0d047c790ce1f1a877c3a90756156a876c47f09b143ae14390e9843a0d6c1a3432b84b60cac16450e7850a0b22422c187024606823e0c5f107851db63b687c08ebb1d7442285b48f7b215c3de47b790da1eda872c0d9004d438e0c381a2a1c31204261486590ce219286fc7e121bb21b43cd50db86aa0e4286cc35b0485435e2e485c1030e068409281230e05435631e83450ab5) (ReplayFast.packedGroup 6 0xef61d283bc85bf01cc16f477580e61dd272bc37d22c137ee1d291369b7301740318df09a7310cc1e04c7b863a0d5418f4aaf890213da535c11b004d092e05b8026848b091419b824a8bb300e42ec499580d6216e306912a8bab0e9c27582e8800f18c433440039eda000c00381fd1eb9001e2ea8003000e3dfc41291c2886b17b421a484f86f243aa412c0690231207e02091ae8fe31fd48d480b485bf06f416f911883df06f40f7819c8edf1fc442f876f028201f23f6c1bd05ae184c0f447b18fe2217c3b7807c823306f408c47ad8c22467a3cbc867103d17661ce85d923651e1630982d722651e068b3855b01be123225dc077221912ae25d84aa876b0e741da45d58baa3db237bc60b22811a0603981bd05be461a325c1bd0c9519e625a81750a69192e16a88248bab34e410a800289e70d541ca41198c264792003c72500073e8c0038607074e000c08c8d38805f05c43d440039f46001c30383a7000646ac8f88fa91f120fec0178fa089e313cc27844e7894e156a21bc57109850f66303819b874e046603583d8822f181c1d3807707b1001e08b804f1f260e7c7d1819b1a72019c03480651d463d746fd81b90c02001c30186051f4e3eac12a844d09a60b0c08c40079eda066c69c84371f46000c7c991e91f120f847d081770c52178c7d291ab1f5216ec315811700ca37ec0348f5d00ce3a8c0278c7b049e09747d38731000e0af418e831f06aa1cdc27382c31f55139e15e870309ce1d0434281a5131e042c5354007849e18040dc81e10f561eb442c88510f0a1e5c772818f000e02ba12ec24f0c0206e41cf844d04ba213c42a88590fbe1fd43d5878b07a2078408880b4886f045c0cd920f1a710976226862f0d2a19ea0cdcfa3033618248f7419b932a3e4a08cc1e1086e0f4208bcf9300063e8c08c819b1f420fbc1f0825d1a723e247ae804123d206e403186010106180c302813d02d605c47d38fab1d46395c26680d70586045c3cb88510f5a476c0f045b390be1e020cdc39f00063e8c7b68aaf02ee18ac3eb80830d1a395c007804100763e246dc85d50bee182430186051eba3e9c7d581b904a2192c0318ea301a2066c0f087b10fbe215442d86790cfa16cc1e386f68c9308bc2ed841d0c91066e15e831f02620dd40cd874a8c9706e403080d70586134c0f087ad10a21e5c8d181168bab3e8c315868d0c5246ac2ea85e31f523e94117841d0d021fb441e884b0e62192a557cf6d1f4634e4557860903f63d72557c9951a71266600e80c0932b000c1f28f8923d23e8a08cc1191f251f5e0b987a9807a020a262c5e709891a062f38f890baa47f401c83b6899315ac0f6c5870b5104660f68680800f02d400383c702310a96003811283db09740f68fa084bb000c7d183e1240a3e220f6c2a51d4609747d18609037a3dfc3d48d39240a18a40f581ed23563e242f183791f523e943eb8083007a00ec72b82b71b7247f414a841d0286266426489948faf3ea47518dfb1eda3dfc63d81731dca067472b82b7031e0e1c14a839714d91ea67b682111efd097612e82a5854a47dc7d544c5896a475a16dc86d0fae0cc2152cfa30c1206f416f81ec84bb3e8c3048f7f04ba3eac8d591ce84bb3db47d18609037a3dfc15292050c5207ac0f691ab1f12178c12e82db1f523e94262803d0076395c15b8db9048a47f414a841d045e2abc55884c98ae2110a262cfa30bc63e947d485bd1eda3dfc63d8083018602e40b98db9048a009c72b82b7045e03848fe8295090a2ac2152cf7f042234e2001c003054a01ac69c807723dd00be8cf802e854b000c7c984c9098a01a47ae80651bf63db4127860100ce3a8c0278ee5054a3e8408ac14b02290a967b68dfb1dca3a8c0c7824f0c0246f40dc8c7b131204fc72b87a903c20af418e831f054a1fa61bb83948f530e7c3d487b10f5621843ef88590fd21fec3c283cf015e132c00091d30a6926264bb92131311476606b8145092a00e407751bda3b246f2262c4c5000547b61ad82b8898b13147ae91ed1a7147f62f385e523fa3e22909c37f03391326264920f80d21a028fcc5e30c621ad433651d3a3f2474a8eac5fd089a0f323c7c5c90d15132669c8f7f03fe3d74262c06f01a5000e7d1913100050ece0de882482cf059c041409d898a152426440039f26000c69c8fa307661e3c9078ea3027a020c01e8e57013a3e840aa8ee4813b1dd47ae862b1eda020c01d8db900823e24014800f0c02018c1cf9213079e1fcc3fc8861107a1de43d780d123aa0af48d380bf013a27ea8eac60100c606e40f0809d84a209b47d391d50139484e26585370a6a04cc2b592118b1216a2907c13d010600f472b91a3827e3b923c7cfa3000634e47c9878f076503b601a80d7092a03b208ac05d073e133c0c783cf022a1fd400388590f0a02ba3c7c78f1d4605ac4b3478fa3463d743008063241e36e44b3839f02ee05c40408fa11cae133c06b8031079e1fcc430878f01da123c24b84951f523e242f283c3874a0f0a907c03b0186020c7728dfb031e46f28d1c1bd0c1207b48d582d72345475620e86b51f490ece1d985d523a948361e680b323521fd28eacf7f0c5218148ea520b8b721a2a8e7c70b1f510ece1d986819eba48347bf43b39f26482c6dc83b31efd189631285d3044a1a0413443b3a40a3e2401a8609037a)) (q (ReplayFast.packedGroup 6 0xa53bc37b03391e5688f921d10ba48a474e471f9f5a3d7c0fe8f6e8227034409e8b7700061c7c42b817302ee48648a691bd1d3e016442f818f16ca29dc03486091cb247cc8d582bd056e2c6c2238f871caa3e7406b8039052a126408980ef22721e5258dc30714e129de42b817702e648645b28e9f237a217c0c7914d007601fc58d8a77088e470a53bc2b716ca3a7c8de885f031e453453b86050c5216ec381837d240e067453f830114e129de5b28e9f237a217c0c782e714ee067c911854f0a8e131c2984b1ba35617142e386030c0a486c1738a77033e488c2a78b1a96cb3df41ef8f7a963729dc0ce833b06660dd407082b1004e028458d846516760bc45b24b1b86162df253bc2fd14ed217e77083df1dc51c7e5bb800310be377c38f91971bf20f9c6fe817302ee46c49028ddd1bea381415b8df1052a0afc90a886116351c7e03591430e3d43ae7b783e71ed52bb6583811115d9217e06883a50076000c90c885f02e605c442192130bce0f0c1e080f300fe028487581bd004d3966034860903dd217e90c80d116ee000c42f817723620adc72c85e722fa48148f2922b1dc638fc76f8edb1dde111c15f829516372c6c173860523d148ae2f391e500760f041d2818f00fe028431485c70c06009c90d80e1067606744e951e59d3a3aac38586290c0a3ab272cc07f10be46c45bb8003243205dc15b919f23ee44dc0c78e59033a0dfc1bd81e710b9396672c83e923c9217e90c80d1074a00ec5bb8003220e210c907818f0bce0f0c1e0885f242a486a42fc571108605f442f807f00760284915802690bf171c46391ab10be067a915c48501c20cd419d828d05120e5418c4f8390ba3e0c7ab81fd1ecd3a7e75083df1d3d2eae5d59223151548a622384cf17513e7e26784d11f3d46ce40c87ea90af215c035914323663e2c1fa8faca44f165c6f1486d8a4e1c74247886ca44b38cc74e82951d55446688c8f80a44716240cf52219f2e3e543948f7ca43f3e542cb8ee2a43b3e047d682011ebd486e22484471f3512f625e87c0a43301ac896521780d6450a90ac60323d1484e7be83e71f01483e75283e71d411c7e6ff916102ee46c46fa871f1c0939667cb8fbb1cb2111c14a8a70a3fb31e42ad51f79d4e0fa475051ef9d4e063c77451e58e3e3e728edce99031e3b6a8ebce9d031e3b7a5bbcb7723ab00ec06845afa2ea16bc1e651d38bc6473e35a8626a3873d6c7be81f91ed546f66fc83df1bed447e88f8f7ca36b3e5c7ad81fd1ed545368a68f9707ea3e1a8d9c3ff07e63e325bbc06700062ddc8968083235e05ac7c08df51efa3b7c2cb83e7088e16ac5d551a38c561fd4346881908e14686306910ea33f3e0c1f48f7ca32f37fc1f48df8a3273dac1f48f70a30f37fc1fa8df6a30717e435883cd22f611c28b0cdfd07fe37fa5bbd1af00062ddc8b051698bc6188a8b0c067225a3b9c6f191071dc6111c5d484cd1de20b7c76d915f83f23b728adc41922d145361f483df1f19452e2f683c090a317e43588850a26f3ba41f48ee2a20f3b9c1f38ee296ef019c001912d235e441c2d5912d14562ddc2238df31bfa165c5d781f9099a37c416f8e0696ef0bb47b58f95070e165c1cb8b76a23f3dac1098f96a2333eb41098f6ea20f000c4218857240a43ae87583e721e73dbc0fc8f5ea1d73dac0fc8f5aa0c70e1c1cb8b709f570a544cb4e0386f634e62c490e2836b02140188099036a1e943be486d878617c470248679bfa1ca46ff4861888e1114701484390863e541f48fac90bf153c261485d90ba3dc40fc8f6090bb08041098f5490b3183c0f5485790ae3e541ef8f8a90af0fcc1f38f8690a30f343fa881908e2211e2c885368f2339641f48e5480131e44004484387fe0f9c7cb47e7828a1f9a3c0d0ef0f0120f6032912a84bb016c12e483b86fa457a0f7c18703dd03b60aa80ec907306f488f4837874a34e2324c6950c9120461d291b48bff0e7c2ff47098e0e1c2209cc15d027114f629e84268323060c0c841978306065a399c72b0e6507260db81c887630e741d843b7873a0eda3f2c2ef21e506660c18198832b060c0ca41938306064a0f0c1b903c10f3e1cf83ce87a30e7c1e845d987f217623eac7e50fa91e863f287a08fbf210c408478b8fbe1e2a3b9c7df0ee51d9e41e87668ff320f43fc4789907a1e223bfc83d0efd201e42b88068fff215c3ff47c990ba1f223edc8670fb51d964338764810f219c043480390ce200a3eec86d0fb91f2e43687ca8f4b21443d2481990b220623bcc8610ef11d6e42f875a8b6b211c2da45459076151241ac8370a8920ce41c85448fbb20cc2a247db906a1512198c7db06611f663ee83308ecb1f6419840098eca00223b1c76300111d6e3ad80088ecf1d9c0044fa98c02018c22383cc9f4f18341ea4fa580ba4752081c17502053e8e29491a085d30e9c17442bb874e0aea7d0c1bb23253e4e1d591829f13018c8314f7f8b0e465a3ccc3a90f313db62c1915a8ec30e943b043d780ea0f5a7aec3a522993b96304914a9d4715b488340e183120382113c1bf044d07ae0de81ea83d306f40f444138752104a0edc1bb03b507660dd81d883ab06ec0ea41d78376075a0f3c1bd03cd0efe1d283be85230704148448d875612320e9c1bb03a5067e0c3819e834b061c0d2419d830e06721e0c3a50781) (ReplayFast.packedGroup 6 0x3d62c790e280c315b421c4001800201a403087aa816303d4070405f806a456a000c11300c22ddc0018001242e02c46fc810310c237c43008ddf00be000c6f182e9136e0f3c09f814b0fea37746fe8819098a211c6fb862b0d1a1ad423984171c010ba626984cf1c0e37f429b85350ad61cfc2d441038162000490b8df91be22ddc6ef811300c23e243fa88191bc6000c4da814b05d237f2058c11300c22ddc0018103088e11bc0588e9888df040c001806116ee044c000846f0006111c058c0b113690ed62ee83b488df3ea43fa8819088e1e14174c62b0a6e1a34174410380c2000c5bb81130002485c081921b0c063d6c63c8ea11dc6063c23791ab02963e747ca862b0a6e14d435a92230ad63e6439a87311525040e00092171eb62ddc03081131d4231e4771818f08de02c65d4810f021a2d6c53b8a8a800300046f88dff03fa37ca000c00316ee044c90c886700b20184068803b236a45c47c18083088e26d40c7813f029600047b08f5510a23d7a000c44700b23ea43f987f5105a46a405880b50002093c7b88e531ede040c7bb85d70a6a19e424783b51ed111be4bb8989033a077c1bd89a085d31644238411380c2000c08982e91be201a488685fb23790ba65bb81131bbe149c030800300be0ba490b8df9237a18042f38791082a17dc29b862b23d2381c2c8868d0c06134c43083d122f611ba174d1971bfe461c17491b11c0e1c1c702411380c2044c03487aba3aa020a2fdc0410105176619982ea822701842fd92190a4e2ddc00185370b22488c08983df0bb203443d587f71eb11eae068800307be1eac42f8edd23d210d43018eeb04ba3bb23d5c60100ba000c223818f0fee3da412780b512f246a43fa87ab07a2043c0f047f78c5647a421a87f18c061b0a3c8c0410cfb179c1e045d9888e18ac3468e9f1d3201042f391e90c020f0430184151d5211bc12a8815109a19f2089c0610a4e17ec3c885370a6a15ac5bb92230c5648640018ea11eb63b8c0c78f6b049e044c22c921b0c061ad42d491ab23d23e642a88f9d0e6a10e43988a9c8227063c02c862b0d1a14dc2c88003022602d43c4885312f204fc72a86791f0e105c7cc85e30d6a176433e8f9a8f2317ec90c8b7700061e4474e8f5716ca3df48eb8edf00b201042f38447078210540688f67086a093c7c286ab0b36044a3c8c5fb2432149c0308b7700061fc48e183df088e1fdc7ac8edb236213140a487908fef000c22387f1057e1fc400187f710be46c42628eef056e38fc0a18faa8fef05240c7897914ee268a3f8c0031d423a7c7448447236213147199225056e054c4cb47919eca0adc7d58e508bf748640018b7700c2149c42e919f23ee44dc2fd84470c423e5a2fdc18f0fee17ec02c914d23621e443f88435232646d412781fd016a3edc8d4825d0fea1eac7dc83d103c2134c15e881b1f791e460c78059229a021405887870f4a14dc33c85910f2204fc0d8481b8c1631ec18e86790e061b4415c45fb8bf618047cb47f79eb60fa47b047f19b760fa46db452780c2000c3f8852722c237f490b83e71bf11fc642b80410f2b01a404145f78c0a18a22ecc5f70c51149e0018b772432210c42b80410bce0f0420a920f220e43ac06884350bb20f9c7af8faf04ba149c7d845d9831e01640018f5b243e3e6412786ab0226486c293c6030c51044e05a846f0f16206a030c11300c205cc0bb85271bba378c6fa8df3070e17643ca8dff0c1246ac15b8e05052a0e5c58f47959bea084c6f945d99bea37cc0fc8df08a4f01840bb81732432044c5bb80030bb21e5422385270c1239648d582b70fe22a2c0c78e3f1dde2cbc14a91d68fe30adc9128b2e8a4f017400184470a4e1fdc7ab91d70fe23d9a3fbc7f7031e457c8ed47f7951606741bd837516b60bdc5b847959d4239547718f7d031e470c3048e5923560adc7ce829514dd17660bb8003223e111c2ec806916361fdc3ca91d715151e563fb8a8b23de063c3ca47f7833a0dec1bf81e68bb305dc7c142d386ea0672030d21900c237e45bb8ddf1bfa133c08980031bc6165c2d58bae80c3018490c811316ee000c2ec8e59106205c441282d3088e21b43fb8ee71f6a063c2698a8e90db3ab45d44831800620c4223886d0fee3b9c0c78a8a90db3a2474e90631d3520c67508ee31efa3dac0c78387072e29ea2eccb770226486403080030bb205c4169844700ba1e143fb8ee71ebe3dbc0c787f19f52093c3f847f7a452000a3c2c4471d123a9474c859723463ea2169cea11caa3b8c7bd818f0c0a46ac8f48629013a3e747c385bb09321c0c54682d3033917662ec90f31f01176600191c32452149e74e8e9903f23a6a030d2190226034401d813d16ee000c2ec8ea71bbe37fc6fe8df90bf2133c03083cf0fee20c4913886d0a4e37dc24987110e52381470387851be93a9e2ec921902262ddc0018ea7104a3dec2238ba91d5a48a42698fb49d5b3a942668eac9ef73a847ca8ee3243e3e7c0c78baf24462a3a753c00316364884914911896373a7475382131d351e561098edc8bb3486408980d1007604f45bb80030f2a05c458d8ddf1bba378c6ff8df11bfa37e42fd8063099e165c1e787f30fee20b441885d910da37da58dd21902262ddc00191b510ce48a438f48679d323a9c0fe8e9a8f2b1e544338df48f2b48640898b770f2a))) (q (q (ReplayFast.packedGroup 6 0x15bc1ac87390e7617ac33685cb0b9a14f25b2c37307292b56252855a89bb0f1c26e4ac7850a0b6a559c585156501ee521847700f628f24cec0bf1a7121ae29788698ad6169a03dc07b14162854205899d08ee19bc03d845714ae191c2b4834f050a0ddc2c38747084e182c17a86d90e6621a443587c9100e0a64212841f045628cc1d78a49206615ac8998ab38a52169a4cec62b00f626741cb476d8eda204a4cec377063a2ea45598ae30db22b5456388e7084e161c3a3860b133a14b43d68add22660f1c850499d95662b8c36c85a70ad619cc56b851b217d01ee1b8862b1b422ebc1ca8397066e0d5c1ac831513e611dc4ce8a3d16ca11dc69c89db0cde28cc5218a5714162ddc03d8647038a098c0f18d991f6e26ee01f8082937318440cd499d8cde26744dd89c51372260c36c81c50c8e432c7db8ddf8be607526eece251e82063c7674ced8826156a5d7c62b08ee031c6768bae9bb7012c8a54dbb8bd61bac6dbc5c90cd136861b883118622436a676c371072a0e5c1ab8359062a19bc51989f314ae25bc03d86210c8e36625d7c47714792eae02481d2975318845634b778cde27cc4ff8a3d14ae02b43238e2896cb18845194b5b80ea44b233cc3710cf12cbe2f48b1f807e075a58dc06d21c92a4e4c483468e7f01bc39f4a8f896e44ba4ccc06d133204ea546c5870e8d2a2e038885a94f71ae43134a77808a03521dac4990769139e03784e694df170c3c749798bea25e24dbc2c921fa13623d7c0490f5d26d60218104854b063c15249a38bea013442349a180e64522157c0490be60abc0ec4997808e0efa4c5c08b0f31262631c8226930317242dc86ee92f301341e144e589ca137c2ad4977896a1d8242cc5e7106d215e0268850897b012c25e4837808e20da40ac4250f87201c41947af8bd21e2615381d888df01d4898440d881a18f21e8c60705750a062b7873a846b17a431441e18c0e18a208ac61503d502d605a8da1022a3efc1039034822b02d46d081151fe207ec81a4115816a368481a8215219a17a48fd40b5850200ec08a881520c205dc81a8083235e013c035806900ca032476c90a71fe238bc85c8f4f0c02093c0f881fd088e3efc86680b50bd21e248d4862903ae1ebc3fa8603046a07841e88267021e262a140c8571db2376c08a881520c205dc81a846f2172031c7178f4f010a01640c78859001601ac03490a71fe2093c30080af0f1207c40fe87af0f863efc86681e10bd218ac15e81d70d1a0c7c11483850501216623790b9022a205483081771e9e031c71788571db2376c81a802f01063a1c01f813f00663efa237c457022a2054830817708de01048c0446fa06a376c42b8ed921160e7401a841910b238bc042805912ee01ac03490a71fe20f7c223846e92ef215c76c8ddb022a20548308177206a00bc0418e87007e035c7df81b704561d6c3bb809a90b3045440a906102ee215c76c8065005e020c7a78e87007e04fc42c8fbe90af045481a91af007e215c7df4815902a40d4676820503f23efc3be8ff090db00fc8d74867904220d23fbc5f303b11eae143837905c906be2a384fa822b045403581af1f7e00fc3d581d90b6e44aa3d5d035022a01ac3d590cd035e3efc01f87f70105217e1ad90f48fef084c0fe90611fe20c4c1d947ab87b204522d9c0a70879165e08f80e0822b165c2d990a7035e3efc01f90c5206a33b42f481d906b61df47f8860100c604541f083e7211642e46fd80c7019211e423b8e2f1bb643d4313824f010a180c868844d01662c248d4850d0fea0f4208acced035e3efc3be8ff1007e40d408a8e2f00ca020c3d581f920c11eae85390c502d63b6427e84cf145d04568538ced035e3efc3be8ff10c0200fc8629035049e3d3c08a81f91db241843c2c06702d6020a3bec03f00d22142360c5e903ad16ce0d78fbf007e43140eb85e90be61e148664597a19a06bc7df90c50e3a434c394839920c106be86281af018e42e406181c3048a40d46ed822b0d8216cc2cb46c180ca216c89890352172434434f90cd0d820ffc56341afa06a06bc2cbc8571db106be71790c5035e42e47a7877d219a1fdc2cb83e70f55165e2cb818f02122eaa3fbc4470f551df67178059035e42e48628f4f0b2e063c084903507fe1df4853806b175611243fb477d888e460a2d9c109218a429c27e84cf07ce2b120d7ce2f218a40d40648ddb1e9e052c019c18f010a08ac0198059012e1ddc3be85b30f4a02bc13981ae854b01642d98793054a02ba42ec54f0b49216622b908b038640d46ed8245087a08ac20c898090af08240f88205219a3fc43ba906090a318242f48847a3e607ac0ec884f03ad210e2fa81d890630d5c1c8833d048d206e2fa81d6903300fc0e948158e4a43323fbc85b21a11f3601c839d01ae00248ec47ab87b2429a3c2c71d21a5110e3e682c8887b10f42a58442876300e41d8473f84c2183c88b424b81b2092c8c744e784c22162258c4b109cd19e618a83908bf7105433445af806a10642368817102a20b48b985ae8bbb0a3c24145d7a38a3e92293c5c10cd102d602c80b480bf46cc02f44718bb6021401a822f0136442c8ba446f849e016c0428035083202cc3c185b30ef2205404d827b08d90f3e30191d2816b063c05a43b1892a0ec2174c37d068d0b3e2b7873482270b3c09b41038706) (ReplayFast.packedGroup 6 0x320410481f1192e338c8bec60903d545ee2a685590316062489f8441117e00fc19c8345048e45ec5e981fb17f607ac3048215180d45ee0c58187045e45ec20e8aab223a0304470511d8aa60cfc88e81eaa2f72f940fd8c8903d6182410a8cc2917f22fc8bcc553067e1d22471c8e322f23022471c22b045e31fa470c8e104a6093c64b48e18ab2154c2a685571826094461248d18316061c06048bf86720d141238559031215340c588bf194e2ff44708c7311a210fc22083a5004e06f464285c70b7e07dc53d8ca491a331cc11881890316234420e8c9d074a009c2df83c091c30ce41a2824711bb06240c588dc917f45ec19c8345048e06240c588bf045a08bc46e8bf891b30f7c49748bfa2f60ce41a2824711b215640c4854d031645f422088bf11a22304063918711bb075c0dd85bd004d23460c4818b11ba237c01348c19182106c20b8c009183301420e8cbc917f0d140c4833f0316061c13188d11182009c47088bf231e2372460c18711c6237c460918f815a306420e8bf2a30f461c0f8820717bd461e63881fb17b946068c0820903fa31c28c0cc7d03e232428bec339068a091c0c58189074a2204013517b86720d1412388d90312062c64a917b004e06ec8be517b86720d1412388d9192a45ec8bec1f118fd45ee2de81d691b315640c4854d031606f401383a50b7a11048bd8c0911b2075c63f48d9874a331c2de860f0456237c20c8cd711b229ec67048d9874e33441d28cc707c623628bdc54d0ab20e94220917b045a237c8c0917d23070824603517d8a9a15641d28441045a237c8c08c01082e45f46025181845a0e9420e841b197a0824661917d8d721aa4473517b8b7a0e948bd822f11be10740eb8c76a2f7075c5fc48d18312062c46888cf004d45e61168bf8832704340c951658ae60d748b249a38c2a01dc4d15173855207528b0c64f0cb2174a8afc5ed0bd612fa8adc6370ab504b6095812d004d453627e8501090214e28a4c22304d144e61d283a9087144de2b08424a25f195c32685d2a24b1b8437285d2825f0dec2c6812f0341448e2e185b70ddd441e1bd812303393eae2c68125033d3d8e3b5882a9d6f163409281a09d5715542a884fa9d4f41cc6c683e5211d3a9635b91e69d430f7c1fb8d668dbb159c36e873322f21bda74cc63308251bde23f850b093d096612c89cf0dee3a8269fcd3f1f6e080c7b14c938be6076a5b8c58b0e8d09ae22d8b7084cf09ac19e826696bb197421c46f784b21bda598c47f0fb92b263428b008def2b2437b4b1988f623c2580c3810e912b2650c89b791e211ec75348f18ade07b2449c5850a5a169237bcea5143109664e78fab1126096437b87e906b20d545198397062a0bb423d85ab0a5e14b40bb816f0ce603548cc88f116622cd45998b190dae04447558d1b040e3ada478c9b714211bde86686f714691db618a83968def1d3c51841e98c2607a233cc3590cf10e4e1ac873a84b3224c4e78fab220e096446c88d70e9a14f45644259a20e1a340c18e990e9a19e45b2862b11e20dbc138821b0dee2d7430e81df06ee109c1c986751eb21db418b8c9304b22cd237bc68d16ca15bc37b873a91e701bc0f346f786ee109c2c386f70e8d23c658088f111e614f288fced1031e38a274cc3591d31446623b85aaa2171f2414c51078eaa28c287dc377072543ce2c591568edb0d4c51a425b84b61db422950db86e643e2717c27b21f52816367848c9127273c86d8a05112e224c29e8e98958f0d545b24a05939e3eac86d8a3308f616ac0c189e7112e224c29e842721a61fa40f68a350d0a28a41a483550aba15ac39589fb0c8e2814717853506de086c3998e5710c62b1c50850eb815a3e02872c5ef03a9436e4b381a91461095e0ef8256a1a711d42b681ec956715ac55950d1850a0bd414c50cd86b21fa2865c6470ad21cca212c40b084943162c285a8a173161c853c47b0b513eae7d589cea117020406a50638c6217ac334506188ee33b281ac357072940ce18b83969f5737c47d58a189ddf15bc1af858706fa1cec3a387490caa3bba700c35f1c013fc623b856d0b493ef60518fbc9d5b15bc7564fbf8c12188a7dec09f004d3ee63b584529f6b154421f4fab9be23a847d5835f1d4926de14289b69f6317b41e14fab8ea21d5c51a8e0114653ea63b8807c936f0db4281852d0a5e28bc516858102221bd423f89b69f3f15bc39c4f9b8ad614bc7564f8186da160408886f503320b247bdc7cf0f393d6e2f883c09eb3183c0f44f578d0a0e041328f4f80de09a2777c60b020d3bb624280e09dc707d47e44edf83c602f41314ed98b0a169a756c5870b4d3aa623d85aa9d4f1d5c5194ea58ea228d2750ca19035628c274fc583015a066274ec5ef03b13a663a68a349d130d5c5b24e87890213e23fbc24704861cdc05187f6858f077c1634e598b5601ee23d807a9cab161429685a69ca3102c2294e3f81f60ad2719c06f004d36de2dd8db69c5f1b5c36c8b309c0f01940604e058f7a1f42700c56f1bff197c39d4dfd8cc2029c1234df9a246114a3ecc5891089096614281df0fb21ef412c4df786b22d924cec37f133937d630883d480f701ec6f8c3570fd1378e2c18111078e44940cc4baf85720d04121478f86ee161c3a391c10c161e3a5d4c64714ad01ee03d8b7786aa1fa203dc47700f6)) (q (ReplayFast.packedGroup 6 0x2f4e42480970d76178c1a2833f22f63efc1324849812e1adc42485e322d9212604b8bd30bfe00a45f5863103f6081c1088c9118fa32d40de860f0bde237442480130ba52f4e04b85ff068a0ce41208be50d6e17bc5e98be9830e09646354be5812e0ce41a282410bde1adc8b64bd38316062489f885b0ede45b45f5476f8ede0f948b68cce8edf45b466145ff812e0d140c48339031617fc8bc876f17a644fc12081b697a7216c5f283fd07e22f4a5f2cbe707c62f923b7d1790bfe32ac5f483e90ede2f9a655c5ff22f2100c1f8876f199532761a2833f0316061c0609127057517fe01482150bfd18561a2833f0316061c895861504ca44725e9c85b197506de2f681b68f6312cc1de476f9516033a2ffc18704b22f6a0dbc4311d4902663189184805300a404c8723194900a604c8ca519462f4c6558c9f00522f8402081b7193900a6014820f042e0fc4101805718e6326c6428049023230b4656876f027a05bc62287b10bfd1dbe02b8029030e463c622876f0bfd32ae04c8ca5195632dc5f04cab97a60264652803f18e607dc6554cb7840632ae88d8c849933063c4af4c658312061c27681328c97072c120405580ae01540298c9f190a192c6224bff842e083c64d878918e52f4e5e98099194a025c6328c9d031606245ff8c99004d2ffe04c8bff194932661d38c9f036f0f8c0db4c658bda303621883c097a70264652818903162f4c0138bff837606f45facc7303ee32125e9cca117fa15642a683a5193a10ec558c4191135236620c88d88133026441e88bf812e178c3118553067e1ad43a4483d8312062c8df46c9868a0cfc0c581870c06182413280c08133025c04c80e58d7618aa04cc097013232742f181871942078464f83df01c918962e0867083a3178c0e1c6bb0c45026604b85e3009a0104639809917c106de0c380e584b2316204cc1f523f6321204bc8bf012e026464e804d008231cc5f0820f03ea32949028c848133025c5fe8ca7117e0ce41a282470ab215341d685db083a1104072823118e6012461683ad0a9a155c04c81d50be632ac26384991471026601f8be103a202641fe83e5194a078464f4099807e2f8401491750fd61fbc3bd8773036e01f40028098836f0124616803f17c2054462c40e58a9a15641d68441012e2ff4653841d06720d1412389e8812f22fc19c8345048e15642a681c318121b242208cc70c4a2fb401f88e3107a334404b8c23018e335c20c83df1585025e668803f18fe17840db803d187a0e74014808500ba025c04087770efe25843ad87a701ca072241ec85b038622fc3128bed007e20f463f4033827e00ca41ec345067e07c41048c9519c218240f5883d04d123060c3885384b231b2312c1c306720d1412388bf0022004c312821519c118961038c7f0bd215641a2833f03f6084464a8cb70c1207ac42485d30c7a139c31246c9809a010463f8471840e2fb2130c0850135070e2388339068a091c45f86c9118208bc2ac854d03860eb420e844113d1070e19c8345048e22fc36484711562214c0e180cb11a209848c34ab1918208bc020803d1562214c6198c5f010225840f88205041204fc6448caf19861dd46244ab18a9a15640208441045e464a555c6b90c55236e63283e318d523065e98041007e00f44718bf90412301c30191ab17ea2fe460083390a9a0d0c2ab8c0d0572131c558447188e21b245558215180e180c60388bf0022004c19c8345048e0cfc0fd820704222fec5fc88db03d617a44604aab91a209840fd8bfa88e31b2445f8aab17fe11c410a8c2111a209840fd8c9088e308542388cc3009a320e1038c7c88e30f942384bff90b608546674aab955601e48c3822f117e0ce41a282470ab206242a68557031644fc02485e9088208445ff9173098e07ec6448c2b1932107424c8acc97ff07ec6434aab8d922aac0c5818704c20302555c079019523062e4862488e3107423848498686155c08c919e8d9322fc008801306720d1412385590aa60cfc2a683430aae435455582651182081c10a821111b61b246408ce3109232e246dc3430aae2fe46038bff109317a4304811923451b262a68559117e154c2ab90d5068a0cfc55582651182081c10a8211232e110413480290022004c19c8247045e1b2442488db083a0f4465d4c758bd2078246dc22f13d121268c98cc28d931b2466185db0c9210741f2875d909644d48ba46c98bfa0e7c117862f0c12320c63a8caf0bd2176c324841d0ba6212446d86c90eb9320e30483430aae1dd408c8c830bd2468e2e9919fa2e61b4a641c553078a155c2808c771882320c20e84d3159d465e00880130686155c0268c7d233e31d2460c345067e2aac132854d0aa615642ab90d5117e004400983431182465c1d68853041208145f58be3233f18242f381190ba646ac369519791822f4c1178339068a091c2ac854d0882464c5f248c186720d1412388bf067e2aac13485590a9a010401f844111c6031c46089e89563126414b8ab0a32710744f4485390a601340208bdc90a72f9401f8c768ff31fe4429518f85aa469a555caab22f7062c0c3911d8182032a555d17b15562fe410481f1180e45f45fd4aab8a9a156445f804108820ce41a2824722f6463c4718041232631dc20e8aab04a244746385193808208240f889e9083a330c8be8c88a31f) (ReplayFast.packedGroup 6 0x30f414b8a71120a063c3648067189d033651b80cd1812011c224806b0c0111262388448958706240c581bd00ee009a51bc81708ae15342ac843908e2033460480d3068a0ce40c5803b113b090c0544471994e205c63f80cd1812030c23848179182205c5f683eb0806334463a8ce0902f205c0668c09008a01ac66883e907be338466386c1014e1e4240bc0cd181201140dd8189031644fc01383a7198e0f7c668444988ae034a066c8c1019a2fb404a8aca819b03346118095158510fe0c4818b102d03360668bed087e11242238ce9132a334221fc0cd17da115c2ac854d012a10fc44e806b19a228dc663806b19a2061c63682590f220fa46704a3788320f7c5d3489d819a2fb422b85590a9a025421f889d198e106451b489d913a1b22577c07305aa079a565c4570ab2153421f840307ee338466385e70782002c04b40cd80f202ac04a8457019925a60c38a1d13a6069c4b44ac380ca025a558c00b0181250e8d99174926332941f88c9e922b00a461080cb08da01ac60c83e3183523ee47a88f78892111c66948c7918e24540d58942822b01dc08a48f58ab2154c2a68557183a30942228c1a91bb30840fe8c128bff316463581fd18ad03be0778c85042a3242077c1fb0406329202fc02900160d1419c805f17aa01bc46e80ef048e17fc5f040ef91ba00a402f8bd500e201bc03685e317be2f841a2833f079e2fbc13282510bee03ba46ec02900be2f540378bdf17c207f45f540ef97b22f7c5f38553067e0d0c2ab8bf105d6140426982c315dd002600480ee8bff1b048c3405f8156032a014c0970bfe017c2368028917f0964441c8bf11060f8c1fc8ccc917f32ec66183ed197d220e45f8cce8b5f16f42df802688db17b40208c0c805311b401488830bfe237401f85af08da00a410488f518aa061c12c48f5a302446c47b48dd8b5e00a40c58189004e16f41d3846d0bfe07f41048213107a061c04188f504b223dc0ec88fb07c6322446e8cae91f7322c46e8cb091ef082447b83e318f123d641e8c5518ae316c0ec88dd862647ca46dc8db18bd16be2ff88dd0d9216ba46ec46d0052220e0dd81bd230116be2368c0700be17fc0148097068a062419c818b0b5e1adc0638c2118d623d41208c7d11ba08ac61d8883007a009a47ac34503120cfc0c585ef007e076441e8027116e09d413f88851122098c6d091f291bb460463e860f040a00cc65a89a1189922fe1f08cdc8b5f11b42ff8029012e16bc46e846d19c600a41a2833f04d2308412988be91bb017c06385fe917f11b46718c0700be17fc01483450672031c08a81eb1842333c41e844d007e090463e822b155916be6718cc3068a062419f854d0aae062c648826504a246040fc85ef007e076465a802707320a9c67284c71876126447d446d80be039404b405f8b5e017c27380d080bf22fc2ff85af037a00a40c4818b00be335423683a7004e00fc104800288db22fc02f8cd50bfe16bc0de86c9197a061c66583e304b2319a02fc5ff0b5e06f436481890316017c01f8027074e23d446e841908da228246ec3a711ba228247ac5590a9a10ec44d405f805217fc2d788bf00be06f436483450672090488d85590a9a10ec47a8acb11ee106449848f79986082463b48f588da237420c8ac307be0fd466748dd99761114664405f8452229402f88f6914b00fc46e405f837a1b2447a805f07ea301c1158c7c80bf06f402f911b1149017e36488f500be24c68c18bf880bf08ac20c8c7d1902017c5f448f7980a08ac00148f591ea3002470c60911a100162228419000922fe2d78609117d23462f186288dbb03ac36e48cf98aa081462d48a58ab2154c2a68557180608ac8fe46158c62478a2d7c0290b5e22948c085590aa615342ab91310c291b260c4818b074a01040134615991607c48fe4601907a44aa2d7c8a500522ac419f83450d92098c2ac88d10672229412085af0bfe00a404b854d119e238421d8bd3083218546388db9182218042238085049e4832470c33f068a098c46781890316010401388d7126208ac2238c10919f06240c583df17a6010441e80270b9a2f948ef88e1119e23dc115886097a731dc60c8c890456111c1278aac8d9322940148bd30d9246025f2c33906860fa41f38fb118fa337425984b50456339461d82b9052e234a364c0970bc61b248e74bd3868a0cfc5f24ab197f607c45fc48f98bda236602083c091a3236419c8345114a090404b85590a9a0e9421d8029067e234447c826491eb08ac63b48d986720d144528241012e15642a683a5087616bc014833f04c6236447a88e111f347e48c048f591ea23e420c8447183123665fd8bf3088e093c47c48a58b5e062c0c4913f0ab2153421d81bb0bfe00fc01388a50052025c0c388d918020f7c5e948d9831606240dd803f004e20f489f85ef11b232240fe8629198522961d38c03156232ea40bc1bb007e009a2d7cc8d0bfe00a40c4854d0aae062c0fe81f103f233540018cb3037644fc01f87af0732009c65e8c3719b6131c24c88a488db2fdc601400587be00d423685af102e00143bc809a97ef11146054be98d3e11142364bd384b22fda424c5f709f517fe2ff80d48c2b08ac56145ff8bfe212430a45ff8bfe2f4c5f580290312062c6558ccf17d6330c1f28be8995b084465a4caba27e320a5f2c26511a1)))) (q (q (q (ReplayFast.packedGroup 6 0xd142a9833f0aae015410a8ccf1876301c6268c21005a05041a1802b023209a4671850119ce094c4294343810a333c2f783390a9a11342238ce319aa18c435b87390cd21054218809b0ede1de47d44055887e017c07780cd0bfe00a403785ef0016075c11486c103b20aa41538073009e0ce42a68931193e305402a8c2d17fa3114042844d088e00b40a08ca9194201f431886b70ee21de439c85fb013503360668ca5041e31ca066c2151905017e21f80cd00be2f845f585ff04122f72015c631087e0d0c2ab80ef0c1e1b044d08055042a081c6678c21189a31f41cf80570bde17fc0148c070036002c0158085230a07640eb82a7055208a461d86d301ae1fb412680b30f0646a43bc875f0fea09842d88601082a37ec6614055887e1b044988c45193e329402a820f0bf231cc1e685ef0bfe1fec0148bfd0ee6002c015807d17fe050461646c18d82085c10a8c9a8d8332b465245ff808a20f221fc553067e0f3c3a44119868a0cfc3f68f4f023110ce8c38c8518e607d45f043918c420962066c6c100fe1b04035806900ca230419f80cd06720e4444e89690866205c21f85ff089a325c1008ce2887f32d421f8c9a88671b04035855300ca2274219833f068a01a413180cd06861b241708557030e1aec8b486050a0221246238c17190e32c43d88cb89093154c36486c100d6155c21986bb22d2181428088c1030e096419f80cd06720e44032896900d2212460981f918292276460833f019a0ce41c889690c6210cc35b88c1067e061c3608065068a01a4131806b0d92154c2ab868b0f9a180c28082590d8201a40328817086611b403580cd109232d465883e3195d2126360806b00d21b2446081870bfe21241e3818f029225ea219c33f0d8201941a2806904c601ac00588c1019a0ce41c8896901a220f4219889d0c2a23ea44ecc8d196607e4650483d8bde08f40eb46c1805200ec0418029007616bc41e88a511820cfc0668339072206242a9854d0316061c4548027037a10cc06486270d821ad42d49131118e227447a88f7089a3362454c02911820cfc06683390722061c1d380c904b2227445483c7114122a62a688cf1152224c45fc891035622c244ec0cd113a32c2364c8c10312062c0338029007622944708433037a1b2401383a707b6061c0b688be91c3019c014803b0b5e20f431448cf830e21fa460c8c118ae01a40668c590052229446748c1819a316c0fc8c58913b15642a9854d0aae327c0148205114a47f2424cc4303f231122ffcc8b03f2327a21fc21303fa321a066c5530aae061c066817702d6245421f81bd02321b2427d88e1221a220c12c916a887f03340b581770aa6155c2ff843f0bc6212490b443f922a17fc1d3843f086517fe48a85ff0d83030c01445ff922a03342ff85e30bee020441e91690d6a238a2ffc0cd0bfe05ac2a9855702ee13e448a81890316061c4828259110611b489f80010d8223041f3889c922b01fc0664905830e315c6488c8b191e0fb412c48e3867e154c3a547b184aa11345768a66819b0d1419f854d0aae0334471806500d201ac0338263188631146078c4b03fa07c41278c4d18820f3c59787af073231443d88c2718a6131c2268c4909322c12471c02911bb00ec04148a5847a2292066c0cd001600ec01445af8312062c2d748c199ba07dc647489d991a07dc66a40cd819a042419c833f0686020c03484330bc617dc1758395063d214e2698b06886746045fa8ca4819b03342f7843303ad205e46e8c148f9b182c34547b18f2219843154433847a45fc01440cd88da0324014806900d610cc2f781d9054e0332219c0e5030e17fc8c08259194a321421983e30d810336064802900d601a4063846d0a9a155c2f7839903b2131c06687b1185630b40fe80e518751ec608485530aae061c29a85010bee17fc12c813f19322452066c33f068a098c014804f0212154c2ab84f9019a06e43d88c391946307c634824f027e258a3d8c2930f62306c65d8c35180602143e647b1830e1ec46198c2907c209623d8c4cf028a25aa360cccf03ee31e2219cc7703ee330a066c5570a9a13042a9810909f2323c6458c891856133c24a81451379025e0668cd7012e002c2198cc711821ec464a8817184601c40328cd117da0fc467088530d81205e3d88c95118210cc66380970016033466b834506720cfc1a180ab102e313c033807517da33441f883ef19c2337c42c84c5238e30f4675885318fe092415c8297194e098c12788e31551214e42c83450672091c40d481781561ec464a8433198e025c00580cd19ae0d1419c833f030e205c5f680c9194e098c1238c6d049e206c0c788e314b1205e3d88c9503f6329a3d8c8c10866331c04b807700d233445f683f1240a3382219c18710a610cc5f683fd07ca33846688c75012e006c0058ac3192a1b060fa8c7e8867025c0058345067201a40358cd107c6338421986c1048e03340648cd68867325463f81f1194d025e2198096889317c43d84433889233840668cd7068a062419c818b030e03245f68c6d04b20ff4663913f008e10cc44e460187ca0f32238c4b30ddd11260668cd708922fb48988cd1030e00a442c8cc707ca214a224c0c9012d03360c38c6d04b211c461180cd19a2111c2248a37102e31fc19c8343030e0fa41f38ce119be46c42628ceb0572) (ReplayFast.packedGroup 6 0x143c28c89bc85470a8c44e42e9850e0ba265cccb9197607dc1078d4a997734ec1018f5e99733eb46ca81f51fc9205e1ad80470096205a65bccb71f823f2410b8d42996f32dc6ae82011aa532de10181ff1ff132d62e1848c99670a2407880e0996317a42fb4a37a1ee28dc1a34caf80d6034a656c253049e3bea655c253049e3fa2654c2552049329e2e185b70dd13286531826d14b5326e2918c9a993f0bf45394b738a3e14645b942c786d60b1a64dc51913553266139827914b1238600a88e0992f173c2e28702992b005c005810499231604088819885230e0c1484bc9830e03740d24aa38f3e43948cc843c94cf15cc8ac873892fb25f453342f386da0bca549c3c101390d2e1a58bc9168d0d2e36c834a81bb03741a3497d954625f216ec01d051a2a4a06ec2dd01b9323e0b581a0991b18847534c8b8b161d22467d0ef119e156a612d18b0e8d2cfe6ef90e50e690a460c390f71849037606e82908a172cfc4cd850b16850a463688290989f0db46274c89830627621a5c6d7167d0a6e1a5829a990f356c6ae83ed1aad321623f83af09352f7e07586f685e71e743e782f28ecb086c1a7876485e70a141798bde99070d7c1a34c818d2e3c2263fc2410c6217bc334468f9e163c343478f0897ab0e0c0c390f717aa1cea63ec2f305912f5632a8bd497931b6c5e4436386be0d8a63cc0eb148d2a9632e87348663442c19849898eae2a920eec1dd0156098a12fc25f13112fee8b191d121ae1f32170c26303ba0b12091d10702462fec1704c77848231c62f78c5e98db0a341a34c6784860114632c5e903b1317e01f81d898b71f1c14c4c57807a03f240dc36d103531562db86ea98a707a47ac874a98a301344214c4f822216041648f7b03292c7600a82268603313c58e830116a9313e17882f7165131361d583a5097d312e1ae8ba690931a1c4244c49801603fa5f9c35d0dce15cc39e4aa995523122188c37906212aa65548bf298932aa45aa4c478bd2179415b4aa3821e042c5514c458b9217043814c43837e06f41324c418b161d2a61ecffb1ece08c46df4c399ef60b120ebc2b11746075a61bcc3500e6098a61ac26904c630ce30791f2918f2f4c4634c2d8ae244f2615cd2d1a3e07dc68e4989811a2622613c51d178530962ba91510ca62f525d1c2b10be60ad2463c8c71745308e40187970842150424d4c21807a03fa60fc4530a82136260ec37521f1306e3a88a5498331bd423f850902221362479c1df11e5305e1068fc897f72fec1724c158bd6179435e4c138a8e1302608c58f21dd2ffe3018bfe8c031bd423f85810c01303e6078f711dc63572607cc0f0406083c7aa4c0780ca01a41314bd5a3a2458c2c7860b17a926be185830f135d0a7e1ad829f180d303e69981f71a852fc61ad81cb17e1269617e830f134930361ad86e50cca1cda605c211042a07ec7e74be383f2351a360c6c117d62f841098be298130f8c6bf4c07846e0d1a602c1a100da438a601cef31bce09547864c0180ce04c25ffc6050e952ff61a0824097f7184c03781ea97f312342ad4bf78bd60ada5fac067026d2fce17f89ae97e300ec12048f385fa23ca5f7cf5903d21d125f6c26904c6183c5f4c06923e52f9681290210d1e408a4bdc38112f52f7e08582c89073163c1c188388657163c8b191d10342438c33a86f3021202ac1954bdd869a27c24bdc6890d0e25ea5ecc66104892f4e3a88bd297ab43bc0834bd38eae2f425d3c65d22a12d9e2a484f8960f05bc0d04b05838228da578c41d20712bb62a38fb494d708841a34121824229aa565c189051243a2479ce0b11e63f02561c58f10892aa618682f9134920e641c806f01e929e62db920a92fb2704088897c94e30684878813694cf26945b3810d14f11b4e14586d2946f0a24013497b86b643a487b828b0ba520f637f883c92d30994498826892c70da41b28a78920b0d9c482493180de47ca48ac68522c524161b28af091f70a2c1a348f78b7616dc3814817902e0ae247ac34721ee08842e948e3a1be0e3a470c01d026d233e36785d2918f1d345d048c1811a089a454d1d10f9a458a452c1cb0489227614f834690a7163c1c1874a90931a242e9483d8df6174a419c6870819206e08885810329205e1a082488ff70db46f147798ede1de22d8c5790b611b761a886dc8327116c89b41858b02064a089c0dd0225021e0c280868feb01d463247ed86b243ea1dac03907691eb61a990ca8cf70e9c3d6462f86ea34e22fec44d0d2a17f4129862f0cf51c4e82c87070e261c4482b47b1874e2b0a3cfc04d10350a061ac82808f0701347d047798b1e458c8e888450c161c0a3b7c3751d6d1d7e2c4852f0b4d1b266fd84350481199e2c3919a83230db417f810b03221e7c3ce87bd0f9e0caa300d155032917ee19e8333048500260428031001117e62c0810d032916c628290ec85c3048c1bd82e0887f099413480891c650d8e3339150865f0e043428744832f160c3a3874306c619d46fc8196833b0e0c0ce42cd8bd60262165c2cd064e0b2a196c32f065a20ca1e6c04323d626d21a1c5ef0476075a08cc5eb23b903be005912a819b01b4060405f8356257a02ac4311bf5013e04b802d887e017c07780cd0bfe00a403b802b887e017c06685ef0bfe00a400581d704521b040ec82a9054e03bc0378073009e)) (q (ReplayFast.packedGroup 6 0xe9444183ed1ffa0e3478f4883a0060e34792487b9fea0e3478940638012018c1fc83a707c20fcc847887b208a0e2c7974063874e0e9400481b100c621ee009801b0d0200242e285bd074e0e943c2802f235617dc27e809d0b561432031c06307123ff41f38ffe83630e9c1d281b120d20ffc83241b187da0f9c8394063874e0e9470583e7206d00262e285bd0c5221ec0d88013003617142de83a7074a220c423800920f607f47e840098d02004c00d83a512b2254c06380c9036216f42e283a71106211c43d808303b20a4c09e839b07c63f946eb8e250372018c0fc905502d60e641538ecf217e3a0424c800892b3004c0d8801b0b7a17141d283a71106211c43d909703fa3f6a43dc3a7074a253443d900e836317142de83a703622564314909692b30e9c0d88f950412403a0d8c3a50362253443dd02107c640020d8c5c50b7a18a4340801300360e944a980c70192020c2e289591f5a375c7a081f1040a3f9482a91f303d605ac8838315049a21ec0d8495987c608247c5495392a641c41f190a892a70fa41ef907a8d030e941d38681121e25362de85c50c51251680083e5201d243e66983ef080a0fec834468199ae35d47df83a907561a044a2890f0d76147c289851b12a625342b9873b0672162c2ad49458b8a16f43148cd4921f0e9c1d2905711ff0f841f68d768d033efc7d08959074e1d4449089450d02254c2898dbe8d030e9c1d28cd71aea3efc1d58e570b16243c27b84f922ae1a1435c868111fe33540ef8bb69f4317142de86290a3e33526c5c3c7122d35d67d08d8a99ab0e9c1d28cd499af0e941d385c50b7a35d466b86231b2925464a883af127d35d62de85c5074e35d41f08fcc8a1b14344a98507129935d62de85c5074a35d41d38d7107da188c6bb4fbf9f7e3f0c1f083ef074a0fb46bb85bd0b8a3f8431150579ae23fa61fc8d829f873f0c7f0cfbf08f63e827e1cfbf074a0e9c2e285bd1f8635c47e6c3f90c46360a7e1cfbf074a0e9c2e285bd080a0fec31190689f7f0e941d385c50b7a362c7e18fbf19a53f0e1d383a519ae36546c585c50b7a3efe23d86229b170e9c1d28fbf1aea36041ef8d8a9f7f0e9c1d28fbf07d60fdc8334fbf874e0e9483883e521190dfe1bf90e29f6b15b489c4fa9874e0e947d48f1f07d23c927d4c3df07ea3cca7d0cfa1074e0e947d44c0987fa30227d4cfa91ae20f9c6b94fa987e60f846bf4fa187f63e82626c57118992f8e1c184f29217161c87748c39186457448541ff97c607fa7d0c3a7074a10041f790649e5712641db4e4d8b6e17043364e4380d200ba609c48118263a1a674c5890b4d333e6678ce89aa71b9c6a94497892e3a3c2688f36892f133c2668e96892b125472184931c99125624b84951e553d6e2608f5b09853dee7a08f0704263c5a3d2c2090f4916962b585a49e9f3d3c784820d1dfd3d3e10482051e311e963c3820d1fed1e1e8278205203106c609e8e25010a3d046ee8ecf00b202bc3c387a503612ece30e86211765268e2b78ea68f6301343d889a29df71e7c0538dfa90cf05dc04146f788fe219c37b478980921e2253dc60314f51c1e38380b49de7017c4b68ee393b2069c51149438bde1b1a239c4170bb6250c2394ea786b21ce271fc5a109c938ce2f88db89c4f30ac10782031db5177e2c483750341072601b85df039138461ad90e914d61a2a0b3c067007a059a004c0d700111d7620e80350eba19223fcc7f90bf9382e82283e1207138268dc82629bc726743454dbf878e36026a3cd5507c2355a5dbcd4907c2351a56bcad70c8e2eda624c017189136e62b5852921c1354e14383131c7d352e1e384d49a8b0d645d34d4387021d12551caa3038a000a69cc60707a91036329840c999f34e41fe83f11ff930662c08c18993b2a2c64e4cab834e350a648c36d192120ce11288328ebf15ac3af4ca986ae4622621c345009e18fc19c8246887f310c21f424b80da092a3f3c39d0fcd2b5610481f11fc1252e56a8cce917f21fc0d48872911b22347048e2704a23842446ccab19523f1a43dc591117d165e43d888c8a2f005400580a88a1b143428b894a81e303c42cb48bf917e21fa5f1cbe31f9a07ec6b24be384222f8a0ffcd551f8607fc7f94d4386d217e216fc2df09ed34ee6b283e31acd34e680183e52021347681e83e52091205e40b83be99d7334c66acd7519aa3652674cd5d1aaa0f8c6ab4ce78aaa152c2614ce386ba1cf2670c0db01fd33660dd8cd899bf18a42fb8607229902c624280b099b7348478482031de532de32f8bf29817302c65b4cd399a641ec1f2909699b306fc1214cd799a635d466ac3e31b01334e1f883fd20cd165e244859689ff17ac27f8670902f013440b4cd186ba449439e4ccf9ede3f1c0fa8d5a9817302c66781fd04263512667cc0b1a9a07e46b64ad595aa352c0f88d3a95ab081c0fd8f5e8513147c5ba40a5814a009a058c2890161165e14485968c4b16dc31244838676120a257c4af15a93336429838307ba068247ac35b11e921ee0d5887a9997235413688ee95e32bc48284cc981520352663d08d21520fc46c54cbf943606ac4e84baf84da303a0d6c35b175d017e02f8cbf139a017e0d6805e997f06a44b24cbd8bda0ef2650c2890571327e1858c9e993332646504cbb8052156a44ec523113926f63cd8194913b) (ReplayFast.packedGroup 6 0x15b431f846a8027189c0098df10325172e10381f1041235320c9c1930b9616f4338839b0b8a16f431486c68c4f0ea4458847b073514361d783c708b241920c9d0cd002722441d488b100c60e6c2c3850d00263804313852d0a5e211443c8751032521e612c88a108b2226a43bc3891e35189e009839b075222c4700806310ee14d472b8627063e0e94441487787360ea4458887588f61322401cfc103ee3fe2009c39b075222c42c3868508f6018c00d8013004202a406880290182242c1c191d1108a15ac0d087a589de14d23adc4191bb114361cd83a911621a1423d850d0eb61e1e1c5838d1fed1d6e2c380630eb61a041c191d111ce06823adc58700c6006c010884502ee0304069450d87360ea4458847b00260e94010850d0152380479081ed0ad6189e3a88951127114361cd83a911621a1423d80630b0e006c01080d101822114782838323a20e240d088e71e290eae4718caa875300241cd437f817e0dfa1cdc87707360ea41d5845711e2143435386b31e150eae2e285bd1266188c7d4439b87520eac22b88f1073514362e585bd0c7e19a42b6846b809e242a220c17701a90eae45883a9075622dc23582588753018c313880310ea0eac1d487870b8a16f41d383a50b0e1e943118259088215b42d0850d212241d41f190ac8883004c01084410b5211dc05443a990ea189c031801307520e9401088770f4a1d6c054847700c11e962b787a506721cea43bc8030f0d21d631385cb0b7a19ac33688030f0e11dc47848038736172c2e28df70d151d6e2e585bd0cd6161c220856d0b42143479e44418b9616f433583a9074a43bc22080970a1b14344ae88eb0c8a24fa313c62711621d5445b4627916e018c2e585c5074e006c1d28df10d160e0410e875b0b4211dc48583390052013c06480c50c7e098c39d82430c4e3b943548cce8eb723c43ad46818d0221fa3d2c56f12151e1e26388b08eb71d343ab892c8757172c2e283aa8e471d643a78927221225722e7c7551161131e3ac875a8757246c34543939f520e9c1d28f211e5e0f8c79d4193874e0e944aa894912720f1c4a88f1e82630f1c22740258702245a004c75911220ddc8848025031a22441bb800908f2006c0098021072e40d405481310eda233434280c1019605dc031413191221fa419c85910262162c29b8062826300940c68131001211e444888df0e4616448ab8ac921de19d44428576804b04c444883770b9e0e5c88488790ef21c9c18e400991220ddc8848891032600942c885390011064e1bb801b0b9e00843b688cd072e44243bc86850182034c0bb8008804b22441bb85cb0b8a16f400d85cf004224ec012876d119a0e5c81a90f9221218a434286eb0d8e030433880d302ee3132067c7a50f0d009644885910b7a009400d80130b9e0e941d58021019e04c407e84c709820e4c3758d45015200a4877858b0a6d04c65bb8890819f22441bb893b117e21dc39185910b7a0e9c012801b002600842a3855d0ae615c48ab8ac90e8e19d406088851b4204c464b8e8719be140c04186c70b3a033c31f883f1082025486e880310ea23240c988c490eb004c00d808310ee0e9c1d28875191a230a442c8bf10ee16f401280130b9e0e9407e86eb013a140c2ce883f21ba21e443a888522ba0dbc7b6890d0bf2395c4a0493b86ee004c010818717c630442c78ca90e4e0e5c2b880a901aa323c18e492f8f363db2489c33721f523361bb91570e8a162c64b48778af615f4464479b8f361672004c00911991c9e1be858f0342474416c83968e471c9c391887708be1c8c466c74f127121e63a788cc8e4f1c9c49d845f125d1c9e393837708b6442443bc74f12911c9e393891290eb15f443b887510f23db420580ad08b637e246fc5611135211642288df23a1248607e84c6923b0d7c32f8736912f0d7c6ff472388f215d4391445d912e34746b6442588ba10921c9c5bd0b9e1bac37785730cbe0e4a48dc0bf0205245e342826891cf009400d82d923fd237e2e285cf0e0622f61c18eb6912f34ec1f883fd206d21ce7898d2307e23c62437c6211e4a3ccc1f28d2c90ab0a1417a86f5189d1e2e7bb8f6503f635023adc755124d1c9e22d89168e470ea41d28b5c8d0322440d388728c4f24bc49985cb0b7a24e43348641012e242a286c50d127a191c473450d8c82190c46f439b916e1d3445e41b1841207c47f240ed8b0a13e2031c009112d00be00d80130105002600d80130d02020c03180ed001214341cb400980c6002401783ed07c203b434085bd00260e9479280c701920e5c8018e191b9a05ac0b883171d7e39cc0ec80331f19018e03180090736018c00481b10ad6146c48d41b180c600bc2d385851b162472017c94d00120e941d3802f0e4641a2017c3a700120fe401781b1209100be00483f901da00bc340439b8a3e2482017c3a71e66031c064802f1c3d06c6393800881db00241d3894d03620f841fc83f3211d02ce04288550f1602ca017c3a71ba2021401a839b0036004c3c2802f1d8e39e4076805901ae1e34437875a80c700241d383a500c6189c286888307c221ec4a9c38907163c0a441c88307160e347f948839e220e24780462792a6220a286c681003600bc0098785001217142de83a7074a189c8d585f708f6027427e850c92a70fe41f083a720220e347994883874e))) (q (q (ReplayFast.packedGroup 6 0x6244618c428753314421e40cf819e000a147c379066a0a3414788c30751078e1bc821d04c6078c1af8a67118606246364a6786be0de410e8c43228a0ea2300c36d0c0128de01c8f2a91ff0fbc47f49bd87ea3022493c529124d12fe2b584be92b70d746a941c9852e0722485c071193910be217890a92af17a462f432b86d60caa4a6cc0514e10b760c482dc902f32f440b49358b1e3332491c35f17a908962c5914f044a2522484c58b12921d1a483c58b12070d641bb8901929a455a004d1c90012040a476c35f11d923f60538bd88dd70e041a345cd8b9a1bac3a689288b9b1bac491402d8e46300c6f682511bc9008e533802312460ddc53380232212248a011c75514ce008c866891e804717342df801f0ade00b42c388f11d5a245c5db8b5d082613840118739126a1cd2016c56f067200b439d48ed8cbe336246bc1bd037e235a238c35d08e123a62c3874891cb1c3478c4023804617442d384af17f1235e1c088d685630d6c15848d38b12068245cc1f104123fba459c751117122b651b8daf137a36941168da6871f09bc1c7460182221802440c8e504de23f23c5c57515491bae3a88b1a8cd71d643a889568ab30ddc00881bf0032070400f855906b20d1c02780290c7e454405445598b7e1744335878b110215641aa86eb0b8e16fc0dd88ad11a60324314863f0d8e2ee44594559872e1e2c335863f0b7e00440df80190ba2070400f83470aae15342ac80290152032421c88ed11d21bac64b8177086e0f0a476c01100320c5c04148e98022008c0b880fc91a7234c118822f1eed234e6de822d1b851e2e335839506aa1e2c456c731117119ae02790f70cd60d5447488d3037a06fc456827b04da242446b88ec91d31e2c58281bd037e1b64456827b04da241c48088d78d0a0992456c5c70b7e06f40dd88878c52303a3c5c5bf0ba21bac0de81bb0e3f1e2c6208fcb03ea358a335c5c70b7e18a402790f706aa256c1cb88870e3e23a42df85d10dd61b6400880190106235c0bb866b0c42396485f859911c91c7e64b81770b7e174437581bd0376071464989030cd6396445685990e3d31f67af81fd1f5919ae2e685bf0d1a187c3358c7c992706f40dd8c92992f004400c80829927313c7bb4c7d837a06ec7db8fed03e240a2443c355110d313e7dd81fd1ec931367c28ffb045637224adc5c70b7e06f40dd862922e1241e48486d912b522b648386d912ad165e2cb88ac9883081c0f88d5082c3054c67b4139827205540af816119fd04e609c8d6b02a6341209cc13902a2399a615cc2b1882051c0a88e38988330ac682813f1a2930ae0aa815f029633da5dbc5cd0b8e1d1c5db8742982f190488f4c119c4e30ac77c81f51dd12ee645c864311012ede1c0868a96bb173400f859f20c120560c18583102924d61af866c902b102c40a490392061b6449a4b1b8eae256a582c8d30db223a2557c5871591299e3ab88b2946f26f4775822b1e1526f6118822f1db925ee3ac874f125119361428c7c8c7b19344bd87490a8e154439d83370c7925ee199833d0e76152c31e44b9907a12e24aec6fd127d09a6134809904c5256647f8d7092ab0dd4884495182220bd437a836d21cd18062848600881b1cac2b387da844b089420644a18a360ebc2b284a0929b24cc3a34009816e00224a4c6fd0df2174a1d4c21d2222098c87a83a9048125062c383770e8d24fe2c58742927b15bc2d345418a82135a49dc35d0e7108ee2c3856f0e8e24cc3a44237846e08ec1a34939845e026a499c60b0e7618c4083492d80e244b2493c585155d245e2b684770b51244608e812701490ab62be89bd0b3908e60228239055a324a486c2e90e05242e319808b082500260048b1a91eb002447a48eb80123342473c0091609238e0048a3691bf0024533412180120482424c0091091236e004897a907b002441e443f801210fa04cc00901310b3600482cc825b002409648cd801244ba464c00922c123160049124918700247de48bf80123bba125c009049522de00490c6916300248c248a18012456229ec0090a79041e00481068ba700242e940278012009a44dd12b0b82104a448c73109322ee2442c04910a121fe02083be908b26e427c47d780d21f5a421c60917d11f8e3b287e2897f120429484be8d030ddc62045c5809a1e7c42f88428b7b00bc4f840a58012028405244c7898e3a3469181411c81131e71a8cff027e34321d4c0090bde02621d3c00f23490e9665f8a3a80c7336c0318d2d03f63be2031c21503fa347a017c9c703562792004c00910fd004e22c83af20ed002603180090a5a004c017439390422012017c587108900862c6837e8037161c3a140098752006c00489110eae24ca004c0091162018c2e285bd0036188c1d383a50d020e4c46d85a10b3e43ba004c3a90011006e1d484c7005e161c23d80d30026006c0108ac922c60302340c3a90026458c34044c9899214d243fc3a9098d21e68b28532898f22c4004c009098d21163a4874306fa325a401c37d0e911c8e05587228ebb163c8ab4723995a300a313c113068d07ce7c181f3040a08240f88fce83e7200c0f98c168b9f0ddc3a243a98b9e189c1d488b106ee1c8a2e7c3a90b9d189e1d48009116111ae2ed875c8753004c213439b87d2100c6b8419386e24422009c3a91162004c1cd84751f6a) (ReplayFast.packedGroup 6 0x4860088120842f00444244215802220f2096c0110259072600888cc8383004446441bf802223120dec011118506ee00888be820f004412540e580222042029c011114100ae008853c804f004408340238022174a00fc011004d00667bb8fcb03ee40b2008c01100460062008c0190022007c01588ed0ab2171c2df81bd037618a40f9816b1d5245c48e585968057325c008401f802203940de81bb03e605dc64b40118b8e16fc0dd81bd110e006401588ed0022007c23d8215199100ae00c88ed0ab2235c10b8759199500660e4825d046a171c2df81bf003217440e081bb0b9a235c029831f0642395c1be910f116623bc13688d521b200ac47a40539166173402985870b7e06f42e881bb125211ec43586e9123216ac36b81770e3d09760de81bb01ca07ca11ac1bd002200640dd80e5181e014c2e68083037606f460781f3046305dc75442179102247a10ac4770ade16fc2e881d11d5219745d385510e6a11c421c420b8ad614d2100c58903a315bc85341c99be215620e1cd3f03863fb40fa8d988387083c0fb8d4e822f0d7437740e58b8e16fc314407d86b60ba202cc4750b51015e1c088e880ab120429484fa80a725ec335891e80a31e7c024809c809b0ecc16f40398d8a18c436340318396239a002cf0f000a3d340188f2d00720ff469883e31e6e01ac1fc80511e8d00e678780391a62001408b4039800a3d3401c8ef104123c3a01cc04d00723bf403480051e9a00c401f8f0f04261c7478e8f4707321e147218497013a125427e8bac80a3082438e803f1de101360268039800a3d340fe8f0e800b001477e820100a200e469880311e5a17a401f83d91e6e01547a380571c9e014c0bb8399010618a47a980650c060ed46f785d71ea1014e00280531df9015e0028efd0f5e014a02ac0571c9e1ebc02a4057846a180c7a880391a620f6479b805100ae3cfc063862b1bde3c3c35d8fa50ff202d202bc2350c063d4401c8d3107b23cdc02880051dfa00c479684451f121fcc41682150761015678e82af042d014601c8d3100623cb40288f4707c20f6479b4051800a3bf402880539e3a07e47874051800a3bf410080391a6205dc0028efd00623cb42f4803f10da078431480831d2e3cdc30180651e1e0f7c7a88def1e7e097407280b480732f54002c059000a34c40188f2d00aa393c01c8f0f00ae37bc02880530fde1dcc03e820707ca3bc463a8f3680a73c3c02986090386074405a41c3800a34c402a8e4f0c1200c47968c6f0bb646ac7a98a37076a081c20e83e51de236c479b804500ee214202bc059000a34c40188f2d00aa393c01c8c6f00de139c1e88f511e6e0f9402b807d0ee220b41da8f53038602d4103846b1de236c402288508387179402986090385014e0028d3118de3cfc0298f1d04163bc40e4806f14ee21420e4c00501a5014e0028d310eea3a5c02980311e5a0fdc02c80551c9e00e4304807d0ee220b41da85c480b3001469880551c9e055c0a08f1d0eea3a5a002c0551c9e1824637877d1de201646d880051bde03440e880b5046200c4796841d007209843bf87a7235607247a9400580b236c40188f2d18de1df477885e100d2182402a8e4f09ce3c3c7a880051e7e074405a841d0c92212c89a91ab146e3d4a002c22b00623cb434f80051635016606480c31bde00ec0348f3f0bea2c6c74b805900623cb4637877d1de217843048be9057a01a402a8e4f078a0f7c3948f4710ce0a3a394c4970fcd0a3e637877d051e3bc22facc6f0efa3bc43ba828f9e3a08147874215882e106405a85ff1b61015602a8d31042a3bc43d7828e80ab015426587d7242e3d1c0b384968b8b46ac7a9405580aa17147218d308b8b01543d782151de10b9605580d280ab0154698828f8b8a3c7202ac16700d245f43048be906f21eac172803d037a01a43048be9051a009c8be8c6f0efa3bc43eb8f4700623cb405c828f0e520f141f084fd16660714562403180aa3d345dc8f0f006201547a681f11de21ebc5ec45c584223c3a10bc7211ea508561038f0e84032edc77840558062015478e82011de2083c0fb8d311c863bf2100c5f50f110156018804b042e08341008d311de23bf43ca85f512f203ec0ec403180623c3a026d1b91df900c60188f4d0eee3bc402682150b8a37bc03280550e3b084c4ab405580623d3410a8f470eee3bc402a83990e39015602a8f4c8e3b1c747a94215842a34c22e2c5c51de21dde0188b5c8e5346e479b45c58bea013405580311e9a31bc10a8d310e5201a43d888471e6e183c7a8844d0d36094c6fd8efb01a211b423c85c516151ca60188f4d03fa3bf210ac031022f08547a640558e523d1a018cf0f00623cdc1ec8d31022e2fe2018cf0f10ae37bc7278c031e7e21646d88031177221646d880850bce07c477880551bf602d420a89390eee213453d85fd1ea1300e42b8457240a3c3c77e81f11de23bec068485790ae01940378d3117ab3bf40fd8f0e92af219c78e48579e1e2f5477889571a6231bc42b8bf983f63bf24abcc6f10ae3bf40268b2f0f22255c4bc8f0f06b62f643c280b10c5622dc6fe4bd983f23c725eacbb71773481477e4bb783e23c3a5aec2091e992c6e8988f368e531ca478e45458ad2102c2a24b05801644b2552c5e50bc61cd2538c4a30ab504de007800b026d1e5601f879494cf)) (q (ReplayFast.packedGroup 6 0x3f1c0fb902082c7319c123414d829a33e20adc16319f2348c0ad8d2a8a4f16dc2934889a03a221c856869b2169221e34a86a5215d220612385ef048121f63a78a8890e7065414780230d0624fa438c74f172121b63a78afe90cf1d3c59645218a420ab242bc7590eaa1d3c5d242c1858221465a88b4d075e2d2a426c58b1591212e2c586550cca236c147914e902f0ef42f8881690930a3c49f44f7890213dc03a91b6907b04b48e548358b1a0e0c3a39163181a19fc147482f8aea0972416c57b0816116c2284823842e08922b1c563144d157e2af8a1e902325e412247b186be152424387390f621cea3f9c7f3100f13bc8e547ff8082012c0bd47fd90e601042cb47f98442091a375c21d0dd51fce18d82f91e2d1f9e46d843e8c6f18dc3ebc08f08250be63f382f90fad1fbe3e687488fcf0be4186830513211f5e4cf8309162d1f565cc8b2d0dae2c9232dc3830ca2196c1d841af8a9206ba175c28705d5127e36b849e8f8722dc049462da3722a2c3164489803a1224676411f8252047a3d8c6650ddd1ebe09484f900d605ea340c28d190507a67ac81e90d011eae3aa89da823f047c00f47858e9e1d5455347798e9e26ca3b3c75512dd1d8e3aa8a4e8e3b085419746e9913a309c4e046e38eae293a335c677232919263328655004518f64be8e8c8b8f1b6c075829a8b4b14bc2d245b58b8e16d22ebc6410c862b3a03cc0790ec516d603c85b48b8f01e43b345c58a6e339a2dfc8fb1219146644e85331e0d141e08582ac89b70e0c0c383590eba1de412f920323a113561af823a85e70bcc8ae44758ada11d4908405183a6377c028444f83a219220d2c28f034910262c584810ae61cd439d86e306660ce41d8915b0e910f462f883bc876b179436343a38ae6014c39a43a1890e1b4a0cac67f0c7901e603c88af032a1d3c28c850f0eb222ec45188a7076a223a004c38300110e7e19e8092873b1a0c4ae41a58b1612041c1812d10a606945458500832b01e445785c700f222bc44f857b032a229c1ce83a3073e0e842c5915707a20ddc33a87470e9e1d5437e86f9117622d40e48359088a141c39b889911461b5422d849b0e3a113a1e8c079115e15742b183d11175078e2bd8450832b01e445781950b36171443e91d122c61bcc33a8408832b065426a888f0b8a21f4561888b06ea43e41cf84db11760d648c686f5000a472c0f183dd1e61136e2e2887d09b601e44578579073e1cac8e591d102120f7463185be8b8b1354447837700f222bc2bc819507460e7c87c88890eda222c08884d7105e1f544a844db80f222bc2b188bb0ac2226426a84db111d135603c8759115d101e05d80b7003d06564388195021204348e5887c832b13542038195114617142e3c759111d171643e858f0a0e1d3c45d45078ae60f420cac39f074615e426b882f0f42060c37481a9032a0ca42df85610ac6223c44c88bb09b735143aa88b4880f101c43e91cb02120e7c1d191d10de6136c415876b22c619d408180ab074213542bc8455113d135603c88ae8843077c165440780f20e8c1d081830b0204342e2882f0ed21e842038195065220d42af88ae880f01e40d488ae80f301e44538785084e19d4203842112821bcc204c409113d108621084d50a0e225226ac079114d101e44a845703da15b420388988843175c44788a30ad601e42c38427128219d437985a90b4e115c281889f114e10261d1839f074215fc2278f6309a901e62c287af00f22254203c459113d01e63c284070a52140c1ce839f07421ec445188950f5615942e388230ffe201c3358409084201ec03c91e08cd70e741cf866a8f6316143d7c9171131171e2e388ba8f5715943c284070a060e741d183a10502268c31f86d5072501662b6858500b1171e1ce83a30b8d1e9e24b84490e691e7e8e584ef23a11e162eb888e8eff16ac311c74d00f5101e2eb8785080e3ab43a6892a880f1e142c2842700560ddc33a8ab30b56115c3a6868d073e0e844a3894f126e186c28d84070c461ff43bf88091196160c22747859cb2175c75489248b7f0e8c1cf85be8c470e741cf909720ce179c5ff86228eff040c54589348efb161c48b4407873a0e7c30d8461080d01562c280548eef12bc39a477587aa44b42db800b07811dc61e084be8e530f546fa87288baf161c3b881d10bad1dce1c590368ee31d5c45a47298d06006a38fd1cb129a23843cc471d9012207220fc3bd197a17c439a4393883e0e4c24d46e98b0217148a98caa8cd7186c2034649a2c647443058de30c62458c31b85c90706472c8e88589030e15bc756915b0e6a43c427784a5091917d658283be8bc30e0411d45d78ea222ea2dfc5bf104e135a2e9c81d093517462b785a88b9b1f0c21045c78dae159c24d45c587460e7c08684d6836306c463e45bf87420e8c3ed42f985f20bfc17a89928b2f3c4478c83e31e25156603891428a7b15bc39e43b58ae60ed225cc56f092e1cec39a833306ba17c48c58a8c892f10c465e444586ee0d642ba8444892b088c0494471870218b20f1c16f05b20c72008c01103c511ae0088a66888b004448043d18022240a1dac011120d0ec60088908844b004411240098022002216fc01109710abe0088910851f00444a44261802224ca11dc0110475029600880a484bb0044475424b8022233a11ac01111bd) (ReplayFast.packedGroup 6 0x1a0c16f42b387920f2c2da423797e61b9c31a82b3046e4482083c759020d0b2e86f81a9869a0d9c1c741078eaa06a40838a24835314840d4819719520d620d4c1070a4206a408388c883530b2c0d487aa85971eac3aa8df10b260b2c08685110afa060c2b0859d055a20fc4808323065227cc46f840b0fba11fc52487ed1b4215cc1768a0b038a0c9a2c9c1970ec5148608381858eaa1d3c52b4107832e06140c3858f22c6474433a86f3020e20ec29085930b32040c8e58a21143a02ac31b8109110e20343b485b109b2287c23e88b28a43065c0c281070a4620ec8e891630d0619fc48a856110821c0c290835d144215e450e845b0b3a20fc3e58a0f120e280a420c5230ac21bec10a81c90746232c5108579143a116c2ce88410f2e280c4818a1e90f3458c341867f23a2197c48e81bf07461b2c37785e50be61b1c12280c5020520ee0c28107117d206e3818521a2c619fc48a91d10706061c36586d1123a0d1c11388c11221041e0cb91d122c61a0c2c783830b22255408191cb0e4e18dc09b8107129a44cc48441858b22065c40d818516ee04d402f8521107614447488879117d14862b08a8316a6042c1b6852116e9206e0cb8185026a206c02f8a21107624be17c831b1d1920ee087810d14e5206e8668197126e14442bc83770ac223cc81a883b0d0a0cbc62288f70ce21b0c22b859d107e4374461881b11dd20ee4798561107624ca0c2c1970309244e22d892e84d71d3c5cf41858ac20614866805f0af6148c510826b0e3b06543428ac90e3a23ee2a38657154a1afa193c8fb064d06160c288be84d7244c135859c922720fc86e89cd0bf20dbc4fc41858ac224dc0c2883b88b623520c2c8f30a2215e4499859d0d0a20fc86e88ef030a02ac012883b122524de3a78a50926b2d941cb833705ae0992499c5110af2167441f90dd11aa23bc7b6892b8e9e2802494c1df1db50c9e2ce82ad10820c9c62d492588b60ab248fca6904fa296248cc27713e52446470819c921315dc47b853715251d7612f89088c4f2b5c5e543598b1e0e0c60291cb0206061c1ac875d0fda097c31341bf923a06548e891630c1606fa486c381159608741ad80251eae02e423581bd0c96238a484cc4510a5241e08786f50c9a0dac4fc49038db62f7a47dc6d51d4d22ee30585be90bf0d0419b82b48f0b043c37a84d888d31d6445d41978f0a065c234484b8eb228921bfc57322be1022150c6451749065e150858d06fe065a3fbc75513610a863c282a10ecd1f9e3aa875913610bce05c80bd003d0a8617987850eaa0a8427ac759150d0a8602f8e570fce15f42b0875900be0a8427a47e78afa1d54480473d8702162c58087470df21a2410e835f042e19243fb421786be0e0410e8acb0fce15340278c430c7e028c86c873d087e073437082168fcf0e0410e884b10be436405181cd0fcd1e16426819685e7065c179884d1bee1e12179c197109a23ec1794901907e43748ae8a1491f737dc0cb42f383520dcc2c58e570e8e1bcc56382f291eb04bc46748f3835223be3a789dc91db1d544ff48eb8eaa2632474c74f147d237e3aa8a4291af19145d448d58e9e291227ac5230b3911a63aa8a3c8597116c2348a4282cb13d43e7816503f60b2a179c57d0e9e1d541798b6c832f065c72b88cf86ee231e1ca8c7b072d230e3a78a168a43119429042fb85f6108231dc63b082522be28b80ca84a33c1c77b82511e85073e0de8649048e091411088b7039e008a31dc63b068d21c63ac88708f6312043d845c7861a171a2a2c72b0a89221e22d88ae82b71aac44341398272056a41ac857118d0cae1c1832a8da709344794507832a0d7423181bf0a921cdc32b81c9051e1b4a0cbc759032d118e1ae81bf0e71065e0cb826b16fa117c5b7426b88ca09aa150c2a1170a116c5c742a188c611a45be41978eb2065c150883515e6261c53185611cae2bac1b68506832f1d640cb465b8e9e2d620cbca1b118620d4150865b032d141e29185068cb7148c2b08e5706de15f4156859d021620fc86e865a91870a844e641978ef2269c4ba858b0afa15843aa89b1032a26a47b680ad081643740cb883f0dfa1be42ce81c90746326a3f9c21f0442104a32dca731eda2d3a2bdc57b0afa29fa31cc26f13050a863ac87f28493474437c86fd22c60e0c0c3835f0cb6230c49186490e6e227c2b98639130229ac15082489187196c1c18195118624742f983b0907b1d3c560465b8146027c41e41a586b6196c46182470396073410f822103491fce3f988be919b1d5457e47f3906a0e0c46481951cae47441d886fd0cae0e8c64d87f311970d74372873691931d5451248c586ba06fc39b412d825a068241ac7591069230e32d8244906b395c41a88bf8e9e289a41ac9651436017c0c389f9143a283c1c1916323a2040c8e5840b0af60dac17f86750de602ac0848453101a1f3c32682c914060a0c3aa835d068e289441a825e91771d545c248b58e2642fa14fc29f05521cda451c8a300051b266fd86c9048522ce2b9855a915f15ec72848a395aa228a453c7550e9e27122d6c3570b59228e7e281f7203116b62d6824091431d3c3aa8b14913f1f345b848998e761cdc2b9912285e70bcc5a448958a8e46ea345d1410d151fe610f80928d171fe4345488f848e2204334488b908a06ba0d8c1b11ede))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ec01b8ef322ca0d3407340378a760ca4010c9f1219a04bc29d8087055e2ca4010813d006e2cda097d0cd004204bc14680870a761b7c29d82cb830e096c2c791d122c6040c34186370a0d04be511853b010e0084146812f055f11e414ec65d032a2e9c1d183330d061d1430286bc825f04f429d812f006e2a641d2885504b62eea146c08700a614ea0e3c0b92291039614680f31dd9021e8668a091446008404380e5027a14ec0ca88bd23a2458c47b868300461b2c3c581a9806e28ea043ca23010e039429d8301059627f2043c0e50a76288c4b181950602284c4ec8087038e06a452683a5047315d432e8479174e0ccc1d88233954a1b1a072ca0901ca14ec38e89fc81cb0934010813d0a7606541be8e5706460bbc32e84790f162e9c36a80e5012a08e415783650cea288c185826f06ce086c1a781c504661ecc3da87b70f92465414e80ab01c60004298817a86cb305416f40e595da10f4072874685df28ec1778a22825f2d5401b8b60804343344f88a0914461154097853b14262aa418d80210ae6458c34384090cba1482010c28506ca0d3c080820b18f2291c6178c310b8e14743e28e6705b614cc10d8020881306548e884090cae0a3a36fc65d0d0f06548e891630c160e8a22aca23025e3bcc0c9853b109a11522c9c10118f2390222ac12f1de63224554831b08a9064e4be8592825f064c097450b9476290422c8a3080a706541918052825f142c29d89af06423bcc097896d141229340ca85150646014c0808c790a66399a285c321135e14ec0ca8e570646014c08085331c823c5c28586e90a1231e44df4663a332206406544dd8a26137229dd0cd087d0e8628a86e885bb0b7458e813285c714ec26b429186ba0a4204cc35d04c21cec04c82e2844b0894329866310460a3c37083a0844b15d46718833105e1b9434482248bbb194c33182148b7b198c4174021804227f2241c2610e8d11564fe8a1318ba1f8a1bfc43f006e0bbc50489fd06fe21e44ec437f996e291c52080ad0652284c182834d14990c1660c915319210bbe01b843f05de284c4fe829310f229044ec80ad063209cc36942ef887e00dc14982b386be197c44b891d113215cc4c088970ae6291c48e865f1cae4674526821501ca14242f285f30d8e09140648a310a620f54675428b867609a61a0828b04d100de21f803705660bbc182432d83921cda182ca1314120d744268685065e0cac5268a410c0a184c20586c504ce115c0558a310ff60c12177c2ef156e24544268a5f0b7a215456d432b832a0cbc5648547004d0c1648a89d885df0a4c18082cb863221341978279038a23dc0ea8f66856710fc38e8037887e00dc105429988161fb201bc9fd006e27c212dc195053100de01b890504b606545098a0906ba45941a6839d148e293421089d885330dfc43983b1051e1b7c241425b84de284c0d489d90206472c8e891630156042437986750fca38148ca41a98436284c17781c7149a09bc0d4829906662904056858308160634159867504b50ace2c581950e86257437c828f03921cdc14dc5e50d7d0a660c6821b191619d4520840b0b0602b412dc8c904b5071e14290eb148106a650982ef04de021c0d4832b13b1039e4ec8a13148e1804526408794260bbc0d487e121ba3db4520403797ba27c44fe832915863224165838b13b2086c1378367032a0c8c02983291cae22ac5048a4d1482291c2c0840b015a159423f85090db60c1433a825b232a1ee43df87bd0f8e1e5c3ed87df065a0a6c14c849b0e5a1cbc22a803701ce071c20c808705650c160ca837d0e9223ec16f4053832a0e8c02986570bba0722165c9d91412290418282cb1ed9141e0ca857311ee092a1cec18702060e0c8e89163118222ea1a6c39d0a0d0ca60ca834d233a1bfc1944681813e06f408f807f02fd10fe4808a2284bb0d7c10e824321ea0e0456581cd087e1a2434388db0a9a0972210c6f505fa044460c90fd084111c6238838d10ed11c6785838b1ff5079603f801e839f0e0410e835f002202f42358681228a073c0f2868908e124063ab8a5291bf163c1c18bfa86ff14ac240837e91a30d7c20486550469177610a85dc91973a2433747e99cae1fa2464c45904b122ce4ce84271282182c53787270e05127e23f849e900f47444038ea886571f843db87cb06551fb62bf8b308c731fb431c89b08fdb09dc138897e8df70d7411d458d86e21a1449a832e826315fc2058459026104b62c6812c84171fb44b686fb0416233a3f4cc7b0fd1189631288d084171a3472c847b03da395c1054841837a091241dc2150ccd1e968e890b923963aa42b587a48de31bc41ea481b997a3d7436347ed8fda1d444b247ed92da1bec58c89708fc70d9c17782850fc606a237dc6fb12d91eee10a874a8df71bec01587ba8fbb1f7434e8c808fbb3c343578f4a8f7725bc3ab89648f5744ac15d8cae8de324b43784763a0f6421c2688ebe8d0308741bc86808ebb33ac48789588e3f357480183fb20411bc630691b904cd0c1e18386f0859b0b34309801a8df725c43a6896e8b6b1d545814593826a24ba290c58f07061c7a1e4c3c9020e1d6450d42fb8f761f3c17d43cb903647421e4d0cd020e23a21c7c75d044d0d66087810d14e90d360ca8463064716dc19143298df608540e488ca864f281c0758a388647) (ReplayFast.packedGroup 6 0x21e5bb8759010e089c12b800912ea07063a789b322ca0ca44d58601133d021e1138257010e00243ac81c107921d3c1b78c4b0ac617e486e883f0af2312c0e58870838307041e4422790ae1f9c11383630511089e42b800904ae021c11b91650b220a8c1138639079215d4288837d06ba132c299829118d20ba439d85dd0ca60b743a242a3a2ca132c09a8591113a14cc748810d02221d644cf42918996164444e85330a323a440868638846f002413b422786fa0a1c1ae84cb0b22146462c857317e60ba431a88c1044e379c00a801d02660a4413085dd0e460b5c11b42919d16001417584d3022a3c0a144c10708d109de3aa84f484df034c068807f0149097e2be8f6d08be1e6a0f2c08103c9095e5bb875914421d64097834d117d075e0d588be8397072c2ce845f16f5075610d826d04ad072e28f8b7a8383312c0dfc75910f906960688e0701a904be3aa884a8133026413b826f14c10266543827114b5021e04381a5010e1d648668ae4810f021c8198009013227240d589f8813304bc00481c1037e02648b2875915f22bdc300832915d50706097834d013106fe3ac8a62810f06fc04389850e9e1d545748ae71a8a0f220dfc0870eb22b92043c087037e1d3c866898e837f23b41e48d451255021e043812f8eb2233205bc9df04fa27fa043c087189602663ac886c810f1d640e040098eb200240438099037e2b9204ccc1d025e040c8e588df016e046c0908081013104be46f812f10d9021e0e58087001223ac0ea81070b6907562c784451141072e04380090eb2164457282910383261c0838af2810f00240438be3037f25540d2c74f15d1021e004875915ca021c436412384e219aa004c00911be048a004c1232396040c05b812101022b0c41c88bd00121d6409681a51be2136c8e888f703aa17dc3a78baf156906968e58103021202ac56188bd164e2c5c5918b210dea219c1659163164a19d42d88f63110d04b68e58103016e0484040811b0b1e0e0c6028479014a0352095c5c318a9048e0918727119d04962c783830ae217144a6412380121d640918759001204944c981071641049600487590466219a091c7551655044e3a78a0c80131d641c1800921f2472c08180b7024202041c1811b1d6e044c1ad809906d1044e08981bf11bd044e1c181232396040c05b81210b1e02040928eb7030e044c58382a3051220e44a541258206163c1c188c104be435c4294113820602ac41e865b04da1b4a004c759001232a4004812506b604ac089836882570024092835b06d200241c1858f180a0f24053847911fa03540e58082824b065c09281a480132f8c00487f70227021c3bc4009825604b41aa8da1020602dc1c1858f180a472c09b81130012239c0eb412d879216441488087117d04ae5f1819702561644148412b8706163c60291cb0256029408180b7025a11e48e886fd0df2070421e804101a90a46148883486d30e0c0c3916323a21f3430582210b7d0a262878288846747442ba84790f160a7432e86cb04661bba0d2c0a706b647448b1860b0d1502662c78383180a06f40d2809882470dec1438313024506fe0df812e835309bc48c41a581aa1adc8b141258cc211e42d980a711fa06944bc40f7835203dc0d48125010205ea021c479014e19841d488fc807b010c01e80ca8227061c089838f068d0bbe1b482ee81bb061c1c1916323a2040c06e91ca873b0a141b5876508850dfe1b78e9e86cf1a14197884d0d8a1afc47b8c4508f219c21b2c11118723242177c1a70755080e1778d411f76080c7b2432b866a176209dc00f001604ea191cd6f1e36054473540dd84be0372177c2ef03ee083c6a842ef9fde07d46ce414f9c8e38c40a78cf88493363466383ed1afd085e02583c0817f365c85d82031fcd00de0068ab08043008417780368133028c4524037806e37c40104037817e092404c8037027a3bcc010821715520c7c1914249806e04f404c89a5063e3bcc19180bf069a092477f4323826a18f214fc60b0045026605f8021053e368404c429f8022213c05e846a8493092413f82731621092657d82751741026605f8287006e04f4010835f06fa0ca47798c0d039e29ac16f821514de3844458919d0c06026414f9170839f15342a9848322f1064e09b86ec81fb002c07e40bf804237c412481cf006e02fc48d8ee2817f09241c08021043a0d7c0c980bf0b1e2f248e84193849200dc09e80210e7a064a0e7c1cf00410926511824914110ace3f9855a849300dc18182b3027a008418d8249112e15cc0808c791cb60e341914249856600dc09e831b060600841958989124615cc0808c7904920d92191c323006d0d9609e85330742399a195c2b3006e04f418d830300420d7c0c681a703260c8c2b9873b11a2257437e861511ca0012159c43f05660082191c13d0b262822180c3df04b10bbe43c853a806f00dc0108df114450a3612282470be60cf461241a99f5603c4203403780420d8c0108385087e28ec1bf88970a8e2b22010c53b00420d745d390cd006d021e194828c806f06a409e8021010e14ec01b828d86ba458c1a68683079506a604380210a76082c097c35d032a245445e839c810f021c01b8b55150a00841ae853b069a45945cd8b95060a02ac5c680ad15f6039e19786850656184c1334087810e04f40d440878042)) (q (ReplayFast.packedGroup 6 0x43340124053a24646aa012c02f00a21dbc3b68293109a07a46f8824b00a611e404382931256230c3a78024810f0a4c2cd80030e9e110a029c02f06ee01442c587470de643cc33a884d0ede1db4176892b11aa230c47788e9015a0a14443880d0f9e0b1a028c02f0012433449b402f825e1d640178009074a065451082391442213402888bd04b615ec4e68a1b13f228745b982d2805f00240178087017621341a68052817700240178257164d021e12b81e2805f00bc23c8087074a06545d3878b0cba0ccc1da83b0810f00241358233035500be00480510b3616542cc8087017622f465f825b143e287401783af04b100be45e825b143e1b6c42689f9139a089c0c18e57141e0db414281950b160a4c0179123020e27941af865f0f620a3404a80a3013e308c08f880b105a221c1e286750a021afc2f2828e820f395c5078285032a041c40588870cea24fc37c828f03920a6a017c91d005e041c40588870cea322c49f895d06661be419641078f2e1d942a1849a8177021c45e81d7037d021e0048a2080a3065c4d681071701009622189288013009400490cd030900963ac8755144a002601280091bee00240128e89004a00242c68b65066e0dcc1b3832f0d0a18144b44009804a37c4012808700a20e8c6a280090e4e23cc05d874f14021d3c086802507463514288836f0bf21e743b488d5055a28d205dc025010e01441d18d4500121c9c4774009804a021c02883a31a8a002408988f311de21544614009804a021c02883a31a8a144409e84cb0b220024087839723a2458c8e580bb11ee182c8a38193026e14cc7a281db1c8e0a5c773410f801214442bc859b1186235449591d122c6040c087836b0de619d405584450c99021e81981ca80a30094866802500a21db4043405180a2021e3a7897080a30144096808680a30144043424b83a600dc33140878226230c46a88ef1256017e05682f080a300941bb8bef072e132c2c8858f0496323c583857700a2143c4a54053801209a2012c02500a60e943ac818d00be021c2c884cb0a1e097c15785330202391c14ec96504ef280c0758a1e84bf0e8c4b241e38eb2219a029c759004a25944e683a304660e92012c75908aa0e94287802500a6286c23c8c4b053a280c50e855f10aa283c38e89f904be2862029c50f0ac2014c4fc871d141e28741b681111249014e287857905a62872012c455074a16542cd802506c611e46258276804b143c0c68053004a1c740558a0f06ca2872029c18d13f2089c0f18a1f22ca014c13441e393f2089c0c68305141e0ca41348a1b0a1e1b6c50e81e3143111563ac83a5139a245456182330a1e287422a845b143511562bc89f9139a283c50e836b22c6002408191cb050a1bd433a82f50156042416484458fa21f4c3b58829183d092e0c3858f070647448b18ac321c6311447b86830495110e4fa81c5141910fe90c912d05c701c406542ad8af2117c1e382e305590d962bc836d02223244156879d04b21da41e385410ff50b4e2b0891283c711fc0f183af0ba50496056836481770e5c23c80bb23961c9c8b191d1024a1a0c8a340bb81760b4c03380d288130a1c5d1436597122dfc5a88b9308161fea178c1df050a0bc41b243cb88ba333c1c3886e85172fb4065425d870208dc565825d05e618fc332828b009e43a21b2c36d06c90f2628a8784829f30ac0a743ab8afe13721d4c567093d0b362e182cc874b1d6445f41d586d60752119cc4b046508de0518236839f0ce40e741cb8526072a043c293010d041e20a8106874704f41e443a1831212221c7c0c717d90da60c78eb2869f2eac40c818085d7145c06042e98db632120f1c46508fe141420583c703c50a8632382a085bf0d3c0e290d0859708241038d8c84df42b4839841d1ba9039608e80e480a7096c02981ab141e0a1417a8f8083c715f4404880f04de078a151c1c51f2d09de4f28aa31405039e04c891e804b009419b80e684df063c26b426984d2280a0d5c9d703562882134c1ab1395092e31b824a8353121421b40b7835202da052c13b0a2e444c05440a1814209bc05e80a52116007a113c0ad1439089656e85d715bd08561d982cb23e502e60b691ca810f021c05c82151be224343f34215844a02e41ad8293010e08742c883c906c637f441a41c187022b2c1ad80a70382310c37541c186b6087405380a1046e091c4408269003d02e6149808701720cbc34282150792065c0e082771b42311447b86710bee1afa0e0c293010e02e410a83c9044e0a8c16f8df70eb2070216fc19712d50a8e1e4895e842b085405c8c4b16ee09de3ac8778844723dc2fb42158a461d6411180b91896089c14980870b220894342884d065e09ac08684790d8619643278215026a14dc748422585262b1c04342238172312c1138293010e2b1c0df40b981720f243b340b9844e0a4c043859101722b1c3f3883504ee0d748b291510aea0a8c3298463044a1a2429985191e860b7c34e81351d2204340858b68817302e429188a681734594112889c8143088c05c840f0142024a134c0bd04d10b7660380828597184c27e42a38b6e16e42de429199d61d7448788ff1fd105a61f59096829b050c0a6412582d20492144cbe505121a5434d90ba8513430c35290bc846f08741ad864a844f0a4c48d8086839700240438b7700bd) (ReplayFast.packedGroup 6 0x10e22784511d5a113c228856f031a132c281834908ae11dc29a8a49008628cc51e8a4308fe0d7419483af08161cec36a863f07250d2622888f1089d03a6227838301d228544ed81a710aa1804505823322ca2922074c38301d10bbe3a88aa681d3276c186823306fa08ec26a834901d209e417744518ea2295a227c02108a90e0e1c180210ea2113a1c1c13d09960e0c11943b58ade3b62196c5850a5a24f2194c56f12750a6e063810282470084100868d08a61d3414d832d076a20d48e886f30042246c65481032396114419480ab02120dac17d812288a7008439388348403246c100440d881a351c6ad440d928a0fec1f78ffc8793321c1e4900f080a40421e4c3ef07e240821c1c103070626742c481870ade08ec4788ead1efe11dc45485350c6e18c43bb43ab8c5641521d4cd9b02a23a121bac68d133a22cc46f88f4864b32f440842e98f1e109a169c74d144d080634688de81ef14b407b413185a6080401589f501d2271c1c1813112c23adc3af80e305d104c609e82d3040203a44e387a502610ba63a689f28403279407489c705a61d5c3a889f3040227d2074c0e913ca0b4c17489f50eae2c644f942e981d21d444f240e981d204c64f982d300561d344fa40e981d20b4c559813081d30b4c43a80e385a627b407482e9138e2abc07142e985a6279c4f785090bbe11d41ba87d9021227a487c89e30aca278437a82f5050a0ba440e87cb101e0b241d58aaf06d62ab2074c9ef13da03a44b041318262038e4ef82d3064a2584071802b13e9038e4f686d70ace0b4c4f3851b06de060c2c39033084e434c4f0867513d627a4056858308b2102c229880b10261e5c20687a105d2128423e819913de038c084852d0f5e216c27c432585a627b409e832513ea1b5c23d837721a613cc4f589e913c2040433980eb1cfe11644f3432580560b4a098caaf05a503a616980e921a627a2074c9eb0afe11fc169802b13ea1b5c2b3872b12821bcc21386750d1a102c07487db0dee209c07583c913c236844f140e9881615fc23f86d70ace147416983250306271c2ef862f021202ac26c882710561e5c432876b0752126c399813108a603a422f4107820e2b620b0c74d04d1055e263815702c2342a0abc1571c6a38c2286c9e90c8628fa285c9f311ae28f2283cbd718522f6c0a08c3e8647397c78581511abd0576191815d1a5e054c684415d82ae057472545058bce17b4363403186b60d1c47180310146135a27acca7235513763b183a482b7056c444869f0d62432226dc5cb1ec207ec69e44d7866a2ff2180cf412152425c180907a899301fc0f5449f927e0f52241c50306ba1ce436a873b0c7e120c0158b8f172e2e145ce847f09122de21c9c565072512262058565075e11641c944838b0a16a4239c07b144911a62b5807b03d90026004850a80430024010420b8012082a232c0091765117e0048472869700241a5445d8012322222dc009134911560048bd2836b00240da445180122c4a227c00917a111160048a54888700245da43cb80122f0a1e2c00914250ed60048b6a8763002456d43a5801229320d9c00903650e8e00489d886cf00245c1436580122e821b1c00913350d860048b42869b00244b6432d8012270a194c00915c10bc60048ad085a700244f842c78012288a162c00914610abe0048a3a855b0024504429b80122f0214cc00914810a3600489fc84d7002458442698012294a12fc0091675096e07d86e70985095e02b8834849728940d389da847313242d542338ea21d5c52b4227944e069c4ee41e9843a31fc87a41e38bc6001a0eec99d1151076e1c08a8c83af01ac88741cb9ff23fcc1f18ff483933134116822f1b69044600480dd1445043e08890dd0f96043a0dfc3cb04b1064e5ad912d243232540bd4185819231da06ec00901ba061401087511799061606e8587030a074437141858ea2294206ec01300a300240108c1a8027004c11480510b120374227836080a31d5c021c0430ea206144ed8a57030616042b788f11d5a115c23b85030a5e1e9c5218a3d146629241e3840b0aca0ebc174847f103a2024407805108a2135c0c78c60830b161c23d8ea9217207442d285030aba3a8c4ee8a4b146a0ba42c0847f103a1f2c4078951142e199c3798d4b148904be03891a08087161c3a88a0d03a2282a009c757030a04bc0c980090ea22f3c5e68adf08f6161c2d28043177e19cc5e3881b17622ef436d801283270024097875114aa1d440c2812f14ae11ec2c390b90b4a3a8c5228673149628d439486db078e116484941858eae00240978751168e2d145a48ab508f6161c02185a516722d0440d8b35167a1ca4286412f825e06140048021032606ae004835f004217841af856f0e761ce432a9123004e450400d4197933a237a0cac0091d5a00820c9c52f1d590616097875713e504be0048b19004104b609688b50e26417438a90ce825b1b54384871321821c8482f411f89d624fa089ced31c56063c7a5410f99220774162410795ae190c3208acc81771d3454340878c86190455c40519492290c14c8a3c805f1824173402580ce04ca004c02f06ee44240178397004a002405d8257010e014205dc02f004a40cc089405180121d3c5a24025804a0e5c0174025804a43340174025830a0a4c0288025010f395c18e4025805e))) (q (q (ReplayFast.packedGroup 6 0x55c0a4814c816315442d3402b816228d416280e300562862071c0b1146a26dc16240b18ea2286416280b101c6188c11c40b1858a02c408d40e3858a060c29689670a06038c4e782590ea2286421389411cae19d43798a1102160bfc3a68a33155e27ec515837f015a1e740b2819083070b143a8877f1431046e3a68a3281c70b143a88a190bbe250427782c506ea3962058c5870162273c0c388bd0206472c8e891630ebe434c51786370212046c3798a2b145215fc502855b0ade28d47548a2f0ebe28b423f850309b2209c3a886d710ca28643d68ca901c502c60c180b11421060e55789fb0b0e395c5178a2b0b023aa42978a2d08fe060c8698a288307063412c8f6d0f42060c0e88545146902c62c3818d04b23aa4435852d145a180451740a7878238cc1df40938d5a40a203bc521141501ce09e82f7057a09fc1c2868d040218ac039831905261874784825900ee024c81080a700fe02040b581711d66397406b80b120060f841f991d9202240643c680c70f2644b470984cb235902c61ad88170d9202c445b40a787921c7c1d98dfb181d024e15e852f02de05dc40b8eb3199e0ecc7e482c30cf640ba03bc477014e11042d540738d1a3bfc31582590c3e3fe2018c35b121a08dc1c081c1043a097456582f304c6024c0188c0700e6018c10c8a2714ae09fc1ad8093006201dc51a86c90c56333a10cc90d04ba01cc03182330e9a28920cccb671ca901ce4868269046e0e0456582f3043a098c12e81c106b6024c0188073033a0de488881e9012a0a641578445078a0e8c2b4864106da013c21286eb10020a0c3a982c721b6116c1a6810b033100c62358030833343743e582e1015606642c1829882d3165c3fe87c0821f02441a340dd870a037207cc183050a0cc416f8219021e1f12079c3091415028612484a102d213346c0406386220dcc7448397072a0cd419b84cf0142018c19780f301f20bcc61a851705150cbe744837322120e5c1ca8335099e028403181751d5219bc31584f3175605c419b899d0ec232541e685310a3e0964456813080c70e5c1b98395066a133c050833709e63a24884899d06220e3c61b816f02d602f472c8ea90a6218ac33785150a3e096419780628a2b30dc05e85311d5226747cd87830c5630dc1de85b7126214ec33783c90d52070a1c7c39706e60e5419a84cf01420cdc7449109062214f423d838f0c5619bc0bd852d0a5e1bc428a851f077a23dc546451588f618ac03d899d04b2187428a453d872e0dcc1ca8335099e02842798e89133a0c440e985ab0a5a14bc0bb86f101a603544cb8aaf00ae18ac39f83650a7709648b840a188ee245c05085ab0a9e05bc0ba80e08a6344a489545238a46051c0a08e448a473a3c0a88e3686b31a7476942dd80820b720acc15906b22d7a28fcccf0a3e01ec1b2451f8d5e1aa484e908107ca3662267c3730622231a197c73f0fb90c461b9851f072a0cdc197839705ae098c132833905b23a243b6910906221c045578587122e19bc10586370a4608e403d862b018e14c435480630d42133a299c1471a1114c603d862b018e0c8c22886af1da2051c6cc4523820212c443445218db21b6c5e5451f8b1a05860b0851d80421112197c94100420cbc22245159e1214543548f488a3340a4349902a8a2b0dcc884847708f6232a288c56f00410cbe4a0832e83a7074c8cc803f01a9143e1d380828a1304ac8d5432f865e05820e4c1c91879141e28385091ee6084c7db4509841a081481445079ff6416c1048f8486f30de476f44bf8ee212fc0258db889ab168427442fba07241141f28d6883ab0bec0ea44cf9cba05446ae44cd89420fa46ca44a1849205a41ff83e71b0505a6201840102d109261248cc7080a0fbc84744758cf6006a239c24b08d219dc4e481a713f107de0fb89d088d3274c0d38a1c88bf152442e42b99d7204fc734428785720a1c18f414f9822053c65c407d863e01f4190445586fa1eea1cdc4cd099e3b5a1b2c365191a26f41cd44519d2a114469744538fea141a228c1411c95113e81f9051083237220fbc1a7143505661ac810b152d053e0aa815f19fa341c0fb8cfa828b30ac0a781450282056474841459a5605146854421860a2dfa04fc09f14fd010e0218bc4882317c429e413b88ee04ea1c1c74d14790d96646836507ee0f7c6c143659aee0fac83442ef8eae0bba1aec67b1f4e006a159c34505650d562a591f4869303743ea421f835e224a0efc41b082e373204fcb4f15ea2e242108b8a8127087c04f80930822223a0cbc52d002504ee0cb807b0276082c0cb81df04b708cc512422180fe020406480c70f8607920efc56f1caa004e5128013149d065e09d820b004240cc22a8364827709a409d81a708e504ee09d81a7144a0d546d08b65142a042c1348a4f13fe39642c281df0ba20ddc4a08df118a613bc285866f1d5d04ee0d38a25032e04ec524419784d211a4512413b86aa36845b28a15084227fa074c587067a087411087ef1519004e07482690086004c3af89da8027010c2658385031a1144227856f0a5e004c4ad80fb04b62fcc373854f013a16947f8846d229604ec0bd40e981d225ba021c043089e0d240cb844f06922a84284847f070a132c00985870ea22a9c2b7832906ba245c36a873b15222a7c54d863f09110d264ed83830415) (ReplayFast.packedGroup 6 0x152c05841a985e612520d0c01902ee4462095d00320220d648104111a0020e3c7fe40e1803205ac0bb81710b12068419d92230102031c203845f01c1006600c8e5700320c4c18a8110803305dc01080511be20c5c40c8019025619cc1a581b5035242fc42183e883530f241d783ca8257006402883171be205dc0b8812b013a06a4151879123d210dc301854f22ad06a60b88177013a01fc04081e718662fa41b985b7038e0f040d481e4854720640d883af074908568088fdd03e23e5a095c0511be20c5c40c802102562fa4284817703620064899807f221e02040b582150be20f041518465065211e445142a382860e9210ac1b5028613741d8836106b20a8a00cc051062e37c440c802100fe05ac0bb8171042a0f9c00c83e502560fac8958c1287d704ac8c8819b09f90066339834b003222e462743e79032008428483ed06960b341f583e687db027424084370f210fae3158819004219cc1a583e901ce0d641f586b921e50fae1ec909287d33ecc7f581f1204d0f9e7c8900903e23f5a1f2c4810986151c44542c79fa6400c0f88f8c80a30144163402b87f600aa1f1c3fd00550f861fc802a87bf118401543cd88b200aa1e4c51b00550f1e1fb802a876b0fd401543af8a2600aa1cdc3f100550e661f7802a871f0fb4015438587d600aa1bcc3e900550dd61f3802a86cb0f94015435f87c600aa1acc3e100550d1e1ef802a86631014015432f880600aa194c3ff005506d6310802a828706d40a1421f8a5a087a192c9970649078e35a81e28613144423141d183a20082166c5e722ed048e1ba8122858b0ca401041cf867e073a160c6fb00410ae62888ce28567028c34042a9802219b207ec01701f90a2e17f8c56839700ac2068f5d0791039e1f9802a813302640738a62822f1cec08b8734836b0e6c76784d3218106ae105852f1eb90616200802a82b711e423b816082873b1c84b84d12145049631d855a81e7056c444851911121a6435190308093063454586c4802300842888049002248642c285a700420b840248011033616dc2e1921900d6032462184770a220d7c272852d0a521ce43f986ef17e2020a008c35f00420b8423b8049005614440ca859f0e761ce433280110a5e049431080f2824b01fc04081850dde0acc24588b681e700841708df10092031c1af8477035606542888739051600440bb852f02e605b4700862b02d21cec332865501e604941c581b502863afc71d8491143d06d60dd802082d300ac0e581691d7238540c7838d139904961af80210bc20b84010819506be144439c8e010092004431584771be206ac39d86550cca05dc297816d01e60e2c28186d50c7e14b4145802b02e604f406380c908ae06ec0a1809f024a368c6f08e3b091206d20a1cc9f031e38641c582fd10a103ce39c86e11e123c94749838909061f7413088b105ce0b04002401186be14440ca87390092004425b8c490f5100461af8511004238041708477009203240ca859f0e721cec32a862b041606ac62180c70056004425284af0a520acc2098309003a04e407981430572165a079c35f05c2144401081950e72012423b859f0022129415983091c0218ac105828b035637c401580f30b2e186c12540f3804200448b2820b0056380430d80f280230d7c28880211c020b8402481950e721cec32a862b04160a2c6f8853500220cbc154830f05990aa610582a902870b1472481431d250cbe01082e108ee14441af81950e7619542cf83a100920a2c0dd8c008553082c06382a906120cf444f832f049611cc089902b04fe2732197cf4b1bd63ccc3ee844d14850b3623b859f0a6a18ac166830905660e44270870d00090b36015839102d1004601082e108ee14441af81950e7619542cf85350742380402487390c56082c14580c71be200ac10e801106123004100816907220aa2162c153029238ea154c02b057205a2145c2e10536012213aca3d04ea2bca092caf7150204945c4424180ce143a0d5c041051504e60338bf51c0604ca024c02100923ab203ec1810272082a024c04900fa008417084770a220d7c2cf873b0e7218fc32a804f011e156c25791671f26123406d817901c6082a024c07d00420b8423b851106be16140d5852d0a521cec39c820b0c7e195402783a1011e13540718a8f01fe028c0248241067a234a0d5c3b5004101f6288835f00fa1ce208dc0db01be03a203ec0210b0e01f2024c049058a00f2074c17b023501f603e893d004101f601082e108ee14441af859f0e7618fc32a804f011e01f42ad408f885e104c04780ca80fb008470082e101d214441af873b0c7e013c23b84491be200ac25286cd0356192415482cd00fa14b41ae862b199e188426d430b895e459c7c9430981920e6412042ff801e005c04142fb8c3600aa170c8f100410b7e891912a8383070401542c5814644ec01b42c388ce00aa149c2930d5e1ab47fb4293a09e1acc7fc404380862e5a148c41b15e10a2e8a5841107810a0e6fd8979085230b212ec25d0d5e0d6212eceb50d2e3aca12ccccf005509262f69176846f0f1c01542198db20ab2100c30f06160bf44cf41c185f63a846b283eb206d0286050802a8323113c6e284171b8d06361b2802a83070a440154165875e00aa0abc5250055053687f8100828b1aa43508f088237051410540e3898e)) (q (ReplayFast.packedGroup 6 0x4202134c3e3005642ea087c10f0ab506161e3818520f9086e62382b7194e18a210cc301210107560ea906d070a35ea0eac3c704d1040614e81010faa39b20c8c44f052206420e9c5b90772104a0ccc3df05862df20b0c50b026219142864087944e021c0b08abe82e311440b88151027e34620b8c5331c79058632182a1147904ae0b88746821b34ac1c78d26821734b413a8d2a821327540d38a1e81f3265c43f80d4815b0b9c0568f25068e3cca056c3b506f23c7a028cf131e220d7c78c400980a205846f8813116ee02b4004828c815b1474056851d06a22b1c15640ad815a3a2409840ad82c202b448a83a2815b0dcc084834d21f20ab436c80ad078a0bd41b6872b06e6071407c884d0749042609e8373015a231a05ad04f20720d7c82240ad82c20c441468df102623684004c009055e11e4156822903a604aa004c28d082a0084222872b0532102c0568be322c6474408191cb0e4e0e5c15686750de602ac08483c505da0dac142839d059214fc3e880091f7102b6146821b00421114323822903320e8c08688630f5a02d401084450de6086414c80ad1b4240cc1e2820b0216075205ac28d0b9e1c1438b80b50c2a09b4817410d85320ddc86e8021088a1cac22e83a306fe0dbc16d84f3055a0a141e28e570eda0e94086820a86030f841ac909c85e30d7c80942e79e5e3c841af8f3a8247048c09a429f89c223da095c26d053d0446095811106be0f8480742a38666482213dc27b053f07140004295943e059450d427587c23492139ce231c5a0d7c70e426b994e04b20b1d03506ae0cf40b142559afa0d1c6c441eba0f242541b28d928117022c0f54247848e0952134cd87068e364212fc83b0cfe200a12acd251a5a0d7c69341bb837619cc882835b081106ae2ea81aa846308c45c44247848e3c941b28f32848f0e6c1f18f1e846305945be41eb8856104a0d8c037078100060008f6f036234cc198839900563dc40f58f6a836300047b781b11ed60e3c1ba83591ee2000c7b4879108f205840008f6f03623dac1c78f7106b23da43c8837508ee000a0e3c585185906c60cd80011ede181c3088f710e223de20d5c4bb05cd00060d88001181e00047b881b11a660e6c0d541b180023dc40d88f6923621c5c7bb41b180023dc41af8f6b0baa3de4000870d1ee106ae8dc8f6a8003071c7b581ab1a6606c41188003068e3da416680410a5e14a40008065010508c60d8822588f618aa0d8c62b035634cc12387911ed23b74112823103623d9c35d83971ee60e2c1b3841d019236ca123c23108f218aa0d8c62b0362082a118c1ab1a66071c7b58003068e3da4123862b036208c2123c1ab1a66071c7b58003068e3da48d88f77098a394c16682251ece0adc14a83630a560d8411b825e844b06ac69981c71ed608947b48347000618ac35c86bb08f203240638f751ee636cc6f9841d089a110a112c13d0a6e14e42568225000608c60d58d33240a3d5402081c71ed647a4041860300ca3dd41338df310c209541354225898a394c0d58d330f2231cc21484e91d3604fc76e41ab838e3dac1b28f69098a394c0d581511db906ae10581ab044a000c0e38f6b06ca3da442c82311eba14ac1d28237053108c6010843108f23dcc1228269088a190c09841ab844a000c0e38f6b06ca3da42628e531dba054423b81aa844b071c1c28f6a843f002c1e141c787b2071c0018d33078e07ae8f88f68838f18ac30386b90cf6127a0d7d219125a034a0d4c2f10eae28f43a88b1915a5068627b912a83330d4c098416b8d960a7a039c52d01b900660bb816b0032066400c80730362068418a91c1084e018c53741a180322504039417191761d22039c1b10c5605dc00c85ab035e0104039801902ee05c403f81a1019221fc1e08dfb01c216dc2aa848503ca06a40f59170835f06bc0d8862a835f06bc03981772432050e0a18f331e820d6479241b1846200620a1c143071e0f8478f41439e620d7c79140e587062e1a070c56b1eb502de1bc835f20ed02767d68f9706b23e32039c0b7019200640bb8ea900e606bc06e807f010206840b883190c5602741df914b078237ec07285b70be209140f28ce7035207ac0d883af164e2e747178abc813b03840bb80191d5206bc0da80b70c5601cc18c9219018e032475680dd010206840b581710256050c2b580e5098202740f285551b7606a43fc8c991bba447c13a83af054208920a1c3490ce6421485f8359214102de0bb80191d52161c75681af00e606842d2834910fe19cc31581b52162421407390be80e701fc00c816b02ee01cc07881e5038e050c0da80b68287161c06480c710b626e4755839f0e9502de03980f103ca068400c81710102029c0bb8ea90c56161c75680e102d6304c27c855508be088406480c70cde04ac0d48c99016e377488f8a27010e0f24313407382ee0064754862b0b0e0c4c04081a101c205ac90c821f08be1694659887f036a04ac2c385a51d5218ac756830102860bcc1238273016e004c03989f6848f0ebc1e48b92843f05dc0b5801924323aa475683130102068407080c7028718ac0098143188a23dc1e0866905f604ac13f89cd144e305c50d41438c560bec0a182331441079e1ad8246835f05dc0b58019033316140d789b9033106be0bb816b003206bc72a41c78b0a117c422821e8163) (ReplayFast.packedGroup 6 0x101443f800101ce044402d821320f5027604e8b9680b7039c02d840510fe04441c3829481cf08941ba409d82ca28f2000c00101ce016c00c83fb072e0e2c0cc823707922e4c17e8e5716a1000603f808101ce0dd40648029044a101400080f103de0dac236821303f202747ee85ef108d03c6073805b080a0dd41128001019207bc078821907f6110c04e8019069e2c7c2db85b90be6231410990691ba242841178493020d110e1c380191062084c106c29520d102761028213013903c61fd887e800304448088dfb041a0002004c0f100110136026800885cf0b9c0044441a2020022039c073001106ee0dd800884bf097c00440f781ee0022070c0e10011071e0e3800880b3016400441398272002221bd10300110186030800888633e7c00440b181620022217c83b001110ae3be8008814f029c0044427897e0022031c0630011105623a800886bb0d74004413b82760022208d0c500110cb6196800886ab0d540044197832e0022206ce5500110ba61748008881316940044239847200220eec1dd001110167f8800883b7076c00444038ba20022200c8070011006e00d800887ff12e4004405580aa00221feca8d0011015e02b800887f721ac00443f999d200221fbc94100110fd64938008847708ec00443f3922e00221f8c5df00110fbe4d1800887db38fc00443eb8c5e00221f4c66700110a06140800883db07b400443e7a1a6002203dc07b00110f967d180088347068c00443e1884e00221efc58500110f2e2cf8008878b14a400443b98a5e00221d9c52d00110ec62b58008875f161c00443a58b1200221d1c5a900110e7e2d38008873b168c00443838b4200221bfc56d00110896112800886eb16ac004419987922e220bec199147a0f345c740e780123fc400c817d06ea169482280f901ce40da1bac0091fea11ec1ba90370f2237ec82482091ef90dd61f0862b209105f60048ff100320dd41c7835902fa11ec064837f0c5640f21bfc46d1bf60724122813082fb002400c85a501f240e202dc0091fe20064040837f00b63c4c0be8f1680b700241bf8ff10032016c79883830b4a3ce407c83471e450e0e004847b073a1e447bd405b80120dfc7f8838308f6016c1ce8f030f22084c799405b801211ec02d838f073a1e446fd82051dd10e763158142870700242d280f907063cbc1ac8f2087070dd40738f1e86ff0f6400485ab001246e4078917082fb0e3c1ac8f110cfa3c620bdc17d003205ea092c12506e70d7c441436f8c32019c1cd83e31ff90db61b6900107c6356a1b6c33107c235521b5ce4d0022149a047c633011d0a4e100831f05250b26164800886cf2acc00443639e9236b420e8f2486c33af4762835f1d950c4630682e3a25601ac171406f80de2212178c1ef0d8e034c06a8435025d0b1e30387aa8517141446c424fa39a0876020821c84573a7463286c6844341fc84d835f217d00be31485f7005d087602380d483e31134794835f1e9507be23d800883730874316826282930e1c43d412592a63fd2087d0010eea403a06bc10f024902be163831080cf35546ab835f1ab9016e1cc838f06b2348478487911e0100ce5558033132a086402d8221132a035c057816d00ce26ec0fe81f11f6d035e1789028815f3fb41af8fde80b700cc4ca821902da183c3ca89a10a0d00ce4ca80c700b6183c03c80d7015e38a47688033027a00642648be908e2093415e81b28067031c71480c91bb240a43ca8fb7041600cc0a48e831c86416a057c35f015d035e03480c703de03248028e1b1b9e3b040c780d70f2a3e3c1228033045639d44b98e43029240fa06bd005027a00642648be901ae40fa057ce2120263b24057813d003213245f4904b01af093415e8387036502be809879504123e6203ccf271e920d7c79a405b8192031c110821900b601e41b0817320523fb40fc81f120b63edc153828a80b7016c1af805d1c51016e710805b1fbd01e61108361205237647148fed1da23a0c01a8085049e06e406b807923523d2488f80ae86c30d7c80981fd1fbd08868028fd503fa42020ecd0810eb642b2078c19b0b6e4864035803f163e076404180f10a5a02c4110430186020d8484e834721590d861da835f21210c06840906b06f241d210cc361060208641c7906a86c341f485d835f21310bd617a8f20862b0c547ff4353a00a404c1ac902286a31aa44419009069b1cc4513434b99de38341b28e0e86534054803835920490c461889074862b35641b2900c859f22bc8954021859e0082188d09106ca363a17acd2906ca3cba176cecd1e7a051c6c742e78036076c53c42db9a4a0e1478f41a983522ae2164c895122d0b1e1638347070a35e2163d06b078e3612157c2c7068e0852097c6c5025e0632156ca21034e275a152c217095616dc0e9801522550a860fb864502610a1e1438320853b0b4c543428d8306452c07641c5838a2af41d78cb8838b0a3465c81b5038a3e5c1cc8d3c85330a6470c41b3831e0a943d181b2853333cc1b28e1e85233afc76383651a2d0a365058645164107560ea90931b220d9483b4285a15a0f1c6cc4275876a0f8c6c740ed84ea03b41c7839b1b2d03b66c28331213101362c283b3009a03b213acd9921760e6484e405f973a2a1c5c78b5715fa017c505426984d2365c6bc83e11b3109a6134907d0662)))) (q (q (q (ReplayFast.packedGroup 6 0x289204ac36f2051019e86490a506be422200ec225019a155c04580c9073e007412384e506b900761cf801d041602540668557019202ec1b383ed09d213840338171029a0fdc062819d011603240ad81ef01b102ee1cf801d0416025406680c50176037c0768735021e03c4081812382b607bc0fb824b0c82089a087c0c502b60e5c03d83eb02460b44099839506ae145a076c55701d903c6062810301920e7c04a80cd017600741058557026a0fa429a82d90962057205dc0bb073e00741058095019a03240338171094e14d2033c0c90116019c062819d03de1aa4071c07b0495019e033836f028e3aca05dc35d073d0076066839f03de0074367801b03b629ba00ec3b30772022c06480c502b607bc7c9848d033a005c89682470176007406cc0db01b20e341a5836f06d10366071818f05220dbc06c86af01e1038e14c834b01b21abc04e8e1681b70bbc14e40d986de0d7c1cd838d0d5e33c4687818f150d0076007801d002202a205dc3b303de018c3b682e8812b056c0f7836b044a0254031914107c10256062810301b200440ad839f03de0dac31f80cd08fa022c064809508ae038c1ea824701760fec1058469044e07dc12587530e5615a440a89cc817707bc0ad836b07aa00446db823d047e18fc23e8f93091a036c08c80c90116091c00880c5012a07bc650810f01ba0d2451382730176063c1488ec307c6346a087c01102b607bc22b820b08d2089c08481f704960ab43a9872b0ace1b7440a8a6c81c70364051823d047e00440ad839f03de03342ab80c907660d9c274820b19c2046414380e281b3056c06680c503de19bc06c80fd873e155c0d1819f06161ce2076c4a50f010366064808b03de056c1b585172256091c1cf80cd0aae03641b383fb0962121410581330326092c29180670d5e360a06cc0cd0c7e056c1cf81ef0cde0dac28b912b0192022c123855708fa036420680ed052a06fc0398313058a0c248998631003503b6064808b02b607bc076810f01fa292413f8a1e821f28f40d4827d17022df411b82fb20d103f6281809503de115c2118565100a208424d86d5058a037450e81970192022c062809508ae102c17d8cc5053241a4660844b0b9903b61b7900281b3140c045809502b607bc22b820b0a6a11a408481f7049613a42b28165084a102c402839310421b5424e82c5026209dc09f827d1d6103362ad804f0c7e0e7c2ad804f0672056c0f7873b019a028c0b040cd8ab60ce41a28189031603240ad81ef003e02a412180cd01da0fec315810f01b103b6066855b06720d140c5815b0152090c39d80c903de18ac07e80ed021f1e2436040fd867e44143a340ed83de18ac19c833f072a013c04580ed01fa32946618c6b18761aa424c838d172d03f638b80ed83de18ac07640cd8ab60ce41a2818b02b602a41218189003e1cec19f8395011617a40e685f3019a26d406c840d069203b60da8ce481b3156c19c833f072a061c04580c903de082c0bf916f048e036412540cd87f62482045c15b106e265c6fd8047086a16e41d8808b019a0f2c251855b06720d140d085ae81b31abc3508322819b21640ad8997019a080c10588370b72022c1d885b7008e0324087828d01b203b4352839f00f607bc1d2824a81b303240ad8859019a265c41b85b90116080c10581511b0634b46ca8beb02aa052c6838d17095603641d283df026a04cc0c98da101f905460af8cdd1e82054474083af0955057e1cc815f1e65033606689968343090c28b410f8762043c6528d5d20420e640d09010821f0ec41d6810f1ab62f841c78d57034344ac3ba807507be13c48db410f87620cc41cd8ca3021e403c1ef84f10341080e0ad83b9009507161ba83e5077208e20c9c2ad046e11a20c0c3a506ea0e8c1d8853482ff114c105402582da156c27480df0272101c01240b7816e05fc1da8347214105fe8368379210905ee7ff900306f23ff2096c1af0319039e0738e7a82530de475f411ba01a0d7c7ff40b7a16202dc849410da12a42cc1af907881f703ec085402b86da400c810802b1ab904161d380e881f73d040158f2481db0434198839b1e61039e73b835f1ce1029690b855901a500061ef83b3000101361d980e707660a9c1558313003210342a4804d19721c64101403d8766395c01e836700960f7403a82df07ee0c64096403d81f6012c083817b02fe03b48958611014a00f418c83f100c600da07dc12902f63254076c107009605ec0bf80fb06ce44b421f85171be20c62066c3670ee902960c9810507be046c27d40a181da0a243528695213e0e646cd404b820e060c1178011009625546fb867905020cb40528ddb02f5012e11781070306004405081ef038a0a34076800d0ffe011c025836b092e17b40db80cb03022684336863522ca0c6456182d104ca03320e2c107030608bc008863f04d605ec0c081c517e60f4415c41c5830637ec05081ef0632395c16a80dd038909ae25e8020845f041c0c1822f064a0ebc1fd422f820e02840f7866f0427058407640a593320294065419984f204c2083c3af000103c604e8eba80b70ca4348835280131aa410c4001803201fc000805b226246e400481f280b7000402d839d0a22102400c87ab0c2209aa02dc3d900030fec00c840500020dd40f7887f01e20e5c02d40f1a08e40ec1af83aa80b7) (ReplayFast.packedGroup 6 0xd142784051802e0e041d785bb0a222a940e7823b0ab60cdc151848d180e46e427081828097012c2db85b906121444552801102b6433442d802d0026065417d80510766037459f805500ea08dc1064075964e09ec55e4055957638bc591405182b614d472b831b05f240f404a8294809707bc53c885b00c600b4009862b00960964123838d05a5012e0f7862b14f2216c01e806305ce00b448d824d0b6e16ec00980c700960ecc0bb817302da1c0c15e806905f6015402885ef0066004c0ad83510eae0a52034c14500f20bec7a785ef1dd1015606381ef0c56056c83181bb02d200cc1c5808680a304f415b80dd069209cc0d98ed48097031c0f7862b14f2216c01e806305ce0e0c00e8029005a0e041d785b90026056c29a83a11cae13842ad8c21082602441318795104a012c028814505f22fdc03c404b83de082c53c891b0026048c11380330bd60adc17c8753020100f601681ef14f2246c3158183020e050c105806302ae048c10c85eb044200c611386d7021100b61d7801d02b60efc1ff800d00161e64014885b0062156c1c1802c8063056c1df800f07fe16ec0f7848d005a1384173402d82b621fc1928f5d092e07bc10940138062056c01e801303de01041e085f1053600ac112804b041600b400e8dfb016601ec1258068807b056c018801303de015403a8a79007a0ef203ac01d002607bc0ad80311bf6089402a802d08920084015804b0416091403d891b02c2092c7858eeb04123d2202ac225002600ac00e80cb0062012c105815b1bf6139c02a8761029d015600e80cb0026139c112802b0062012c105815b1bf6053c00e80cb0026139c0ad8637006237ec1d78433095500c60f7862b002600b40f7801d02b628f4059802b00aa00cc0188075071a04941c58ff880eb0d8c1b9808c8063004c0f7801d02b628f4059802d006200ac02a829b006605dc105807506c602341af8f0103fa3bd43ca82091dc101d60f780e280ab18ac03e403180ea00ac009402d8026056c0f7836b2282246c1c081db005a47e433781b70a22098419b803100aa2a2c704403183de004c0ad836b22820e04016866f0582282c0ed851104c20cdc0db91f9123602cc03d867b00e6082c1258303048e0144063882504c500b60ad81ef00260dac8a081db0702246c059807b003a00440f4803103c6001c50585ed005a0154039820b04960c0c0288247104a031c151402da37206e2015c01d0621004e0f7807b144a004c0f7802b00be00b40ad801d01160ec41d7839e811737ec1e8887f0396125c1c68068802707bc016815b0706004c1b3841f0465004e0f7801280d3091445680210ea22b8a016c02b00be089403d815b03de28f403a80b300fa00b41058203076605dc0218165110500b68b1807b03de092c112802b00be02cc03e80c70116093403a83cb005a01a44019116816707bc066408b80ae022a04acf19071a3fe2045c02b00be01d41e5822500f6056c0f78a3d16162bf403e80c70116059458683b906ce082c58782370036200c186875110f644cc18d82c51629022e045838d1c1a3ff4226900681173ca478f844d1bd101f6123838d04b1012e00e815b0096080c1d983bd077e16ec2dc800f091a013203ac22503060a6c02a405f803a0b8a015c1ef00f6056c1b5802b070601d44ae8a3d044a00741e5808b0b8616dc20a805d0b82045c12b842f03ba08cc06d813b00bd017600e8363048e01e4063808d06be01f46f48f011b523ca4129805d016617f2046cdab083a3c7a03ec35f03e237a203ac02b007b07bc1e2801380f6004a015c02b0c2646e40ad85b7044a012c01e8055077a085c1e083f50082041202ac1ef02b6012c105807b0496050a01ec02b0c26214a015c22500aa093401e820b0056031c04a402b844a0154126803d0416056c2db801d019600ac0c381b100e900ae0ad85c1003a032c3eb822500aa093401e85b70056185c0c183bd042e0f0405180e900fa0b6409b402b82b6170400e80cb0fae07bc1128055049a00f410585b700f610fc04680a3077a031401540a387be0ec489e408d82ae094201ec1ef02b60dac2db807b003a012c083843f07a6032c01e80f7006e03041e0808d04d200ac0f38199032a021a02ac1ef044a01544ff815b009618446a1405582b616dc112820b00aa031c05d891b014601d603d81ef049601d205dc1ef13fd028e10b8dfb029d0156105801d014602c405d843f076218442e0801d02b60f7c1e98029090201542ad8413001a03842e085b710a6115488a40bb84ce07bc0ad85b7044a28f41de8b0d02ca41ec7e881fd200102c60ab820a8147055c112861703de099c58580a3161e08dc84b8fdb03fa403a051c5c10b6e0a3a04ac157111901361e583830099022e2e085b7077a0f04251804d801a002c2098cba803b0ebc04580c903de00741c1804d0c5601d608580fb07c60cc4791404d803a08941c183b10a22022c064815b03de060c04a836b0cde0f5489580a3002e01d407480ff192a0134159409581160e0c0648269017600aa00ec15b003a262c05884150192022c0f780950c56091a04ac0c90116089404a8258819b01ec5124095812a02ee354807b017503161c68a24812b03240ad801d011e262c112808b00ce025434e807b019200740ad808f0116262c1128067012a1a7405dc38d03de)) (q (ReplayFast.packedGroup 6 0x7201ac68d0c55005e00081c48017005c0058001015e071412740178002002c00b8d851b1e0de46cc4017802e0cbc1c2909c802f42b41cd90908017000400b800b04ea0a1200bc0012372181c0058017078e3f8c0fa86290bd2000a00bc2e519ea2a2c361862a8017005c02091b900163fb40fd9028801700d401e800a806b46e400b804121023f540f085e903ea3e3a005c0170082025c00590811a7211bc0009075006a0612005c77507be013c053800d001644ac44d85b7077a12a42134035876600d41054041802e35e46cc85e70c0e00f407783c0807b0dfc2f380971a7244c41ef800b07860f140e384290739005e00b8d79000e00f41e289790c3246e40e1403d809612cc0268d9e802f0cbc020803d000e01443ba8097002e012c25a8e7d02820f5c7664051807a0cbc04b84ed00a2005c176405192ee05c2027c2a50ec100f61988619007a013c25d80be809f0cc4197803d2156025c1ef8283041e3eba01ec32f012e00f400b804f078a25e41078002809f025c01e8017009612cc85b804d8cf61c1a025d12d07aa16dc10f403d84160ee41d985f4802f0e0c1e58429007a156c26f912d07aa005c65a4041865e000483a40359d823c9c0a38d78806700040d7402d805a0de41da8e6e805b39e41a38e72805707ac014c255078e0e1483740278002071421580f8804b00047908f051e2a0e2404e401d8002046c80c40158ce601dc05b401392f217a40c6400f9aae36141168d3680130ec41bf8996800f0dd4000c009002600740ad81ef001e001c1ec805f087e2654000836b078a02c41444007801e00241d8801302b607bc0038791008211b410183c1004e29e41d782e70e820e7c00a803d068a0b7200ac15b00820f0400481d3002a020a003c007004a07bc0148012804b07bc315802b009e00241b3800f018e0ec40ad8203005a0e9407a837b033e0e7c09b88e11d320092016c013000e1f7401680090406082c1b383e1032500b601686af0d2e4052016d09f0d3a4042003c02b009e00241b3800f002600740ad81ef00660a6c1b580070c6245042dd85e30bde012c173838104061c0c105802d0cde135c7088321060e01a40c98391209100b6004820304160d9c00780c7002608d48b282a305f60b5c1838f1903264122015c00f018e00242478013003a056c0f7863f05360894101814500aa082c35490031b82384c2ed8085083a00d41db87eb0ef6026c11482a105020582007c225003a032c016800f0056060a016c009003a056c02f843f121617043eb80a28057003c01580090762004c00e815b07960ee41e28027005a082c21f808f009e091c12c855b0d3a1abc25383a8801f00ac009800f0bce17b4013400f8056004c0ad81ef078200340078e99005318ac013c027005a0142007c01d02b60f040058029001e085c00481ef01461dd401e862b01d200241d8820307f204ca01ec3b1079629c2015c01d019600240ad81ef005618dc31584e70406082c01e804d042e0f0400580291bf60ec41d7855b0946053a026c15b0c6e00241d881ef077629e417983af0312480201ec1ef001200ac31582030416007406584e70026056c0c1824704b200f41e280070c62012c2f781dd0d5e064c10a403d8026096402a806680130894009803d00ae0024015802780ba00b4814400980ae056c01383bd002601340048110809b015c01e815b004e0ef4009804d00ba016c033c6a91b3242041b2909c80bb00b434e90c880b701340ad8027077a015c00986a9006501361c1815b004e0ef402b803d002600748148dc1200609648088f09083a031c14d8e13009a0174759818f152a08dc54b8487022e1d3454e404d807a031c709801300ae40a4016829b003a37040ad8027077a400c20e8f09194a0f2c1c1915b009a46bc759818f13a1015e01e815b004e0ef400981ef0c7e0dac003804f00ae40ac801805f04b240440888f09018e0e0c1e58e13089a016c02e855b0c660aa4334405d82da138c06f813880b709740ce818f13aa059454a405783de056c1b5805f0c7e013c0138007007a056c1de801303de1f7434e838d213e420c1ac8365217a366c1c183cb018e015c0088db70cd218cc2ad8f93022606744ea816507c229f202bc0130d3a00f40138007213e056c1de908306ca366c0638359217a0f2c1c187dd071a18fc02781ef0cda19bc2e486330ab603f47c9811313aa059453e8a5d00c609c4532403d82b6009c1de801303de015431f836b007a001e0ad81ef000e004475240558026015402b803300561abc1b740578d42004a02ac013005a004c028c6af0d2e40c2025c5ef0bd60fbc2d6866e807b1abc34b9031092e401c1f1835f1ac2066c80a402d8d221aa4350902a804f16e42db81ef075e00b41738749066600f42888026807b00741d7802d0e920ccc0ad801303de0b9c315833d110219bc025803d1006015c8b183e10b7223dc14f83b3009a082c1df80510d1e11cc091806680a3056c00981ef0cde0264169801302b609f40d3805d0351012e2db815b0576066c167403d807a002402d403d9eba21fc05081ca805b056c02580150f3207bc53c80bd005a0b9c0288055070600ac01e405583de29e4016804b017a056c00a879905ce014400b8381075e16ec00e8055007a032c6038341066e0d1406b84e1091901568dc8fa704c6) (ReplayFast.packedGroup 6 0x5c29a401d803a207c00b80d5008e0f0c2dd8f93132e034c03685af075e10b200ec04902da0f6c0b3803f0416013448d83d7003a00b4056815300262bbc01488a2809b05b41ed803b048213b400e805102ce00b417f8c0107b600fc02680ac80a3003403181a4809b0134451918f019d0136026801305aa00a601482af076a0de47c3404d870e054c4b2402d805a039a024c3d7031901161c2839b1d95004e00980b4807b0004017c03d06290076000802f0039010e00080d301a201ac46e403585b60d1c1e38d26806706440d4402f82f60d1c1da901080530824157402180021b1431286c2803f0004145401580d60182009c049068e0ed4824400f856a0adc1ad8b2e800b00041d983b9001e00840098015049e0e5c01481731086088c0028883003e180c02140058002093c821802f20160e1c002402f872e007c3028fd903f2402a00fc629235617a400f8c47008900a601080010766005405283b9049e004c026870f044600a200ac01300420ee401a807f002a25e48bb85b723e607ca00ac03502da004c010800f07720ecc0008015072e00cc0bd80ad0092014401780ab033a0ebc5648c9f013e063c2238eba80a3008400a8397006a004c00783b9076600040bd80ad009200bc1d783e701722b2464f809f079a2e042108b4c802b00d40b680130042003c1d9800100a20054061843d00a605ec18086ab147a106c6e683791b95014e1d98032802b0ecc1dc800f0042004c01a816d00a200040d7819d000205ec056804906021aac17080152066014a028c00100a2067401980ad00920e5c029c1b5193e38640c78ebe80a30004061805106d60e5c0eb817b015a00bc0be4051800200cc21b817b0092155420781e5196631c40da8050806b00041d9812d07720084009800101a6014c2db89311815004e01a801300aa151c12f4055800207b2029c001043a0f0a009c013006a0ecc17885b7002600d4010800f00020ee41d981d700a60f9c07c4053800205ec02487250002250c028c2051f19012681e8379206d00be3b9838706f240f2009c021072e003c1dc8001049e004c0b9816d005e179462385e9003e01cc022c7d51f2241041029008803f1444552401380020ecc05283b9049e0084007803d009a007c01780130091007e00083b9049e003c1d980a5007a008402680d501a60224093811d003e0114024c211040a34d201ac62b00420e5c01083b90002012410e8fb1001200d40cb40098772000410e8fb10f8225e41d98173056e03740048a248093008400783b3000201240b681ab02f602b40da903d20d20e1c5108237143901261d98001031a12ec0ff40218772000421580f902ee0ecc09680210c55010e379801a804305dc1dc8001085603e41d982f1014a00f400782db008600841c6805f0002002c22084f5069a0752010c0430772000421580f902de05dc00783b3014a014c16d803d03aa01240058021071a0d32024c3190bc617dc314838d0c121f54195843080870ee4000842b01f205dc069816f07660c5c1f880110092029402981d50086178c2fb805080870004069804900c60354044816305d500461dc800101f2034c315818d15160f82007c001075a010c16480570766010c01983b5068e0eb4000800f0602404435586c71479003e1d983b9008600cc1a383ad000201740338011001e0c5c02a4011802632c431486030035003e0338175068e010c1d983b90066015c02e83c7075a003c0d4801100aa13d40d64067868e010c1d98033075a017401e83c71ace019c1028d3680cf015c1a3804307660ee401983ad00ba00f41cb83c71a4e359c1c38b8100020354069808917ce011403381791a2201a442882bf00de3522034c34700860ecc1dc803300ae017400080d301aa02241d6803d072e0f1c6938d67070e2e040228067002600ba033cb7f015601b4090801f14fa0474182885080bb05dc0b9805d0bca311c2f48177072e0ee41d9800105c20d248268f9d040a405a02ec62b00021fc4314405787660ee40218033068e105c20c816500163cd46e9816d01863b240ce8e21031e2752021c42b076a0d1c1dc83b300ae0b0c1e6816500ba05dc03f816d072e010c03080670bc600bc1188b6305ee21ea033c39720223ccc0a4823080c3000490b91a10d8901761d683b30002034c02e80a500e2443c097836a80bb0eb4000818d0c560eb401e83c7068e349c1c68001031a015c1e683b90d6a0f841184057876a0f1c1d683b3000201740698057014a00f43598a3d00bf1ad42f1805a80bb0ecc000817702da01740d78397076a0d1c00090111e663b1c82481490d66472c53e8a3d03f2063c3628fdd09ce387a02ec5e3079e016e2fb801a80af00046ae812f0d6628f202ac001076604b4005841700e60f1c1a38001076602941aa8061052a0a041cb805502ea340202ac67311220752028c705005101360268347078e359a026cd65070a40da01ec03d068e0f1c6ab403d9aaa0e147fe40358d4e002a004c03d000200d407980d3151600240c6404180021a840204009800200f406a800903d900f6026803d000200d4180899501e5013e3599028809b00f4166804b0d66024a025c00120361abc856403d8d421a9c000803d059a01063549018807b000401a80f3007a1aac3519003068e2654808403d806a1aa400080f3132a))) (q (q (ReplayFast.packedGroup 5 0x6402181151082030c451802d005205841da90048073001401a862b000200f412d8e57052500ce00380170492001417f803507be3084000862b003a082c20183f300360464337803300d600640de84d723d900ce0028321063a0dc41ca910906ae19ba016c26f03be0762015c005061e082a004c6310011003e0078032805327fc1368130803700b4056401980d600fc00a4003800600a200ac0050105004600a80010022001c1cb81c50fd214d200ac001000a00640158007006a00e41f2881b1cae0c7c10081c10c0e13ac314801b07fa178c2f4885b0bf6145c00a40398032000401a83e51036395c002820b005600e4361868307b20c7c10082ff0c5230846238327009500e60f185e312ba18a201ac005006500ae002802b0067000411c402b8032001c000800500660ff433d820b0056472c0fb83e5103602b2019c20b0056472c0fb86c70d8a1a0c003837d00660f9440d87ab015900ce1ae8159009223e4022402b803a001a012c4010301006651e875701c900262f5816a800b001c001c003001e18aa001c001000a0ecc0d783b9001206344bc804700050026008800f020e00140bb8009004a00041708018804b003c008810702ee0004315800906aa00141bf843b087217fc06740198002003c31581c5003200040e28011001e3c1479d86af00490066000800f0c5600443c381b5144e41cc3a6809c8023001c0078397003210ac0084023802e008c003800f06ee14d472b88c6804700f450e87511489005612281c90065003e000800f06e9004e01a82f4801f00041708051076600ac00a83b900020f9c07c808100fe05cc0b68177000a07b42a4854d1966014c00784f500aa004a007c3af10be008c0078335067604aa011c6c70d8a00e402683430bde1a0c011810d0da20ad202ac4f50be64414387810c80a7000415b821b0d8e13fc0de84d7056101461dc8001005605dc1cb8081000a0ecc339822b00060d2480f820520a50136009870b016d00ae1f3800107720ecc07c82f1014a00ac0ea8053007b0004170402b8daa00ac162805080570ee400080f907660bc4052803d000a1c6c38281c1005605d4658804d0006081c14b8d291ae60e3424c8b250eda088a028c3b300020ee407c82f1014a01441898705044600aa029c3b909e901460c681c10e3613d40ea402d809204fc016404f8e620142023c2cb1ab2083c80c4045808a011a024c36100a6012475d404b9cca39841a38e62808f011c6884045808a3b1c1978ec48083010435686a7009d0106020804a80a70ed41a38ec680a328340758a4a809b39c468183651ced01260948360808f345c1bc8d128053) (ReplayFast.packedGroup 3 0xac361860307b2008c00a801f0022003c1e683e51cae0bfc18f91ab0c523084829804b20a2311c027401b800a082a00ac3e700310026002820b000200643628995000200540038005038a14d41ef801903a21b1c124800d001202dc3cf80308013001c00c80010d8e0714002853507be10442a486c5001200742804015803200043638017049202b400280190002006c362400d8002001c00281c50a6a006402c800d01a200ec6f88517002900360328015001a018c00c800500020094060401b9516010a00cc007000a00041058035002e0bfc31583df003a308401c839700c6100c1f9803310fe0044020801b00d6)) (q (ReplayFast.packedGroup 2 0xc0138005000203540698013005e075400886b507e6002c398838d144e133c3cf8089006e37c405440118002001c00483af0c56074400183f30d8600842f186511091003e00082c70013001c001802700020024069818d1516047a006c03d001200342f180190d6a016a006c001000a006400d8009001a) (ReplayFast.packedGroup 0 0x1a003c003801700120ebc31581d109ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28211 : (runProg 6 (evenMask 217) (s28211,get4 s28211 0) p28211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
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
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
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
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h20 h60 h64 h72 h78 h80 h88 h100 h103 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28211 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R Z7645 u88 88),(R u1 Z4 1)⟩,⟨(R u20 Z998 20),(R (R Z5113 u14 14) u78 78),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1836,Z6062,Z1836,Z1836⟩,⟨(R u49 Z2591 49),Z7090,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z178 72),(R (R Z4130 u14 14) u78 78),Z7754,(R u72 Z178 72)⟩,⟨(R Z1225 u8 8),Z5261,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u109 Z2110 109),Z6386,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2817,Z7272,Z2817,Z2817⟩⟩,⟨⟨(R Z508 u78 78),Z4414,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u20 Z1424 20),(R Z5549 u100 100),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2241,Z6755,Z2241,Z2241⟩,⟨(R u127 Z3044 127),(R (R Z7424 u80 80) u88 88),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R Z617 u80 80),Z4957,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5719,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2395 45),Z6849,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3382,Z7515,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R Z7667 u88 88),(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),(R (R Z5142 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1946,Z6146,Z1946,Z1946⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7140,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R u72 Z277 72),(R (R (R Z4160 u14 14) u78 78) u103 103),Z7784,(R u72 Z277 72)⟩,⟨Z1342,Z5294,Z1342,Z1342⟩,⟨Z2162,(R Z6462 u88 88),Z2162,Z2162⟩,⟨(R u64 Z2851 64),Z7311,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z543,Z4536,Z543,Z543⟩,⟨(R (R Z1465 u84 84) u124 124),Z5599,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2260,(R (R Z6781 u80 80) u88 88),Z2260,Z2260⟩,⟨(R u60 Z3068 60),(R Z7445 u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4992 u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5743,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2472,Z6876,Z2472,Z2472⟩,⟨Z3467,Z7539,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,Z7694,(R u65 Z65 65)⟩,⟨(R Z1142 u88 88),(R (R (R Z5167 u14 14) u78 78) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1975,Z6238,Z1975,Z1975⟩,⟨Z2748,(R Z7191 u80 80),Z2748,Z2748⟩⟩,⟨⟨(R Z352 u103 103),Z4196,Z7821,(R Z352 u103 103)⟩,⟨Z1370,Z5462,Z1370,Z1370⟩,⟨Z2184,Z6545,Z2184,Z2184⟩,⟨(R Z2889 u88 88),Z7357,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z567,(R Z4628 u103 103),Z567,Z567⟩,⟨(R u93 Z1493 93),Z5636,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),Z6803,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u127 Z3255 127),(R Z7468 u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5042,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1761 u100 100),(R Z5830 u103 103),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2511 113),(R Z6976 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3543,(R Z7567 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,Z7725,(R u1 Z103 1)⟩,⟨Z1193,Z5218,Z1193,Z1193⟩,⟨Z2036,(R Z6311 u80 80),Z2036,Z2036⟩,⟨Z2776,Z7238,Z2776,Z2776⟩⟩,⟨⟨Z455,(R Z4338 u103 103),Z455,Z455⟩,⟨Z1407,Z5501,Z1407,Z1407⟩,⟨Z2218,Z6654,Z2218,Z2218⟩,⟨Z2979,(R Z7401 u80 80),Z2979,Z2979⟩⟩,⟨⟨Z584,(R (R Z4906 u14 14) u78 78),Z584,Z584⟩,⟨(R Z1552 u78 78),Z5675,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2331 45),(R Z6825 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3320,Z7495,Z3320,Z3320⟩⟩,⟨⟨Z962,(R (R Z5089 u14 14) u78 78),Z962,Z962⟩,⟨Z1820,(R Z5982 u88 88),Z1820,Z1820⟩,⟨(R u49 Z2532 49),Z7062,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3614,Z7606,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R Z7649 u88 88),(R u1 Z18 1)⟩,⟨(R u20 Z1002 20),(R (R Z5122 u14 14) u78 78),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1840,Z6082,Z1840,Z1840⟩,⟨(R u113 Z2605 113),Z7100,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4139 u14 14) u78 78),Z7759,(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),Z5266,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z6410,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z2831 127),(R Z7293 u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z512,Z4454,Z512,Z512⟩,⟨(R u60 Z1429 60),(R Z5561 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2245 60),Z6759,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3055 60),(R (R Z7428 u80 80) u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4969 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u64 Z1624 64),(R Z5725 u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2412 109),Z6854,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3388,Z7523,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z35,Z3719,(R Z7673 u88 88),Z35⟩,⟨Z1095,(R (R (R Z5148 u14 14) u78 78) u100 100),Z1095,Z1095⟩,⟨Z1951,(R Z6174 u80 80),Z1951,Z1951⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z7158,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4168 u14 14) u78 78),Z7797,(R Z298 u78 78)⟩,⟨Z1348,Z5418,Z1348,Z1348⟩,⟨Z2170,(R Z6478 u88 88),Z2170,Z2170⟩,⟨(R u64 Z2855 64),Z7316,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z547,Z4546,Z547,Z547⟩,⟨(R u29 Z1476 29),Z5603,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2269,(R Z6785 u80 80),Z2269,Z2269⟩,⟨(R u60 Z3072 60),(R Z7449 u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z784,(R Z5004 u103 103),Z784,Z784⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5762 u100 100) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6936 u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3500,Z7543,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,Z7699,(R u65 Z69 65)⟩,⟨Z1146,(R (R Z5174 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1987,Z6254,Z1987,Z1987⟩,⟨Z2757,(R Z7196 u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u72 Z392 72),(R Z4224 u103 103),Z7833,(R u72 Z392 72)⟩,⟨Z1383,(R Z5471 u100 100),Z1383,Z1383⟩,⟨Z2188,Z6554,Z2188,Z2188⟩,⟨Z2893,Z7365,Z2893,Z2893⟩⟩,⟨⟨Z571,(R Z4644 u103 103),Z571,Z571⟩,⟨Z1500,Z5648,Z1500,Z1500⟩,⟨(R u109 Z2314 109),Z6809,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7474 u80 80),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z908,(R (R Z5059 u14 14) u78 78),Z908,Z908⟩,⟨Z1782,Z5845,Z1782,Z1782⟩,⟨(R u113 Z2515 113),Z6987,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3566,(R Z7572 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,Z7735,(R u65 Z117 65)⟩,⟨(R Z1198 u88 88),Z5231,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2044,(R Z6322 u80 80),Z2044,Z2044⟩,⟨Z2781,Z7242,Z2781,Z2781⟩⟩,⟨⟨Z474,Z4362,Z474,Z474⟩,⟨Z1411,Z5519,Z1411,Z1411⟩,⟨Z2222,Z6674,Z2222,Z2222⟩,⟨(R Z2993 u124 124),(R Z7405 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z594,(R (R (R Z4913 u14 14) u78 78) u103 103),Z594,Z594⟩,⟨(R u29 Z1556 29),Z5694,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2337 45),Z6831,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3333,(R Z7502 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z5093 u14 14) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1824,Z5998,Z1824,Z1824⟩,⟨(R u113 Z2552 113),(R Z7072 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3633,Z7614,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,(R Z7654 u88 88),(R u65 Z22 65)⟩,⟨(R u20 Z1006 20),(R (R (R Z5128 u14 14) u78 78) u100 100),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u109 Z1917 109),Z6114,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2615 113),(R Z7111 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4148 u14 14) u78 78),Z7771,(R u65 Z239 65)⟩,⟨Z1304,(R Z5273 u100 100),Z1304,Z1304⟩,⟨Z2145,Z6426,Z2145,Z2145⟩,⟨(R u64 Z2842 64),(R Z7300 u80 80),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z531,(R Z4516 u100 100),Z531,Z531⟩,⟨Z1440,Z5577,Z1440,Z1440⟩,⟨Z2249,Z6770,Z2249,Z2249⟩,⟨(R u60 Z3060 60),(R Z7434 u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z745,Z4979,Z745,Z745⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5730 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2435,Z6860,Z2435,Z2435⟩,⟨Z3417,Z7528,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,(R Z7678 u88 88),(R u1 Z40 1)⟩,⟨Z1114,(R (R (R Z5152 u14 14) u78 78) u100 100),Z1114,Z1114⟩,⟨Z1962,Z6191,Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R Z7173 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4172 u14 14) u78 78),Z7805,(R Z322 u8 8)⟩,⟨Z1354,Z5436,Z1354,Z1354⟩,⟨Z2175,Z6498,Z2175,Z2175⟩,⟨Z2859,(R Z7333 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z559,(R (R Z4558 u100 100) u103 103),Z559,Z559⟩,⟨(R u29 Z1483 29),(R Z5610 u100 100),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z6791 u80 80),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u64 Z3169 64),(R Z7454 u80 80),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z5008,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1734,(R Z5777 u100 100),Z1734,Z1734⟩,⟨(R u49 Z2498 49),(R Z6944 u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3506,Z7548,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,Z7707,(R u1 Z89 1)⟩,⟨Z1155,(R (R Z5181 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1999,Z6278,Z1999,Z1999⟩,⟨Z2764,Z7202,Z2764,Z2764⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4316,Z7844,(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1392,Z5476,Z1392,Z1392⟩,⟨Z2199,Z6582,Z2199,Z2199⟩,⟨(R u113 Z2934 113),Z7383,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z576,Z4668,Z576,Z576⟩,⟨(R u29 Z1507 29),Z5656,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2319 109),Z6815,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z7484 u80 80),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨Z929,(R (R Z5064 u14 14) u78 78),Z929,Z929⟩,⟨Z1791,Z5864,Z1791,Z1791⟩,⟨(R u113 Z2519 113),Z7003,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3577,Z7590,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4051 u14 14) u78 78),Z7741,(R u65 Z127 65)⟩,⟨Z1205,(R Z5239 u103 103),Z1205,Z1205⟩,⟨(R Z2055 u8 8),Z6350,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2785,Z7249,Z2785,Z2785⟩⟩,⟨⟨Z488,(R Z4382 u100 100),Z488,Z488⟩,⟨(R u20 Z1415 20),Z5527,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2229,Z6738,Z2229,Z2229⟩,⟨(R Z2998 u124 124),(R Z7409 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z605,(R (R Z4919 u14 14) u78 78),Z605,Z605⟩,⟨(R u93 Z1580 93),(R (R Z5709 u100 100) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2360 109),Z6839,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3352,(R Z7506 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z5097 u14 14) u78 78),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1828,Z6022,Z1828,Z1828⟩,⟨(R u113 Z2556 113),Z7082,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3642,Z7625,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R Z7661 u88 88),(R u65 Z26 65)⟩,⟨Z1042,(R (R (R Z5138 u14 14) u78 78) u100 100),Z1042,Z1042⟩,⟨Z1937,Z6130,Z1937,Z1937⟩,⟨Z2628,Z7131,Z2628,Z2628⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4155 u14 14) u78 78),Z7777,(R (R Z269 u8 8) u14 14)⟩,⟨Z1329,Z5280,Z1329,Z1329⟩,⟨Z2156,Z6438,Z2156,Z2156⟩,⟨Z2846,Z7307,Z2846,Z2846⟩⟩,⟨⟨Z538,Z4526,Z538,Z538⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5588 u100 100),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u60 Z2254 60),Z6774,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7438 u80 80),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z750,Z4984,Z750,Z750⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5736,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u64 Z2454 64),Z6869,(R u64 Z2454 64),(R u64 Z2454 64)⟩,⟨Z3434,Z7534,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,Z7689,(R u1 Z44 1)⟩,⟨Z1138,(R (R Z5158 u14 14) u78 78),Z1138,Z1138⟩,⟨Z1971,Z6206,Z1971,Z1971⟩,⟨(R u113 Z2720 113),Z7181,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4182 u14 14) u78 78),Z7810,(R u72 Z329 72)⟩,⟨Z1358,Z5455,Z1358,Z1358⟩,⟨Z2179,Z6518,Z2179,Z2179⟩,⟨Z2872,Z7347,Z2872,Z2872⟩⟩,⟨⟨Z563,(R Z4584 u100 100),Z563,Z563⟩,⟨(R u93 Z1487 93),Z5623,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6798,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z7461 u80 80),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5017 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,Z5800,Z1755,Z1755⟩,⟨(R u113 Z2507 113),Z6951,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3538,Z7553,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,Z7716,(R u1 Z99 1)⟩,⟨Z1170,Z5208,Z1170,Z1170⟩,⟨Z2031,(R (R Z6302 u80 80) u88 88),Z2031,Z2031⟩,⟨Z2772,Z7209,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z434 65),(R Z4332 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,Z5492,Z1396,Z1396⟩,⟨Z2212,Z6614,Z2212,Z2212⟩,⟨(R u60 Z2959 60),Z7390,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z580,Z4704,Z580,Z580⟩,⟨(R u93 Z1530 93),Z5661,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2326 109),(R Z6821 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7491,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z5068 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5966,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2525 49),Z7022,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3591,Z7595,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,(R Z4092 u103 103),Z7746,Z141⟩,⟨(R u20 Z1212 20),Z5253,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u72 Z2072 72),Z6366,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R Z2809 u63 63),Z7259,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z500,(R Z4392 u103 103),Z500,Z500⟩,⟨(R u60 Z1420 60),Z5536,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2237,(R Z6749 u80 80),Z2237,Z2237⟩,⟨(R u127 Z3037 127),(R Z7417 u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4929 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5713 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2383 45),Z6843,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3373,(R Z7510 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z5104 u14 14) u78 78),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1832,Z6046,Z1832,Z1832⟩,⟨(R u49 Z2578 49),Z7086,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3649,(R Z7637 u88 88),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R Z7646 u88 88),(R u1 Z5 1)⟩,⟨(R u20 Z999 20),(R (R Z5116 u14 14) u78 78),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1837,Z6066,Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z7091,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4132 u14 14) u78 78),Z7755,(R (R Z191 u84 84) u100 100)⟩,⟨Z1254,Z5262,Z1254,Z1254⟩,⟨(R u109 Z2115 109),Z6394,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 Z2818 127),Z7278,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z509,(R Z4430 u100 100),Z509,Z509⟩,⟨Z1425,Z5555,Z1425,Z1425⟩,⟨Z2242,Z6756,Z2242,Z2242⟩,⟨(R Z3049 u124 124),(R (R Z7425 u80 80) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4962,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5720,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2397 45),Z6850,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3384,Z7516,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,(R Z7668 u88 88),(R u65 Z31 65)⟩,⟨(R u93 Z1082 93),(R (R Z5143 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1947,Z6150,Z1947,Z1947⟩,⟨(R (R Z2675 u100 100) u124 124),Z7142,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4163 u14 14) u78 78),Z7785,(R u72 Z285 72)⟩,⟨Z1344,Z5298,Z1344,Z1344⟩,⟨Z2164,(R Z6466 u88 88),Z2164,Z2164⟩,⟨Z2852,Z7312,Z2852,Z2852⟩⟩,⟨⟨Z544,Z4538,Z544,Z544⟩,⟨(R u29 Z1468 29),(R Z5600 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2261 60),(R Z6782 u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z7446 u80 80),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4994 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5745,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2482 u128 128),Z6926,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3469,Z7540,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,Z7695,(R u65 Z66 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z5168 u14 14) u78 78) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1976,Z6242,Z1976,Z1976⟩,⟨Z2749,(R Z7192 u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u72 Z380 72),(R Z4216 u100 100),Z7823,(R u72 Z380 72)⟩,⟨Z1380,(R Z5464 u100 100),Z1380,Z1380⟩,⟨Z2185,Z6546,Z2185,Z2185⟩,⟨(R (R Z2890 u88 88) u128 128),Z7359,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z568,(R Z4630 u103 103),Z568,Z568⟩,⟨(R u93 Z1494 93),Z5638,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2307 45),(R Z6806 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7470 u80 80),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z883,Z5049,Z883,Z883⟩,⟨(R Z1762 u100 100),Z5838,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2512 113),(R Z6979 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3550,(R Z7568 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,Z7730,(R u1 Z104 1)⟩,⟨(R Z1195 u88 88),Z5224,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2038,(R Z6313 u80 80),Z2038,Z2038⟩,⟨Z2777,Z7239,Z2777,Z2777⟩⟩,⟨⟨Z459,(R Z4340 u103 103),Z459,Z459⟩,⟨Z1408,Z5504,Z1408,Z1408⟩,⟨Z2219,Z6658,Z2219,Z2219⟩,⟨Z2989,(R Z7402 u80 80),Z2989,Z2989⟩⟩,⟨⟨Z585,(R (R Z4907 u14 14) u78 78),Z585,Z585⟩,⟨Z1553,(R Z5680 u103 103),Z1553,Z1553⟩,⟨(R u45 Z2332 45),(R Z6826 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3321,Z7496,Z3321,Z3321⟩⟩,⟨⟨Z979,(R (R Z5090 u14 14) u78 78),Z979,Z979⟩,⟨Z1821,Z5986,Z1821,Z1821⟩,⟨(R u113 Z2549 113),(R Z7068 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3615,Z7607,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R Z7650 u88 88),(R u65 Z19 65)⟩,⟨(R u20 Z1003 20),(R (R Z5123 u14 14) u78 78),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u45 Z1873 45),Z6086,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2612 113),(R Z7107 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4143 u14 14) u78 78),Z7761,(R u65 Z227 65)⟩,⟨(R u93 Z1287 93),(R (R Z5269 u100 100) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),Z6414,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2836 u103 103),(R (R Z7295 u80 80) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z518,(R Z4476 u100 100),Z518,Z518⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z5562 u103 103),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2246,(R Z6764 u80 80),Z2246,Z2246⟩,⟨(R u60 Z3056 60),(R (R Z7429 u80 80) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4971 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u64 Z1625 64),(R Z5726 u103 103),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6856,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3390,Z7524,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3721,(R Z7674 u88 88),(R u1 Z36 1)⟩,⟨Z1107,(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),Z1107,Z1107⟩,⟨Z1954,Z6182,Z1954,Z1954⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),Z7159,(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z300,(R (R Z4169 u14 14) u78 78),Z7798,Z300⟩,⟨Z1349,Z5422,Z1349,Z1349⟩,⟨Z2171,(R Z6482 u88 88),Z2171,Z2171⟩,⟨Z2856,Z7317,Z2856,Z2856⟩⟩,⟨⟨Z551,Z4547,Z551,Z551⟩,⟨(R u29 Z1477 29),Z5604,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2272,(R Z6786 u80 80),Z2272,Z2272⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7450 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z787,Z5005,Z787,Z787⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5763 u100 100) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6937 u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3501,Z7544,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,Z7700,(R u65 Z70 65)⟩,⟨(R Z1147 u88 88),(R (R Z5176 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1995,Z6258,Z1995,Z1995⟩,⟨Z2760,(R Z7197 u80 80),Z2760,Z2760⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4247,Z7834,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1384,(R Z5473 u103 103),Z1384,Z1384⟩,⟨Z2189,Z6570,Z2189,Z2189⟩,⟨(R u113 Z2921 113),Z7371,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z572,Z4652,Z572,Z572⟩,⟨(R u29 Z1501 29),(R Z5653 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),Z6811,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7475 u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z926,(R (R Z5060 u14 14) u78 78),Z926,Z926⟩,⟨Z1783,Z5848,Z1783,Z1783⟩,⟨(R u113 Z2516 113),Z6992,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3572,(R Z7575 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3877,Z7736,(R u65 Z118 65)⟩,⟨(R Z1199 u88 88),Z5233,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2047,(R Z6326 u80 80),Z2047,Z2047⟩,⟨Z2782,Z7243,Z2782,Z2782⟩⟩,⟨⟨Z475,Z4364,Z475,Z475⟩,⟨Z1412,Z5521,Z1412,Z1412⟩,⟨Z2223,Z6678,Z2223,Z2223⟩,⟨(R Z2994 u124 124),(R Z7406 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z599,(R (R Z4915 u14 14) u78 78),Z599,Z599⟩,⟨(R u29 Z1564 29),Z5700,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),Z6832,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3335,(R Z7503 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R Z985 u84 84),(R (R (R Z5094 u14 14) u78 78) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1825,Z6006,Z1825,Z1825⟩,⟨(R u113 Z2553 113),(R Z7076 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3635,Z7615,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3688,(R Z7655 u88 88),(R u65 Z23 65)⟩,⟨(R u20 Z1007 20),(R (R Z5133 u14 14) u78 78),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1920 u103 103),Z6118,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2616 113),(R Z7112 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z244,(R (R (R Z4150 u14 14) u78 78) u100 100),Z7773,Z244⟩,⟨Z1307,(R Z5275 u100 100),Z1307,Z1307⟩,⟨Z2150,Z6427,Z2150,Z2150⟩,⟨Z2843,(R Z7301 u80 80),Z2843,Z2843⟩⟩,⟨⟨Z533,Z4520,Z533,Z533⟩,⟨Z1442,Z5579,Z1442,Z1442⟩,⟨(R u60 Z2250 60),Z6771,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3061 60),(R Z7435 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z746,Z4980,Z746,Z746⟩,⟨(R (R Z1655 u80 80) u128 128),Z5732,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u64 Z2445 64),Z6861,(R u64 Z2445 64),(R u64 Z2445 64)⟩,⟨Z3422,Z7531,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R Z7679 u88 88),(R u1 Z41 1)⟩,⟨Z1116,(R (R (R Z5153 u14 14) u78 78) u100 100),Z1116,Z1116⟩,⟨Z1963,Z6194,Z1963,Z1963⟩,⟨(R u113 Z2713 113),Z7174,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4174 u14 14) u78 78),Z7806,(R Z323 u8 8)⟩,⟨Z1355,Z5439,Z1355,Z1355⟩,⟨Z2176,Z6502,Z2176,Z2176⟩,⟨(R u64 Z2860 64),(R Z7337 u88 88),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z560,(R Z4576 u100 100),Z560,Z560⟩,⟨(R u93 Z1484 93),(R Z5611 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2291 u124 124),(R Z6794 u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3183,(R Z7455 u80 80),Z3183,Z3183⟩⟩,⟨⟨(R Z802 u8 8),Z5010,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1735,(R Z5779 u100 100),Z1735,Z1735⟩,⟨(R u49 Z2499 49),(R Z6947 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3527,Z7549,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3824,Z7709,(R u1 Z90 1)⟩,⟨Z1158,(R (R Z5183 u14 14) u78 78),Z1158,Z1158⟩,⟨Z2001,Z6282,Z2001,Z2001⟩,⟨Z2768,(R Z7203 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4318,Z7846,(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1393,Z5479,Z1393,Z1393⟩,⟨Z2209,Z6586,Z2209,Z2209⟩,⟨(R Z2942 u125 125),Z7384,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z577,Z4676,Z577,Z577⟩,⟨(R u29 Z1509 29),Z5657,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2321 109),(R Z6818 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3279 64),(R Z7486 u80 80),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R Z930 u84 84),(R (R (R Z5065 u14 14) u78 78) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1811,Z5954,Z1811,Z1811⟩,⟨(R u113 Z2521 113),Z7004,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3578,Z7591,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4052 u14 14) u78 78),Z7742,(R u65 Z128 65)⟩,⟨(R u20 Z1206 20),Z5247,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R Z2056 u8 8),(R Z6354 u88 88),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2786,Z7251,Z2786,Z2786⟩⟩,⟨⟨Z489,(R Z4384 u100 100),Z489,Z489⟩,⟨Z1416,Z5533,Z1416,Z1416⟩,⟨Z2232,Z6742,Z2232,Z2232⟩,⟨Z2999,(R (R Z7411 u80 80) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z606,Z4922,Z606,Z606⟩,⟨(R u93 Z1581 93),(R Z5710 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2361 109),Z6840,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3359,(R Z7507 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z5098 u14 14) u78 78),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1829,Z6030,Z1829,Z1829⟩,⟨(R u113 Z2557 113),(R Z7083 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3644,(R Z7633 u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3696,(R Z7662 u88 88),(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),(R (R Z5139 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,Z6134,Z1940,Z1940⟩,⟨(R u60 Z2645 60),Z7132,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4156 u14 14) u78 78),Z7779,(R Z270 u8 8)⟩,⟨Z1330,Z5281,Z1330,Z1330⟩,⟨Z2157,(R Z6450 u88 88),Z2157,Z2157⟩,⟨Z2847,(R Z7308 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z539,Z4528,Z539,Z539⟩,⟨(R Z1462 u124 124),(R Z5590 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2256 60),Z6776,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z7439 u80 80),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z768,Z4986,Z768,Z768⟩,⟨Z1659,Z5738,Z1659,Z1659⟩,⟨(R u64 Z2455 64),Z6870,(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨Z3460,Z7535,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,Z7690,(R u65 Z62 65)⟩,⟨Z1139,(R (R Z5160 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1972,Z6210,Z1972,Z1972⟩,⟨(R u113 Z2726 113),Z7182,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4183 u14 14) u78 78),Z7818,(R u72 Z331 72)⟩,⟨Z1359,(R Z5456 u103 103),Z1359,Z1359⟩,⟨Z2180,Z6534,Z2180,Z2180⟩,⟨Z2878,Z7353,Z2878,Z2878⟩⟩,⟨⟨Z564,(R Z4592 u103 103),Z564,Z564⟩,⟨(R u93 Z1489 93),(R Z5627 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2298 45),Z6799,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z7462 u80 80),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5025,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1758,Z5802,Z1758,Z1758⟩,⟨(R u113 Z2508 113),Z6953,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3539,Z7554,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3857,Z7718,(R u1 Z100 1)⟩,⟨Z1172,Z5211,Z1172,Z1172⟩,⟨Z2032,(R Z6306 u80 80),Z2032,Z2032⟩,⟨Z2773,(R Z7227 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z441 65),Z4333,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,Z5494,Z1401,Z1401⟩,⟨Z2213,Z6618,Z2213,Z2213⟩,⟨(R u60 Z2962 60),(R Z7398 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z581,Z4714,Z581,Z581⟩,⟨(R u93 Z1531 93),(R (R Z5664 u100 100) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6822 u88 88),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3317,Z7492,Z3317,Z3317⟩⟩,⟨⟨Z934,(R (R Z5069 u14 14) u78 78),Z934,Z934⟩,⟨(R Z1815 u100 100),(R Z5970 u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2528 49),Z7029,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3593,Z7598,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4122 u14 14) u78 78),Z7748,(R u20 Z161 20)⟩,⟨(R u20 Z1214 20),(R Z5258 u100 100),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u72 Z2076 72),Z6370,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2810,Z7266,Z2810,Z2810⟩⟩,⟨⟨Z501,Z4396,Z501,Z501⟩,⟨(R u20 Z1421 20),Z5537,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2238,Z6750,Z2238,Z2238⟩,⟨(R u127 Z3038 127),(R Z7419 u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R Z613 u80 80),Z4931,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1591 93),(R Z5715 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2384 45),Z6845,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3375,Z7512,Z3375,Z3375⟩⟩,⟨⟨(R u20 Z995 20),(R (R (R Z5105 u14 14) u78 78) u100 100),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1833,Z6050,Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z7087,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3651,(R Z7638 u88 88),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3674,(R Z7647 u88 88),(R u1 Z8 1)⟩,⟨(R u20 Z1000 20),(R (R (R Z5117 u14 14) u78 78) u100 100),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1838,Z6070,Z1838,Z1838⟩,⟨(R u113 Z2603 113),Z7092,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4136 u14 14) u78 78),Z7756,(R u1 Z195 1)⟩,⟨(R u29 Z1255 29),Z5263,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),(R Z6402 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z2822 127),Z7279,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4438 u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 Z1426 60),(R Z5559 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2243,Z6757,Z2243,Z2243⟩,⟨(R u64 (R u60 Z3053 60) 64),(R (R Z7426 u80 80) u88 88),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4966,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1606,Z5721,Z1606,Z1606⟩,⟨(R u109 Z2409 109),Z6851,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3385,Z7517,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R Z7669 u88 88),(R u65 Z32 65)⟩,⟨(R u93 Z1083 93),(R (R Z5144 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1948,Z6154,Z1948,Z1948⟩,⟨(R (R Z2676 u84 84) u124 124),Z7152,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4164 u14 14) u78 78),Z7787,(R u72 Z286 72)⟩,⟨Z1345,Z5303,Z1345,Z1345⟩,⟨Z2165,(R Z6470 u88 88),Z2165,Z2165⟩,⟨Z2853,Z7313,Z2853,Z2853⟩⟩,⟨⟨Z545,Z4539,Z545,Z545⟩,⟨(R u29 Z1471 29),Z5601,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 Z2262 60),(R Z6783 u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z7447 u80 80),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z776,Z4997,Z776,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5748,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2483 u80 80),(R Z6932 u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3472,Z7541,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,Z7697,(R u65 Z67 65)⟩,⟨(R Z1144 u88 88),(R (R (R Z5170 u14 14) u78 78) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1983,(R Z6246 u88 88),Z1983,Z1983⟩,⟨Z2750,(R Z7193 u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u72 Z383 72),Z4220,Z7825,(R u72 Z383 72)⟩,⟨Z1381,(R Z5467 u100 100),Z1381,Z1381⟩,⟨Z2186,Z6547,Z2186,Z2186⟩,⟨(R (R Z2891 u88 88) u128 128),Z7362,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z569,(R Z4632 u103 103),Z569,Z569⟩,⟨(R u93 Z1496 93),Z5641,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2312 45),Z6807,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7471 u80 80),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u20 Z894 20),Z5052,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1765,Z5839,Z1765,Z1765⟩,⟨(R u113 Z2513 113),Z6982,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3563,(R Z7570 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,Z7733,(R u65 Z115 65)⟩,⟨(R Z1196 u88 88),Z5226,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2041,(R Z6314 u80 80),Z2041,Z2041⟩,⟨Z2778,Z7240,Z2778,Z2778⟩⟩,⟨⟨Z462,Z4350,Z462,Z462⟩,⟨Z1409,Z5510,Z1409,Z1409⟩,⟨Z2220,Z6662,Z2220,Z2220⟩,⟨Z2990,(R Z7403 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z590,(R (R Z4910 u14 14) u78 78),Z590,Z590⟩,⟨(R u29 Z1554 29),(R Z5682 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2334 45),Z6829,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3323,Z7498,Z3323,Z3323⟩⟩,⟨⟨Z980,(R (R Z5091 u14 14) u78 78),Z980,Z980⟩,⟨Z1822,Z5990,Z1822,Z1822⟩,⟨(R u113 Z2550 113),(R Z7069 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3620,Z7612,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R Z7652 u88 88),(R u65 Z20 65)⟩,⟨(R u20 Z1004 20),(R (R Z5125 u14 14) u78 78),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u109 Z1905 109),Z6090,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2613 113),(R Z7108 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4146 u14 14) u78 78),Z7769,(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),(R Z5270 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2133,Z6418,Z2133,Z2133⟩,⟨Z2840,(R Z7296 u80 80),Z2840,Z2840⟩⟩,⟨⟨Z519,(R Z4484 u103 103),Z519,Z519⟩,⟨(R u60 Z1432 60),Z5568,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2247,Z6768,Z2247,Z2247⟩,⟨(R u64 (R u60 Z3057 60) 64),(R (R Z7430 u80 80) u88 88),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z724,Z4975,Z724,Z724⟩,⟨(R u64 Z1626 64),(R Z5727 u103 103),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u109 Z2421 109),Z6857,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3412,Z7525,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R Z7675 u88 88),(R u1 Z37 1)⟩,⟨Z1108,(R (R (R Z5150 u14 14) u78 78) u100 100),Z1108,Z1108⟩,⟨Z1957,(R Z6186 u88 88),Z1957,Z1957⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),Z7160,(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z320,(R (R Z4170 u14 14) u78 78),Z7803,Z320⟩,⟨Z1351,(R Z5423 u103 103),Z1351,Z1351⟩,⟨Z2173,(R Z6486 u88 88),Z2173,Z2173⟩,⟨(R u64 Z2857 64),Z7318,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z556,Z4548,Z556,Z556⟩,⟨(R u29 Z1478 29),Z5606,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2275,(R Z6787 u80 80),Z2275,Z2275⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7451 u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z796,Z5006,Z796,Z796⟩,⟨Z1712,(R Z5768 u100 100),Z1712,Z1712⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6940 u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3503,Z7546,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,Z7702,(R u65 Z71 65)⟩,⟨Z1148,(R (R Z5178 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1996,Z6270,Z1996,Z1996⟩,⟨Z2762,(R Z7199 u80 80),Z2762,Z2762⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4248,Z7835,(R (R u72 Z401 72) u80 80)⟩,⟨Z1385,Z5474,Z1385,Z1385⟩,⟨Z2197,Z6574,Z2197,Z2197⟩,⟨(R u113 Z2927 113),Z7372,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z573,Z4656,Z573,Z573⟩,⟨(R u29 Z1502 29),Z5654,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2317 109),Z6812,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z7477 u80 80),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨Z927,(R (R Z5062 u14 14) u78 78),Z927,Z927⟩,⟨Z1788,Z5855,Z1788,Z1788⟩,⟨(R u113 Z2517 113),Z6995,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3574,Z7578,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,Z7738,(R u65 Z125 65)⟩,⟨(R u20 Z1202 20),Z5236,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z2053 u8 8),(R Z6330 u80 80),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2783,Z7245,Z2783,Z2783⟩⟩,⟨⟨(R Z481 u14 14),Z4370,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1413,(R Z5524 u103 103),Z1413,Z1413⟩,⟨Z2224,Z6682,Z2224,Z2224⟩,⟨(R Z2995 u124 124),(R Z7407 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z600,(R (R Z4916 u14 14) u78 78),Z600,Z600⟩,⟨(R u29 Z1565 29),Z5703,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2357 109),Z6833,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3339,(R Z7504 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5095 u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1826,Z6010,Z1826,Z1826⟩,⟨(R u113 Z2554 113),(R Z7078 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3639,Z7618,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,(R Z7656 u88 88),(R u65 Z24 65)⟩,⟨(R u20 Z1008 20),(R (R Z5134 u14 14) u78 78),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1924,(R Z6122 u88 88),Z1924,Z1924⟩,⟨(R u113 Z2617 113),Z7122,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,(R (R (R Z4151 u14 14) u78 78) u100 100),Z7774,Z247⟩,⟨Z1323,(R Z5277 u103 103),Z1323,Z1323⟩,⟨Z2151,Z6430,Z2151,Z2151⟩,⟨Z2844,(R Z7302 u80 80),Z2844,Z2844⟩⟩,⟨⟨Z534,(R Z4522 u103 103),Z534,Z534⟩,⟨Z1445,Z5582,Z1445,Z1445⟩,⟨(R u60 Z2252 60),Z6772,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3062 60),(R Z7436 u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z747,Z4982,Z747,Z747⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5733,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u64 Z2451 64),Z6863,(R u64 Z2451 64),(R u64 Z2451 64)⟩,⟨Z3424,Z7532,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R Z7680 u88 88),(R u1 Z42 1)⟩,⟨Z1127,(R (R (R Z5155 u14 14) u78 78) u100 100),Z1127,Z1127⟩,⟨Z1968,Z6198,Z1968,Z1968⟩,⟨(R u113 Z2714 113),Z7177,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4175 u14 14) u78 78),Z7808,(R Z325 u8 8)⟩,⟨Z1356,Z5441,Z1356,Z1356⟩,⟨Z2177,Z6510,Z2177,Z2177⟩,⟨Z2867,(R Z7339 u88 88),Z2867,Z2867⟩⟩,⟨⟨Z561,(R Z4582 u100 100),Z561,Z561⟩,⟨(R u93 Z1485 93),(R Z5615 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6796,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z7456 u80 80),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R (R Z5013 u100 100) u103 103),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨Z1736,(R Z5791 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2505 49),Z6948,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3530,Z7550,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3825,Z7712,(R u1 Z91 1)⟩,⟨Z1167,(R (R Z5185 u14 14) u78 78),Z1167,Z1167⟩,⟨Z2003,(R Z6294 u80 80),Z2003,Z2003⟩,⟨Z2769,Z7206,Z2769,Z2769⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4326,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1394,(R Z5484 u103 103),Z1394,Z1394⟩,⟨Z2210,Z6606,Z2210,Z2210⟩,⟨Z2946,Z7385,Z2946,Z2946⟩⟩,⟨⟨Z578,Z4688,Z578,Z578⟩,⟨(R u93 Z1527 93),Z5658,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2322 109),(R Z6819 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z7489 u88 88),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5066 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5958,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2522,Z7010,Z2522,Z2522⟩,⟨Z3579,Z7592,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4068,Z7743,(R u65 Z129 65)⟩,⟨(R u20 Z1208 20),Z5249,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2070,Z6358,Z2070,Z2070⟩,⟨Z2787,Z7252,Z2787,Z2787⟩⟩,⟨⟨Z495,Z4388,Z495,Z495⟩,⟨(R u60 Z1417 60),(R Z5534 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2235,Z6743,Z2235,Z2235⟩,⟨(R u60 Z3009 60),(R Z7413 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z607,Z4926,Z607,Z607⟩,⟨(R u93 Z1582 93),(R Z5711 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2363 109),Z6841,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3363,(R Z7508 u88 88),Z3363,Z3363⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z5100 u14 14) u78 78),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1830,Z6034,Z1830,Z1830⟩,⟨(R u113 Z2558 113),Z7084,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3645,(R Z7634 u88 88),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3707,(R Z7663 u88 88),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,Z6138,Z1943,Z1943⟩,⟨(R u60 (R u20 Z2646 20) 60),Z7134,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R (R Z4158 u14 14) u78 78) u103 103),Z7782,(R (R Z273 u8 8) u14 14)⟩,⟨Z1333,Z5283,Z1333,Z1333⟩,⟨Z2158,(R Z6454 u88 88),Z2158,Z2158⟩,⟨(R u64 Z2849 64),Z7309,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z541,Z4532,Z541,Z541⟩,⟨(R (R Z1463 u84 84) u124 124),Z5593,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u60 Z2258 60),(R Z6779 u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3066 60),(R Z7442 u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z771 u80 80),Z4987,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5739,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2457,Z6871,Z2457,Z2457⟩,⟨Z3463,Z7536,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,Z7691,(R u65 Z63 65)⟩,⟨Z1140,(R (R Z5161 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1973,Z6214,Z1973,Z1973⟩,⟨(R Z2731 u125 125),Z7183,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4184 u14 14) u78 78),Z7819,(R u72 Z332 72)⟩,⟨Z1360,Z5458,Z1360,Z1360⟩,⟨Z2182,Z6538,Z2182,Z2182⟩,⟨(R Z2887 u128 128),Z7354,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z565,Z4608,Z565,Z565⟩,⟨(R u93 Z1490 93),(R Z5630 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),Z6800,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3209 u125 125),(R Z7463 u80 80),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5036,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1759 u100 100),Z5805,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2509 113),Z6956,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3540,Z7555,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3861,Z7720,(R u1 Z101 1)⟩,⟨Z1186,Z5213,Z1186,Z1186⟩,⟨Z2033,(R Z6307 u80 80),Z2033,Z2033⟩,⟨Z2774,(R Z7232 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z446 65),Z4334,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,Z5495,Z1402,Z1402⟩,⟨Z2214,Z6630,Z2214,Z2214⟩,⟨Z2965,(R (R Z7399 u80 80) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z582,Z4716,Z582,Z582⟩,⟨(R u93 Z1533 93),(R Z5670 u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2329,(R Z6823 u88 88),Z2329,Z2329⟩,⟨Z3318,Z7493,Z3318,Z3318⟩⟩,⟨⟨Z936,(R (R Z5071 u14 14) u78 78),Z936,Z936⟩,⟨(R Z1817 u103 103),Z5974,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2530 49),Z7039,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3594,Z7599,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4123 u14 14) u78 78),Z7749,(R Z163 u8 8)⟩,⟨Z1216,Z5259,Z1216,Z1216⟩,⟨Z2083,Z6378,Z2083,Z2083⟩,⟨(R Z2812 u63 63),Z7267,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R Z506 u78 78),Z4402,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5538,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2239,Z6751,Z2239,Z2239⟩,⟨(R u127 Z3042 127),(R Z7421 u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R Z614 u80 80),Z4932,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5717 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2386 45),Z6846,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3376,Z7513,Z3376,Z3376⟩⟩,⟨⟨(R u20 Z996 20),(R (R Z5110 u14 14) u78 78),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1834,(R Z6054 u88 88),Z1834,Z1834⟩,⟨(R u49 Z2587 49),Z7088,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3652,(R Z7643 u88 88),Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R Z7648 u88 88),(R u1 Z12 1)⟩,⟨(R u20 Z1001 20),(R (R Z5118 u14 14) u78 78),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1839,Z6078,Z1839,Z1839⟩,⟨(R u113 Z2604 113),Z7093,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z218,(R (R Z4138 u14 14) u78 78),Z7757,Z218⟩,⟨(R u93 Z1281 93),Z5264,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z6406,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 Z2828 127),Z7285,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z511 u78 78),Z4450,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5560 u103 103),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2244,Z6758,Z2244,Z2244⟩,⟨(R u60 Z3054 60),(R (R Z7427 u80 80) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4968,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1623,Z5723,Z1623,Z1623⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6853,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3386,Z7522,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,(R Z7670 u88 88),(R u65 Z34 65)⟩,⟨Z1091,(R (R Z5146 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1950,Z6170,Z1950,Z1950⟩,⟨(R (R Z2677 u84 84) u100 100),Z7154,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4167 u14 14) u78 78),Z7789,(R u72 Z289 72)⟩,⟨Z1347,Z5308,Z1347,Z1347⟩,⟨Z2166,(R Z6474 u88 88),Z2166,Z2166⟩,⟨(R u64 Z2854 64),Z7314,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z546,Z4540,Z546,Z546⟩,⟨(R u29 Z1473 29),Z5602,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2264,(R Z6784 u80 80),Z2264,Z2264⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z7448 u80 80),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z783,Z5003,Z783,Z783⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5753 u100 100) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z6934 u80 80) u88 88),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3495,Z7542,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,Z7698,(R u65 Z68 65)⟩,⟨(R Z1145 u88 88),(R (R Z5173 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1984,Z6250,Z1984,Z1984⟩,⟨Z2754,(R Z7195 u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u72 Z386 72),(R Z4222 u103 103),Z7830,(R u72 Z386 72)⟩,⟨Z1382,(R Z5469 u100 100),Z1382,Z1382⟩,⟨Z2187,Z6550,Z2187,Z2187⟩,⟨(R (R Z2892 u88 88) u128 128),Z7364,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z570,(R Z4643 u103 103),Z570,Z570⟩,⟨(R (R u93 Z1499 93) u125 125),Z5645,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2313 109),Z6808,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7472 u80 80),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z901,(R (R Z5058 u14 14) u78 78),Z901,Z901⟩,⟨Z1770,Z5841,Z1770,Z1770⟩,⟨(R u113 Z2514 113),Z6984,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3564,(R Z7571 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,Z7734,(R u65 Z116 65)⟩,⟨(R Z1197 u88 88),(R Z5227 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2042,(R Z6318 u80 80),Z2042,Z2042⟩,⟨Z2780,Z7241,Z2780,Z2780⟩⟩,⟨⟨Z469,Z4356,Z469,Z469⟩,⟨Z1410,Z5517,Z1410,Z1410⟩,⟨Z2221,Z6666,Z2221,Z2221⟩,⟨Z2991,(R Z7404 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z593,(R (R (R Z4911 u14 14) u78 78) u100 100),Z593,Z593⟩,⟨(R u29 Z1555 29),Z5693,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2335 45),Z6830,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3325,(R Z7501 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z983 u84 84),(R (R (R Z5092 u14 14) u78 78) u100 100),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1823,Z5994,Z1823,Z1823⟩,⟨(R u113 Z2551 113),(R (R Z7070 u80 80) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3632,Z7613,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R Z7653 u88 88),(R u65 Z21 65)⟩,⟨(R u20 Z1005 20),(R (R Z5127 u14 14) u78 78),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u109 Z1906 109),Z6106,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2614 113),(R Z7109 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4147 u14 14) u78 78),Z7770,(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),(R Z5271 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,Z6422,Z2136,Z2136⟩,⟨Z2841,(R Z7298 u80 80),Z2841,Z2841⟩⟩,⟨⟨Z522,Z4496,Z522,Z522⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5573,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u60 Z2248 60),Z6769,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u64 (R u60 Z3059 60) 64),(R (R Z7432 u80 80) u88 88),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z729,Z4977,Z729,Z729⟩,⟨Z1627,(R Z5728 u103 103),Z1627,Z1627⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6858,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨Z3413,Z7526,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3724,(R Z7676 u88 88),(R u1 Z39 1)⟩,⟨Z1111,(R (R (R Z5151 u14 14) u78 78) u100 100),Z1111,Z1111⟩,⟨Z1960,Z6189,Z1960,Z1960⟩,⟨(R u49 Z2682 49),Z7165,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4171 u14 14) u78 78),Z7804,(R Z321 u8 8)⟩,⟨Z1353,Z5434,Z1353,Z1353⟩,⟨Z2174,Z6494,Z2174,Z2174⟩,⟨(R u64 Z2858 64),Z7327,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z557,(R Z4556 u100 100),Z557,Z557⟩,⟨(R u29 Z1479 29),(R (R Z5609 u100 100) u103 103),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2281,(R Z6788 u80 80),Z2281,Z2281⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7453 u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z5007,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1723,(R Z5774 u100 100),Z1723,Z1723⟩,⟨(R u49 Z2490 49),(R Z6941 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3505,Z7547,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3821,Z7706,Z88⟩,⟨Z1154,(R (R Z5179 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1998,Z6274,Z1998,Z1998⟩,⟨Z2763,(R Z7200 u80 80),Z2763,Z2763⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4314,Z7840,(R (R u72 Z402 72) u88 88)⟩,⟨Z1389,Z5475,Z1389,Z1389⟩,⟨Z2198,Z6578,Z2198,Z2198⟩,⟨(R u113 Z2933 113),Z7377,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z574,Z4667,Z574,Z574⟩,⟨(R u29 Z1505 29),(R Z5655 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),Z6813,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7481 u80 80),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z928,(R (R (R Z5063 u14 14) u78 78) u100 100),Z928,Z928⟩,⟨Z1789,Z5858,Z1789,Z1789⟩,⟨(R u113 Z2518 113),Z6996,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3575,Z7582,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3902 u14 14) u78 78),Z7739,(R u65 Z126 65)⟩,⟨Z1203,(R Z5237 u100 100),Z1203,Z1203⟩,⟨(R Z2054 u8 8),(R Z6342 u80 80),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2784,Z7248,Z2784,Z2784⟩⟩,⟨⟨Z483,Z4378,Z483,Z483⟩,⟨Z1414,Z5526,Z1414,Z1414⟩,⟨Z2225,(R Z6736 u88 88),Z2225,Z2225⟩,⟨(R Z2996 u124 124),(R Z7408 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z601,(R (R Z4917 u14 14) u78 78),Z601,Z601⟩,⟨(R u29 Z1567 29),(R Z5708 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2358 109),Z6834,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3351,(R Z7505 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z988,(R (R Z5096 u14 14) u78 78),Z988,Z988⟩,⟨Z1827,Z6014,Z1827,Z1827⟩,⟨(R u113 Z2555 113),(R Z7080 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3641,Z7620,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R Z7657 u88 88),(R u65 Z25 65)⟩,⟨(R u20 Z1009 20),(R (R Z5136 u14 14) u78 78),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1936,Z6126,Z1936,Z1936⟩,⟨Z2626,Z7128,Z2626,Z2626⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R (R Z4152 u14 14) u78 78) u100 100),Z7776,(R (R Z268 u8 8) u14 14)⟩,⟨Z1327,Z5279,Z1327,Z1327⟩,⟨Z2152,Z6434,Z2152,Z2152⟩,⟨(R u64 Z2845 64),(R Z7305 u80 80),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z536,(R Z4524 u103 103),Z536,Z536⟩,⟨Z1451,Z5587,Z1451,Z1451⟩,⟨Z2253,Z6773,Z2253,Z2253⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z7437 u80 80),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z748,(R Z4983 u103 103),Z748,Z748⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5734,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2453,Z6864,Z2453,Z2453⟩,⟨Z3427,Z7533,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,Z7688,(R u1 Z43 1)⟩,⟨Z1128,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1128,Z1128⟩,⟨Z1969,Z6202,Z1969,Z1969⟩,⟨(R u113 Z2719 113),Z7179,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4176 u14 14) u78 78),Z7809,(R u72 Z328 72)⟩,⟨Z1357,Z5449,Z1357,Z1357⟩,⟨Z2178,Z6514,Z2178,Z2178⟩,⟨Z2869,(R Z7340 u88 88),Z2869,Z2869⟩⟩,⟨⟨Z562,(R Z4583 u100 100),Z562,Z562⟩,⟨(R u93 Z1486 93),Z5620,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2293 u100 100) u124 124),Z6797,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R (R Z3206 u125 125) u128 128),(R Z7459 u80 80),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5015 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1737,Z5798,Z1737,Z1737⟩,⟨(R u113 Z2506 113),Z6950,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3536,Z7552,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,Z7715,(R u1 Z92 1)⟩,⟨Z1169,(R (R Z5188 u14 14) u78 78),Z1169,Z1169⟩,⟨Z2030,(R Z6298 u80 80),Z2030,Z2030⟩,⟨Z2771,Z7207,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z408 1),(R Z4330 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1395,Z5490,Z1395,Z1395⟩,⟨Z2211,Z6610,Z2211,Z2211⟩,⟨(R u60 Z2958 60),Z7386,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z579,Z4702,Z579,Z579⟩,⟨(R u93 Z1528 93),Z5659,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2324 109),(R Z6820 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z7490,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5067 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5962,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2524 49),Z7016,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3589,Z7594,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4088,Z7745,(R u65 Z130 65)⟩,⟨Z1210,(R Z5250 u103 103),Z1210,Z1210⟩,⟨(R u72 Z2071 72),Z6362,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2797,Z7257,Z2797,Z2797⟩⟩,⟨⟨Z499,(R Z4390 u103 103),Z499,Z499⟩,⟨(R u20 Z1418 20),Z5535,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2236,Z6748,Z2236,Z2236⟩,⟨(R Z3025 u63 63),(R Z7416 u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z611,(R Z4927 u100 100),Z611,Z611⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5712 u100 100),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R Z2381 u78 78),Z6842,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3372,(R Z7509 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z5103 u14 14) u78 78),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1831,(R Z6042 u80 80),Z1831,Z1831⟩,⟨Z2575,Z7085,Z2575,Z2575⟩,⟨Z3647,(R Z7635 u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3708,(R Z7664 u88 88),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),(R (R Z5141 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1945,Z6142,Z1945,Z1945⟩,⟨(R u20 Z2647 20),Z7139,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u72 Z276 72),(R (R (R Z4159 u14 14) u78 78) u103 103),Z7783,(R u72 Z276 72)⟩,⟨Z1335,(R Z5288 u103 103),Z1335,Z1335⟩,⟨Z2159,(R Z6458 u88 88),Z2159,Z2159⟩,⟨Z2850,Z7310,Z2850,Z2850⟩⟩,⟨⟨Z542,Z4534,Z542,Z542⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5598 u100 100),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u60 Z2259 60),(R Z6780 u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3067 60),(R Z7444 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z772 u80 80),Z4991,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5741,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2466,Z6875,Z2466,Z2466⟩,⟨Z3464,Z7537,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,Z7692,(R u65 Z64 65)⟩,⟨Z1141,(R (R Z5163 u14 14) u78 78),Z1141,Z1141⟩,⟨Z1974,(R Z6234 u80 80),Z1974,Z1974⟩,⟨Z2734,(R Z7188 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z334 72),Z4194,Z7820,(R u72 Z334 72)⟩,⟨Z1368,Z5460,Z1368,Z1368⟩,⟨Z2183,Z6542,Z2183,Z2183⟩,⟨(R (R Z2888 u88 88) u128 128),Z7356,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z566,Z4616,Z566,Z566⟩,⟨(R u93 Z1491 93),Z5633,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2305 45),Z6801,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u127 Z3254 127),(R Z7466 u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5037,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1760 u100 100),(R Z5826 u103 103),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2510 113),(R Z6971 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3542,Z7559,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,Z7721,(R u1 Z102 1)⟩,⟨Z1190,Z5217,Z1190,Z1190⟩,⟨Z2035,(R Z6310 u80 80),Z2035,Z2035⟩,⟨Z2775,(R Z7233 u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z447 65),Z4336,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,Z5497,Z1406,Z1406⟩,⟨Z2217,Z6634,Z2217,Z2217⟩,⟨Z2978,(R Z7400 u80 80),Z2978,Z2978⟩⟩,⟨⟨Z583,(R (R Z4904 u14 14) u78 78),Z583,Z583⟩,⟨(R u93 Z1535 93),Z5674,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2330 45),(R Z6824 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3319,Z7494,Z3319,Z3319⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z5088 u14 14) u78 78),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1819,Z5978,Z1819,Z1819⟩,⟨(R u49 Z2531 49),Z7054,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3613,Z7600,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z4124 u14 14) u78 78),Z7751,(R u72 Z172 72)⟩,⟨(R u20 Z1219 20),(R Z5260 u103 103),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u45 Z2084 45),Z6382,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z2815 127),Z7269,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z507 u78 78),Z4404,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u60 Z1423 60),Z5540,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2240,Z6753,Z2240,Z2240⟩,⟨(R u127 Z3043 127),(R (R Z7423 u80 80) u88 88),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R Z616 u80 80),Z4955,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1593 93),Z5718,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2393 45),Z6848,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3378,Z7514,Z3378,Z3378⟩⟩,⟨⟨(R u20 Z997 20),(R (R Z5111 u14 14) u78 78),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1835,Z6058,Z1835,Z1835⟩,⟨(R u49 Z2589 49),Z7089,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3656,(R Z7644 u88 88),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28211 ok28211)
