import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s37395 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 138004682817646) (lf 57349)) (node (lf 128104447385737) (lf 1135001675037114412) (lf 1044949469739221040) (lf 128104447385737)) (node (lf 1035945575395639430) (lf 16912449608) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 1144030862041055304) (lf 15638241477) (lf 15638241477))) (node (node (lf 1188989884648439812) (lf 3260741) (lf 8560172030501967134728) (lf 1188989884648439812)) (node (lf 1071961176664260774) (lf 105558351306816) (lf 9076861052532334362712) (lf 1071961176664260774)) (node (lf 12396716465226540220488) (lf 92369580523550) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 139104396091597) (lf 828747552983023628) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14161207443) (lf 3441021) (lf 9076473705580984451092) (lf 14161207443)) (node (lf 135802102669479) (lf 1080981571400237142) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 11274928200) (lf 118211661586583) (lf 118211661586583)) (node (lf 132506990739664) (lf 1130494776001740822) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1302685) (lf 17047249022) (lf 891820489365291044) (lf 1302685)) (node (lf 12685058205) (lf 16107503728) (lf 12685058205) (lf 12685058205)) (node (lf 6510338127) (lf 1008901980485648430) (lf 6510338127) (lf 6510338127)) (node (lf 135256306679992) (lf 101165472088112) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1335435) (lf 3522847) (lf 1130531064315183192) (lf 1335435)) (node (lf 8633859947400709554314) (lf 954858784151855150) (lf 1044943977549987896) (lf 8633859947400709554314)) (node (lf 1679437) (lf 123159530176596) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 9298240000213807661152) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217805837) (lf 3391829) (lf 9003074032256896827400) (lf 42334217805837)) (node (lf 3691405331) (lf 1144021520621748288) (lf 3691405331) (lf 3691405331)) (node (lf 14430134419) (lf 9298023791147809767454) (lf 14430134419) (lf 14430134419)) (node (lf 62129856700463) (lf 698139315632504846) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7822230220957683957892) (lf 10940039198) (lf 972886381096009748) (lf 7822230220957683957892)) (node (lf 171528109367348) (lf 1144046257687216240) (lf 171528109367348) (lf 171528109367348)) (node (lf 123709622509781) (lf 1135030262674980960) (lf 123709622509781) (lf 123709622509781)) (node (lf 13724936101521842143284) (lf 1130533258909286422) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1466531) (lf 878307491057238046) (lf 8781587017975575740452) (lf 1466531)) (node (lf 8523341855) (lf 98967723868206) (lf 8523341855) (lf 8523341855)) (node (lf 6510338137) (lf 1080962874132201524) (lf 6510338137) (lf 6510338137)) (node (lf 1139548161054703836) (lf 134150821412912) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 9463472261) (lf 3408175) (lf 1099008061853302892) (lf 9463472261)) (node (lf 130303739125925) (lf 954862082686738484) (lf 8781587035567761784900) (lf 130303739125925)) (node (lf 114912724033677) (lf 8855148809891132719132) (lf 114912724033677) (lf 114912724033677)) (node (lf 1621357445551800392) (lf 747682759421771784) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 25840603750411) (lf 3375457) (lf 6789068429939049660430) (lf 25840603750411)) (node (lf 64325255864341) (lf 963882476215304259) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307530437) (lf 1080958479844114476) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372026984762366017710) (lf 1044920335231418382) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 963870386419851410) (lf 13087719478) (lf 6789149499130388987926) (lf 963870386419851410)) (node (lf 1564861) (lf 116558702215196) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 7822284272944942678060) (lf 1827019) (lf 1827019)) (node (lf 2023543) (lf 936838892849070116) (lf 2023543) (lf 2023543))) (node (node (lf 8412490009117514285188) (lf 107215269986368) (lf 8707745999584586399782) (lf 8412490009117514285188)) (node (lf 12953575609) (lf 12080234548) (lf 12953575609) (lf 12953575609)) (node (lf 843843) (lf 9371810780636921724982) (lf 843843) (lf 843843)) (node (lf 8523751521) (lf 1098979474550980664) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 2617368583) (lf 3277113) (lf 7969732104954111623176) (lf 2617368583)) (node (lf 61026049810471) (lf 954863182198366262) (lf 1071975471858434136) (lf 61026049810471)) (node (lf 12322920488879407095882) (lf 864776895194464284) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 68727060930637) (lf 1130533257969762312) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14026924169) (lf 3162479) (lf 7969741115451901263886) (lf 14026924169)) (node (lf 9002857884217955877012) (lf 131954482479182) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 963869287578779700) (lf 1761367) (lf 1761367)) (node (lf 7584194641) (lf 882790749048438804) (lf 7584194641) (lf 7584194641))) (node (node (lf 10478164998020038606860) (lf 14228676692) (lf 9003074039953478221846) (lf 10478164998020038606860)) (node (lf 1548349) (lf 117658348077086) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 7527082325669036064814) (lf 6241820701) (lf 6241820701)) (node (lf 140204310421687) (lf 1130511269750145062) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 127004935774343) (lf 810742495423397932) (lf 1071957873766367280) (lf 127004935774343)) (node (lf 97926090784102505085681668) (lf 139650191573046) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925283) (lf 9371900858127027437632) (lf 1925283) (lf 1925283)) (node (lf 3449251) (lf 1130534361507938372) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 3326231) (lf 138005219688566) (lf 155659)) (node (lf 1044928033423917192) (lf 819750800632234030) (lf 1071975465952673840) (lf 1044928033423917192)) (node (lf 57730333745221) (lf 117661435084876) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 9371900864724097204300) (lf 15906676901) (lf 15906676901))) (node (node (lf 11342520453) (lf 3391821) (lf 1044943974328762376) (lf 11342520453)) (node (lf 8781505959233624260750) (lf 963875879145463872) (lf 9076870070726705397868) (lf 8781505959233624260750)) (node (lf 16174948557) (lf 7084360459103108497438) (lf 16174948557) (lf 16174948557)) (node (lf 139104127590573) (lf 936833944040112140) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46731190509587) (lf 3383707) (lf 6789149498030877360148) (lf 46731190509587)) (node (lf 135802505322647) (lf 1080987066810892384) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571270) (lf 139649252048968) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662547) (lf 828747553654112278) (lf 16443662547) (lf 16443662547))) (node (node (lf 1843359) (lf 107212853280796) (lf 8707745998485074772004) (lf 1843359)) (node (lf 16980091037) (lf 98967589650476) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 8855392014166615818286) (lf 8523604055) (lf 8523604055)) (node (lf 134155989614776) (lf 13288824880) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 1130534362850115672) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 1080959575597277230) (lf 8781623057767711047736) (lf 59926403964965)) (node (lf 44535388872717) (lf 123159664394326) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577847527) (lf 10402881584) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797121271134789636) (lf 3359063) (lf 891802895568371724) (lf 9887797121271134789636)) (node (lf 12282388627) (lf 116553870278723) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 1080950779504345118) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826438291503) (lf 747682759824424974) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 47832447049751) (lf 1597608) (lf 8781587009179482718228) (lf 47832447049751)) (node (lf 12953526455) (lf 1144052852273938499) (lf 12953526455) (lf 12953526455)) (node (lf 123159866687700) (lf 1144052855092527228) (lf 123159866687700) (lf 123159866687700)) (node (lf 139104664576213) (lf 1130538756467507222) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10773348923200854310916) (lf 954849988058832926) (lf 8707836070477622345764) (lf 10773348923200854310916)) (node (lf 17114341567) (lf 112161863598126) (lf 17114341567) (lf 17114341567)) (node (lf 15101321433) (lf 1008905279020580916) (lf 15101321433) (lf 15101321433)) (node (lf 9335178535360133824700) (lf 882806692436803640) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000375941) (lf 3211569) (lf 1108015258960576620) (lf 10000375941)) (node (lf 1062952877763674276) (lf 1080962874132160564) (lf 8781695121958818873412) (lf 1062952877763674276)) (node (lf 130305886822541) (lf 918826693429919772) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175145189) (lf 828747552714588168) (lf 16175145189) (lf 16175145189))) (node (node (lf 9961448981879698046982) (lf 3539297) (lf 891795199121080334) (lf 9961448981879698046982)) (node (lf 93091568025198314593337380) (lf 1080976071694614604) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771141) (lf 864786797241565230) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144045712696983726) (lf 1130534357884059662) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1269787) (lf 1335368) (lf 936831191234248726) (lf 1269787)) (node (lf 2056381) (lf 138548935098396) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 94563235069996) (lf 2056403) (lf 2056403)) (node (lf 13798732086116386390070) (lf 1062939682415673380) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 30239724199943) (lf 116561320149076) (lf 1044943976342028326) (lf 30239724199943)) (node (lf 614467) (lf 131953475846196) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 954868679756546112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8389533761) (lf 108864805756996) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 8707610875103090622472) (lf 11208302727)) (node (lf 91276186993368266130636814) (lf 1080963977066709046) (lf 1099008064738984044) (lf 91276186993368266130636814)) (node (lf 1712209) (lf 9298023790048298139676) (lf 1712209) (lf 1712209)) (node (lf 68726792233005) (lf 1130537656016338952) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1712269) (lf 3195253) (lf 1107963581577953294) (lf 1712269)) (node (lf 31339772796951) (lf 963886874261880899) (lf 31339772796951) (lf 31339772796951)) (node (lf 12618104422856315822162) (lf 1144013272673927220) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 7584161841) (lf 936833944576983060) (lf 7584161841) (lf 7584161841))) (node (node (lf 1302559) (lf 15033720928) (lf 8707610890496253411364) (lf 1302559)) (node (lf 8389140541) (lf 139648580960286) (lf 8389140541) (lf 8389140541)) (node (lf 15101305045) (lf 819750794927980590) (lf 15101305045) (lf 15101305045)) (node (lf 9372058511608756486326) (lf 1130517866820010022) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8486322024707362447522) (lf 107213927022636) (lf 972885277557686320) (lf 8486322024707362447522)) (node (lf 125908377247941) (lf 116561118134336) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 8855446067257749012544) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 1130538759554515012) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 1130531063778312272) (lf 1204357)) (node (lf 1400875) (lf 878307492130979886) (lf 1099008059235991600) (lf 1400875)) (node (lf 48933703852041) (lf 139651667968076) (lf 48933703852041) (lf 48933703852041)) (node (lf 9003074085041038983332) (lf 1080980466318344270) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476770955) (lf 3359055) (lf 1107994369112064008) (lf 11476770955)) (node (lf 62126769446957) (lf 1080969474624847936) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 9371756724247253647390) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368016167084) (lf 1130531059214909452) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10182981059645083369476) (lf 3506559) (lf 828743699055116308) (lf 10182981059645083369476)) (node (lf 9076653869361651925142) (lf 1135030259721961539) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 123156577386574) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16309182643) (lf 108862054252566) (lf 16309182643) (lf 16309182643))) (node (node (lf 15101075613) (lf 92369916772382) (lf 1044943976207810596) (lf 15101075613)) (node (lf 4362592303) (lf 112161729380396) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 864790089333997620) (lf 8523603999) (lf 8523603999)) (node (lf 2089211) (lf 118757658394672) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 1130533264412213352) (lf 2483101701)) (node (lf 59926672416781) (lf 1144009971319988270) (lf 936857587298205764) (lf 59926672416781)) (node (lf 100344237589254090412032012) (lf 131956428636256) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781927) (lf 698134917183275016) (lf 16577781927) (lf 16577781927))) (node (node (lf 13758472325) (lf 3277145) (lf 108861046784012) (lf 13758472325)) (node (lf 1482805) (lf 131954482479176) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 9371909846634584522782) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203907735787) (lf 828747553117241358) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 118208171532435) (lf 11678277678) (lf 6125057705276382412822) (lf 118208171532435)) (node (lf 12416622761) (lf 94568469331996) (lf 12416622761) (lf 12416622761)) (node (lf 1007699) (lf 8855220876281263800364) (lf 1007699) (lf 1007699)) (node (lf 16980549813) (lf 137999715532836) (lf 16980549813) (lf 16980549813))) (node (node (lf 125905692598437) (lf 1080950779504255006) (lf 828753594659766310) (lf 125905692598437)) (node (lf 12819226783) (lf 123156980039726) (lf 12819226783) (lf 12819226783)) (node (lf 15101272273) (lf 9298122882434240004148) (lf 15101272273) (lf 15101272273)) (node (lf 1148555360443678942) (lf 936849887965347896) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13221666949) (lf 3424565) (lf 1130538762373087342) (lf 13221666949)) (node (lf 1062952877763625100) (lf 1144021519816441908) (lf 972891882009591888) (lf 1062952877763625100)) (node (lf 8707854109071898132620) (lf 7527046286976412385308) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 138001997955080) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745353871) (lf 3211625) (lf 7674584203072756809742) (lf 11745353871)) (node (lf 134702591025317) (lf 1135019264605519939) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 954858789789138990) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856946225) (lf 738675560972320788) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1302683) (lf 13690830915) (lf 8707691947592964833302) (lf 1302683)) (node (lf 2056383) (lf 95668115193886) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 9298077842039919706156) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577880247) (lf 1130537657895387172) (lf 16577880247) (lf 16577880247))) (node (node (lf 10847144907794593103878) (lf 138549740724348) (lf 8781623047872106397734) (lf 10847144907794593103878)) (node (lf 1663171) (lf 12214403126) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 7896125303430559924288) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 1130517868833275972) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 936823494652854280) (lf 13355835527)) (node (lf 91277957943850287122137102) (lf 1135007169977540662) (lf 8781623070961850581072) (lf 91277957943850287122137102)) (node (lf 53331750412361) (lf 8855355975473992138780) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873101) (lf 698139315498287116) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1543675923) (lf 3277175) (lf 1044943974731415566) (lf 1543675923)) (node (lf 65424767508503) (lf 1080980466318344259) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856315822102) (lf 1144014372185554998) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 132507192107217) (lf 1130531059751780372) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10551960965571011592206) (lf 16107044931) (lf 882795691481890852) (lf 10551960965571011592206)) (node (lf 4094009373) (lf 12215189558) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 9297978763947629002798) (lf 14832804045) (lf 14832804045)) (node (lf 16577798361) (lf 1130531060959739942) (lf 16577798361) (lf 16577798361))) (node (node (lf 101716168335525) (lf 107213927071788) (lf 114362497499184) (lf 101716168335525)) (node (lf 1026932878448541828) (lf 138551351017536) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258149) (lf 9372026958916594040896) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 118760544624728) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 1130537660848177232) (lf 1204359)) (node (lf 11611234443) (lf 107214061240366) (lf 8781532985775163473976) (lf 11611234443)) (node (lf 5302231115) (lf 16107044942) (lf 5302231115) (lf 5302231115)) (node (lf 7047274535) (lf 1144046255204073550) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 3178833) (lf 8707836055084459556872) (lf 1155085)) (node (lf 1466419) (lf 1135012667535679552) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 7822284265248361283614) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007367613317292) (lf 1130534357749841932) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 810733704834072708) (lf 10469269532) (lf 1098959680723877908) (lf 810733704834072708)) (node (lf 1515577) (lf 1144037463741677664) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 1080981569588297814) (lf 48934106603593) (lf 48934106603593)) (node (lf 68727329300533) (lf 972862741730230294) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 319523) (lf 783713201077731358) (lf 1107994370991112228) (lf 319523)) (node (lf 4228309023) (lf 123156845821996) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 8265006135112823734324) (lf 17114587351) (lf 17114587351)) (node (lf 8389566573) (lf 129752774836272) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 1130537662458789992) (lf 4630618117)) (node (lf 90673421184014633310388236) (lf 107214463893556) (lf 1098987173883838532) (lf 90673421184014633310388236)) (node (lf 130305886871749) (lf 139654083887216) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282160193960349040712) (lf 698139315229851656) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112710479093893) (lf 3473755) (lf 972886380559138828) (lf 112710479093893)) (node (lf 64324987412517) (lf 139651063988296) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 94569274867756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203907735727) (lf 138001998004238) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118209782210711) (lf 12080144436) (lf 8707601875600417259542) (lf 118209782210711)) (node (lf 516139) (lf 105563585773596) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 8264952087519248678956) (lf 1810635) (lf 1810635)) (node (lf 139104664461525) (lf 108862657298459) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99517413499013) (lf 95668787241006) (lf 1062940778772693030) (lf 99517413499013)) (node (lf 1581121) (lf 100067638165556) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 7527136373262611120182) (lf 942181) (lf 942181)) (node (lf 9408965512754617893054) (lf 1044936279022436408) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 891795198718427144) (lf 1006706695)) (node (lf 26941189316623) (lf 918834384642531382) (lf 1098992671576195152) (lf 26941189316623)) (node (lf 44535523139599) (lf 783712101901647900) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943819) (lf 1130522262853320712) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722761) (lf 3342697) (lf 9002749776382260445198) (lf 9597722761)) (node (lf 6936804533563976614036) (lf 117653516173379) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406036) (lf 1135002774884286510) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584210993) (lf 85222083657748) (lf 7584210993) (lf 7584210993))) (node (node (lf 33537050976269) (lf 1597518) (lf 972886381230227478) (lf 33537050976269)) (node (lf 1400987) (lf 10603790366) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 9298122878036193493036) (lf 8389402717) (lf 8389402717)) (node (lf 16577781975) (lf 137999849750566) (lf 16577781975) (lf 16577781975))) (node (node (lf 96218610196615) (lf 783720896249823267) (lf 108863999639600) (lf 96218610196615)) (node (lf 42336097181701) (lf 117659958689846) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892547) (lf 963875879145553984) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 1130531062973005892) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 3547567) (lf 8781478916191355863048) (lf 1122313)) (node (lf 105015105872015) (lf 105557948653632) (lf 8781713142954398154832) (lf 105015105872015)) (node (lf 62127843418185) (lf 9298113862040845713436) (lf 62127843418185) (lf 62127843418185)) (node (lf 130307900154029) (lf 1130493675819008012) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10134659219) (lf 3219847) (lf 6051207677487115059220) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 1144030866671910996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 1080969474960392256) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507124990184) (lf 1130537656821645332) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10671546511) (lf 16912449603) (lf 1071946878650023972) (lf 10671546511)) (node (lf 12953559213) (lf 1376334) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 8855301942174068244526) (lf 14832738461) (lf 14832738461)) (node (lf 16443580601) (lf 1130534359494672422) (lf 16443580601) (lf 16443580601))) (node (node (lf 128105521160359) (lf 1008900880973979692) (lf 130855172161584) (lf 128105521160359)) (node (lf 126458200121538) (lf 14227767368) (lf 126458200121538) (lf 126458200121538)) (node (lf 7852564517) (lf 1080976068271767624) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 138004280164456) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 134153707413620) (lf 155653)) (node (lf 128105521160329) (lf 1135014320024813612) (lf 1062963868517138480) (lf 128105521160329)) (node (lf 48933703852101) (lf 17046683720) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241445) (lf 1135030259721961544) (lf 15638241445) (lf 15638241445))) (node (node (lf 145140366778374) (lf 3293509) (lf 8707745983091911983112) (lf 145140366778374)) (node (lf 1071952929991475342) (lf 107215269249088) (lf 9003083083436616695896) (lf 1071952929991475342)) (node (lf 12396716473473078755400) (lf 1008898686111711262) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104396091565) (lf 882790748511567884) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 6125057704176870785044) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 1135024762163740739) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 123156577386568) (lf 135804653068487) (lf 135804653068487)) (node (lf 1990771) (lf 85222217875478) (lf 1990771) (lf 1990771))) (node (node (lf 12953313437) (lf 711654507528044572) (lf 7674728330355460833316) (lf 12953313437)) (node (lf 16980091061) (lf 16912810108) (lf 16980091061) (lf 16980091061)) (node (lf 8523620447) (lf 1080959575597318190) (lf 8523620447) (lf 8523620447)) (node (lf 135256306548920) (lf 138001057775664) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 1597579) (lf 3178789) (lf 1062968269717995608) (lf 1597579)) (node (lf 1417261) (lf 1008901980485607470) (lf 1062958376059502648) (lf 1417261)) (node (lf 44535388921925) (lf 131955623329876) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577798375) (lf 9372026976508780085344) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887652997285959254020) (lf 3424597) (lf 9076861008551869251592) (lf 9887652997285959254020)) (node (lf 12282405043) (lf 112163272884296) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 9371810767442782191646) (lf 1744981) (lf 1744981)) (node (lf 69826438324303) (lf 698140415144149006) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 954862087519248516) (lf 10603749406) (lf 1044943975134068756) (lf 954862087519248516)) (node (lf 106115288719541) (lf 1144046255204073539) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564384981) (lf 1144037461929738336) (lf 14564384981) (lf 14564384981)) (node (lf 16980549875) (lf 1071941933532561430) (lf 16980549875) (lf 16980549875))) (node (node (lf 1351717) (lf 86866250981406) (lf 9002947946860493013028) (lf 1351717)) (node (lf 12953575607) (lf 100067235512366) (lf 12953575607) (lf 12953575607)) (node (lf 6510321753) (lf 1144013269854912564) (lf 6510321753) (lf 6510321753)) (node (lf 1139548161054703804) (lf 138005084799024) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 10000343173) (lf 3457327) (lf 1130537662727225452) (lf 10000343173)) (node (lf 130304812884133) (lf 963869282075697204) (lf 8560262135479863541828) (lf 130304812884133)) (node (lf 130306155323533) (lf 783718704608559132) (lf 130306155323533) (lf 130306155323533)) (node (lf 1621357445551784008) (lf 1130494775062216712) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 43432789794827) (lf 3408225) (lf 7674512145478718750734) (lf 43432789794827)) (node (lf 33538661720085) (lf 963882483530252364) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704470319301) (lf 1135001675372658732) (lf 134704470319301) (lf 134704470319301)) (node (lf 1080995317913796782) (lf 1130531059349127182) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 963870385950048390) (lf 12886237248) (lf 891803995751104534) (lf 963870385950048390)) (node (lf 1548467) (lf 117658213859356) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 8265006130714777223212) (lf 2056415) (lf 2056415)) (node (lf 69826975260759) (lf 1130517866685792292) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8412526037914533249156) (lf 11274879011) (lf 8781532975879558823974) (lf 8412526037914533249156)) (node (lf 12953559225) (lf 116560312827956) (lf 12953559225) (lf 12953559225)) (node (lf 876611) (lf 100060793208886) (lf 876611) (lf 876611)) (node (lf 8523751489) (lf 1130537659237564472) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 2617434119) (lf 3359035) (lf 8707601867903835865096) (lf 2617434119)) (node (lf 61026049810447) (lf 963870381587324982) (lf 1098997069622706264) (lf 61026049810447)) (node (lf 12322848423588720623630) (lf 7527136358968959959068) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 68727060930605) (lf 1071941932593037320) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1712271) (lf 3285391) (lf 828740400520232974) (lf 1712271)) (node (lf 9002857885867424645268) (lf 138546787237955) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106587159) (lf 1008905283852566580) (lf 48934106587159) (lf 48934106587159)) (node (lf 7584194609) (lf 108862054236180) (lf 7584194609) (lf 7584194609))) (node (node (lf 85837127663780156267462668) (lf 14362632278) (lf 9076861016248450646038) (lf 85837127663780156267462668)) (node (lf 4362575925) (lf 123155906297886) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 8264952088618760306734) (lf 8389369933) (lf 8389369933)) (node (lf 140204310323415) (lf 108862792491046) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 100617059360903) (lf 864785697394393132) (lf 1107986671322202160) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 12885491776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 8855401031261475225664) (lf 1990851) (lf 1990851)) (node (lf 3482023) (lf 1098986071620747332) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 972891879123910736) (lf 77978150488493595035746308)) (node (lf 8560118005452542083208) (lf 819750794189783086) (lf 1098997064119550000) (lf 8560118005452542083208)) (node (lf 48933166948361) (lf 123158993305676) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 8855401037858544992332) (lf 16443547845) (lf 16443547845))) (node (node (lf 92368171745412) (lf 3440973) (lf 1062958372838277128) (lf 92368171745412)) (node (lf 35737416622125) (lf 963877535526600768) (lf 9076897092324469669996) (lf 35737416622125)) (node (lf 16175079633) (lf 8264952079822667284510) (lf 16175079633) (lf 16175079633)) (node (lf 130307497500845) (lf 1130517865075179532) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46732801122323) (lf 3408255) (lf 7674593213570546450452) (lf 46732801122323)) (node (lf 135801968320663) (lf 1080987063388209219) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 1008918477992099916) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662515) (lf 1130504671606538262) (lf 16443662515) (lf 16443662515))) (node (node (lf 15101075615) (lf 918820090991370268) (lf 8781532974780047196196) (lf 15101075615)) (node (lf 9298023808193998979228) (lf 100067101294636) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6376054815) (lf 9371954891426951331886) (lf 6376054815) (lf 6376054815)) (node (lf 1024123) (lf 16845946928) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1089541) (lf 3309861) (lf 1098997064119549979) (lf 1089541)) (node (lf 26941055082509) (lf 1135002771931029550) (lf 9002983986652628320312) (lf 26941055082509)) (node (lf 59928820162573) (lf 131955757547606) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911047) (lf 107762542403652) (lf 16040911047) (lf 16040911047))) (node (node (lf 11610988683) (lf 3408215) (lf 7674584201973245181964) (lf 11610988683)) (node (lf 16308953267) (lf 116561319460936) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 1144001175227056158) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826438094895) (lf 1130494775464869902) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10256632915856606773254) (lf 11544059948) (lf 8560262109091584475156) (lf 10256632915856606773254)) (node (lf 12416639145) (lf 1144052856904466556) (lf 12416639145) (lf 12416639145)) (node (lf 761939) (lf 6641611587432091074604) (lf 761939) (lf 761939)) (node (lf 139104664576181) (lf 747687708499165220) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10773348927598900822020) (lf 963857187447791646) (lf 8781623046772594769956) (lf 10773348927598900822020)) (node (lf 12819292335) (lf 11677581358) (lf 12819292335) (lf 12819292335)) (node (lf 15101321425) (lf 1080962874132250676) (lf 15101321425) (lf 15101321425)) (node (lf 2089087) (lf 1130511270958104632) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074117765) (lf 3244337) (lf 1130538762238869612) (lf 11074117765)) (node (lf 1062944631225090188) (lf 1135006073083625524) (lf 9003074065242245660740) (lf 1062944631225090188)) (node (lf 8707854109071898132676) (lf 1134999475544096796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638241449) (lf 882790748243132424) (lf 15638241449) (lf 15638241449))) (node (node (lf 9961593105863866925062) (lf 3309923) (lf 6125057700878335901710) (lf 9961593105863866925062)) (node (lf 93091568025198314593337364) (lf 1080976068271767619) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307415701) (lf 95668786495534) (lf 119311307415701) (lf 119311307415701)) (node (lf 1974385) (lf 1098963530759962638) (lf 1974385) (lf 1974385))) (node (node (lf 237595) (lf 589891) (lf 1062931982679670806) (lf 237595)) (node (lf 1564851) (lf 139648446742556) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 954857684640268332) (lf 1728667) (lf 1728667)) (node (lf 13798700558169410289718) (lf 1130533259848810532) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 56628540203047) (lf 117660831776854) (lf 7969930279830390702118) (lf 56628540203047)) (node (lf 680003) (lf 138550545711156) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 1008911876090298432) (lf 1892581) (lf 1892581)) (node (lf 8389402689) (lf 108864805494852) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 13355786375) (lf 3522875) (lf 828737101985349640) (lf 13355786375)) (node (lf 91277957943850287122169894) (lf 1080963973643788342) (lf 1108015263993741420) (lf 91277957943850287122169894)) (node (lf 44535523156041) (lf 9371810766343270563868) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016382146554406048989228) (lf 1107970729612066824) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1712265) (lf 3277173) (lf 891820487888896014) (lf 1712265)) (node (lf 34638441930775) (lf 963886881576763476) (lf 34638441930775) (lf 34638441930775)) (node (lf 12617996333166656897046) (lf 864791195288076342) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 62129454063665) (lf 936830094608564244) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 34636696838159) (lf 15033172035) (lf 9002758795676143108132) (lf 34636696838159)) (node (lf 4094074925) (lf 11544100908) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 7896026214343152943150) (lf 15101305037) (lf 15101305037)) (node (lf 16577896681) (lf 972868789379727398) (lf 16577896681) (lf 16577896681))) (node (node (lf 8486285992611741450374) (lf 918828892922937388) (lf 1062957271447273520) (lf 8486285992611741450374)) (node (lf 117111747289221) (lf 117660629778496) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 9298167925027583557696) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 114362498113616) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 1062963871671484496) (lf 1335429)) (node (lf 3154485291) (lf 95662343831587) (lf 1108015258624950320) (lf 3154485291)) (node (lf 57729796874249) (lf 14227767374) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 1144030862041055310) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3408207) (lf 7969930263337716285448) (lf 13624254603)) (node (lf 1369129474381430828) (lf 1080969471201927232) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7718215763) (lf 8264961087021922041886) (lf 7718215763) (lf 7718215763)) (node (lf 8855504637150434525356) (lf 1062934733606715404) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516339626131) (lf 3539327) (lf 936830091722620948) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 1135030264486920288) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 138549740404814) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056519836713138) (lf 138001998069782) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1843393) (lf 774708756708950046) (lf 1062958374717325348) (lf 1843393)) (node (lf 4362592287) (lf 11543363628) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 7527136372163099492404) (lf 15101321431) (lf 15101321431)) (node (lf 2056435) (lf 138003205521456) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630585349) (lf 3227943) (lf 1071984265065775208) (lf 4630585349)) (node (lf 59926403915789) (lf 819754099167117364) (lf 972886384317235268) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 138553498501216) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15503777959) (lf 1130480481410842632) (lf 15503777959) (lf 15503777959))) (node (node (lf 11611119757) (lf 3359067) (lf 8707691942095406694412) (lf 11611119757)) (node (lf 31339638579237) (lf 138546787188803) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 9372080983420424912926) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192090799) (lf 882790748645785614) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782145171) (lf 11677491246) (lf 738672805482364950) (lf 118209782145171)) (node (lf 12953526441) (lf 95667980976156) (lf 12953526441) (lf 12953526441)) (node (lf 104576584825608356753915930) (lf 7084360466799689891884) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443547861) (lf 828752501791981604) (lf 16443547861) (lf 16443547861))) (node (node (lf 99517145063557) (lf 1134993975838007326) (lf 108862791614502) (lf 99517145063557)) (node (lf 17114325167) (lf 131953073193006) (lf 17114325167) (lf 17114325167)) (node (lf 1013431976714764496) (lf 9298239976024551850036) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1148555360443678910) (lf 1130517868027969592) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 13221798021) (lf 3506485) (lf 7969624018563054534664) (lf 13221798021)) (node (lf 1433647) (lf 864791188510081078) (lf 1044949476047650896) (lf 1433647)) (node (lf 8707854107422429315212) (lf 8264916049926136627228) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742795) (lf 936833943771676680) (lf 7315742795) (lf 7315742795))) (node (node (lf 96217938911371) (lf 3228009) (lf 7969732108252646506510) (lf 96217938911371)) (node (lf 134702591025301) (lf 1135019269370642508) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 963865989043896366) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584211049) (lf 1130493676355878932) (lf 7584211049) (lf 7584211049))) (node (node (lf 1269907) (lf 13691805772) (lf 891820488425766934) (lf 1269907)) (node (lf 1466539) (lf 98966650126366) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 9371864818334892130348) (lf 1810525) (lf 1810525)) (node (lf 17114783975) (lf 1107975678689460260) (lf 17114783975) (lf 17114783975))) (node (node (lf 10847144912192639614982) (lf 138551552704636) (lf 9003074048749571244070) (lf 10847144912192639614982)) (node (lf 1728707) (lf 112162400469046) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 8855355995265201438784) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 972885282054144068) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208417415) (lf 3440961) (lf 972852292208689160) (lf 11208417415)) (node (lf 91277957943849737030778894) (lf 1135014320695902262) (lf 9002983999846767853648) (lf 91277957943849737030778894)) (node (lf 62127843434569) (lf 9298077833243826683932) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057873069) (lf 666609718919331852) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3422724115) (lf 3342711) (lf 8781587005880947834894) (lf 3422724115)) (node (lf 65424633258007) (lf 1080980471888609364) (lf 65424633258007) (lf 65424633258007)) (node (lf 12618104422856248672278) (lf 105564391145536) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 132507192074449) (lf 1062934734143586324) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551960982613777399830) (lf 16107724912) (lf 108862657396772) (lf 10551960982613777399830)) (node (lf 8389107757) (lf 12886278208) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 9371765740242601426990) (lf 16980353237) (lf 16980353237)) (node (lf 16577798329) (lf 1062940781927301158) (lf 16577798329) (lf 16577798329))) (node (node (lf 92919941079177) (lf 954857684640227372) (lf 118760544075824) (lf 92919941079177)) (node (lf 1026937276495052932) (lf 139650862661696) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693637) (lf 9372081002112122585152) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 138003206422616) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 1107999867945271376) (lf 1335431)) (node (lf 15772000427) (lf 918829986595848227) (lf 9002893914660080746552) (lf 15772000427)) (node (lf 15772262603) (lf 16912449614) (lf 15772262603) (lf 15772262603)) (node (lf 7986864231) (lf 9298239994716249522262) (lf 7986864231) (lf 7986864231))) (node (node (lf 24740957888523) (lf 3244369) (lf 8781623031379431981064) (lf 24740957888523)) (node (lf 3691421747) (lf 1135014321366990912) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 7896071241543333707806) (lf 16309199059) (lf 16309199059)) (node (lf 1957999) (lf 1098963530625744908) (lf 1957999) (lf 1957999))) (node (node (lf 954848892909928580) (lf 10940022812) (lf 9076626827968315326484) (lf 954848892909928580)) (node (lf 35737953558581) (lf 1135039058432458864) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 1135024765116842070) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329169461) (lf 1044920335768289302) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1351843) (lf 810734798842003486) (lf 7969930278730879074340) (lf 1351843)) (node (lf 8523341879) (lf 131952938975276) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 8855301945472603127860) (lf 14967038111) (lf 14967038111)) (node (lf 8389500989) (lf 138004547862576) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 2483200005) (lf 3375405) (lf 1130538761970434152) (lf 2483200005)) (node (lf 90673421238059478307651596) (lf 918833285130903604) (lf 1107994373138595908) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 139654889193596) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621357445551800420) (lf 698140414741495816) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 112711552835717) (lf 3490139) (lf 1044943974597197836) (lf 112711552835717)) (node (lf 64324987412501) (lf 112155421147203) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974708232082422267924) (lf 918828893258481708) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140203773485231) (lf 936833944174329870) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118209782145159) (lf 13087703092) (lf 9002749780780306956310) (lf 118209782145159)) (node (lf 1007679) (lf 10469572636) (lf 1007679) (lf 1007679)) (node (lf 2056413) (lf 8855247897879028072492) (lf 2056413) (lf 2056413)) (node (lf 139104664461493) (lf 108862658273316) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 125906229502117) (lf 107214062026798) (lf 1071947978161651750) (lf 125906229502117)) (node (lf 35738222010417) (lf 105565196386356) (lf 35738222010417) (lf 35738222010417)) (node (lf 827459) (lf 864791189248278582) (lf 827459) (lf 827459)) (node (lf 8523849841) (lf 1130531062167699512) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1543577607) (lf 3473719) (lf 8707538817509052563464) (lf 1543577607)) (node (lf 61026184060967) (lf 100066497511478) (lf 1107999870830952528) (lf 61026184060967)) (node (lf 61029271347279) (lf 8855220867485170778140) (lf 61029271347279) (lf 61029271347279)) (node (lf 16040943787) (lf 1044920334828765192) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171597) (lf 3195245) (lf 9076536752677232869390) (lf 1171597)) (node (lf 9002857885867424759972) (lf 123151745400899) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9002984002601856041108) (lf 1144009974139043886) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856716849) (lf 137998641790996) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 51129237020685) (lf 14227767331) (lf 1044943975268286486) (lf 51129237020685)) (node (lf 2056363) (lf 112160789856286) (lf 2056363) (lf 2056363)) (node (lf 6510321693) (lf 9298239971626505338924) (lf 6510321693) (lf 6510321693)) (node (lf 16577781943) (lf 828753601303609382) (lf 16577781943) (lf 16577781943))) (node (node (lf 127005338443943) (lf 783720904101576748) (lf 936849882931986480) (lf 127005338443943)) (node (lf 46734143692805) (lf 123157516910646) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892515) (lf 1008911876090347584) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 1062957274601717828) (lf 3293443) (lf 3293443)))) (node (node (node (lf 145136138895364) (lf 3178821) (lf 891820487486242824) (lf 145136138895364)) (node (lf 131404458746023) (lf 107215269199936) (lf 9076861048134287851600) (lf 131404458746023)) (node (lf 62128917192781) (lf 774711505488019486) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091621) (lf 747682759690207244) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013707411) (lf 3375485) (lf 6124994653782087483412) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 1008923970718318659) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 1135012670488936512) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919587536) (lf 1130538756333289492) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12819095703) (lf 16913031292) (lf 891813892295426084) (lf 12819095703)) (node (lf 12953559197) (lf 14228455508) (lf 12953559197) (lf 12953559197)) (node (lf 16980353181) (lf 9371810776238875213870) (lf 16980353181) (lf 16980353181)) (node (lf 16443449529) (lf 1130537658029604902) (lf 16443449529) (lf 16443449529))) (node (node (lf 128104447402121) (lf 1080958479508570156) (lf 134153707094064) (lf 128104447402121)) (node (lf 117661100425350) (lf 14362001480) (lf 117661100425350) (lf 117661100425350)) (node (lf 6778560549) (lf 1144026463994478664) (lf 6778560549) (lf 6778560549)) (node (lf 3162383) (lf 129755660902508) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 90119) (lf 3162391) (lf 138005085470836) (lf 90119)) (node (lf 828755251310133384) (lf 1144008871808360492) (lf 1071971067906097200) (lf 828755251310133384)) (node (lf 57729796874309) (lf 13690847308) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 1144026463994495052) (lf 16443613413) (lf 16443613413))) (node (node (lf 145140366778372) (lf 3342661) (lf 936857583271673864) (lf 145140366778372)) (node (lf 1071961176664260750) (lf 954868679756505152) (lf 8781713156148537688168) (lf 1071961176664260750)) (node (lf 132506252353741) (lf 1134999475678314526) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057627309) (lf 1130511268005314572) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1220629) (lf 3539325) (lf 891802896105242644) (lf 1220629)) (node (lf 100617327796375) (lf 1135024766928781398) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976533143) (lf 131952670539848) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986913395) (lf 82471626866710) (lf 7986913395) (lf 7986913395))) (node (node (lf 15100797085) (lf 92369916755996) (lf 7969876235535350530084) (lf 15100797085)) (node (lf 12684992669) (lf 17047027838) (lf 12684992669) (lf 12684992669)) (node (lf 6510338079) (lf 1144009971320029230) (lf 6510338079) (lf 6510338079)) (node (lf 1108019664322756792) (lf 107762541953072) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1335443) (lf 3195173) (lf 1130533263338471512) (lf 1335443)) (node (lf 26941055131685) (lf 1008913530592428078) (lf 7969930289725995352120) (lf 26941055131685)) (node (lf 51132727140421) (lf 138552693194836) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638257863) (lf 9372081019704308629600) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797112474035109892) (lf 3473749) (lf 9003083039456151584776) (lf 9887797112474035109892)) (node (lf 12148170899) (lf 5235081283) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369477) (lf 86866653675550) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826438324271) (lf 1130485979371716622) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1237015) (lf 13087522846) (lf 1071965572898340884) (lf 1237015)) (node (lf 12416639157) (lf 1144046259834699888) (lf 12416639157) (lf 12416639157)) (node (lf 15101272279) (lf 1135039058768003184) (lf 15101272279) (lf 15101272279)) (node (lf 16443662549) (lf 1130534358420930582) (lf 16443662549) (lf 16443662549))) (node (node (lf 29140078338053) (lf 86866653634590) (lf 9076734923155465437220) (lf 29140078338053)) (node (lf 12953575599) (lf 105564793733166) (lf 12953575599) (lf 12953575599)) (node (lf 6510288977) (lf 8855355988668131672116) (lf 6510288977) (lf 6510288977)) (node (lf 1139548161054572732) (lf 135250333057072) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11074084997) (lf 3506479) (lf 1108015258624950299) (lf 11074084997)) (node (lf 130303739076749) (lf 1008905283517022260) (lf 8707836088069808390212) (lf 130303739076749)) (node (lf 130306960629957) (lf 819747501627588636) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145191) (lf 85221278351368) (lf 16175145191) (lf 16175145191))) (node (node (lf 25840603750407) (lf 3473761) (lf 6051207674188580175886) (lf 25840603750407)) (node (lf 64324987297813) (lf 1008918473160097859) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 810743601713020974) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144046262788374702) (lf 1062934733740933134) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 963870386419851398) (lf 12885450816) (lf 828744798566744086) (lf 963870386419851398)) (node (lf 1548459) (lf 123155772080156) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 8855301941074556616748) (lf 1826971) (lf 1826971)) (node (lf 69826975031351) (lf 972867689868099620) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8412526040113556504708) (lf 11275624520) (lf 936857585284939814) (lf 8412526040113556504708)) (node (lf 106115624304824) (lf 117659824472116) (lf 106115624304824) (lf 106115624304824)) (node (lf 942147) (lf 1144014369366540342) (lf 942147) (lf 942147)) (node (lf 8523620417) (lf 1107986673805738040) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 8781388844198808289288) (lf 9597689991)) (node (lf 34637770711055) (lf 1008906383028650038) (lf 1099005865715728488) (lf 34637770711055)) (node (lf 100949364644900102929465358) (lf 864776895597117468) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722466349) (lf 1130534357481406472) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1155209) (lf 3482023) (lf 936826793187737614) (lf 1155209)) (node (lf 1499191) (lf 138551552344142) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 1080962877890625588) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129722499121) (lf 108861584269332) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10537312397) (lf 14362001475) (lf 891803996690628644) (lf 10537312397)) (node (lf 4362575917) (lf 131951999451166) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 7084369475098456277038) (lf 6241755165) (lf 6241755165)) (node (lf 140204310323383) (lf 138001998200870) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 127005875364007) (lf 864785690951942188) (lf 108864805044272) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 112163071557696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 9298122889031309770816) (lf 1990819) (lf 1990819)) (node (lf 3514795) (lf 1130537660042870852) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 1130522267685158992) (lf 1106053)) (node (lf 1044936279962468488) (lf 864786796906020910) (lf 1062977062656868400) (lf 1044936279962468488)) (node (lf 57729259970569) (lf 131955086458956) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 9298122895628379537484) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 3457357) (lf 1071965572093034504) (lf 1006739467)) (node (lf 62125695688749) (lf 1008911880586788928) (lf 62125695688749) (lf 62125695688749)) (node (lf 131956429430988) (lf 8855247890182446678046) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104127393965) (lf 972862741059141644) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 29139004465157) (lf 3441023) (lf 9002758786880050085908) (lf 29139004465157)) (node (lf 7010591510958326464662) (lf 1080987068958376032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 1080976072030158924) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880275) (lf 882790749182656534) (lf 16577880275) (lf 16577880275))) (node (node (lf 1581213) (lf 918841536836894748) (lf 936857585150722084) (lf 1581213)) (node (lf 1564735) (lf 105564659515436) (lf 1564735) (lf 1564735)) (node (lf 8523604047) (lf 9372026949020989390894) (lf 8523604047) (lf 8523604047)) (node (lf 1040507) (lf 114359611818032) (lf 1040507) (lf 1040507)))) (node (node (node (lf 872488965) (lf 3326245) (lf 1130538760896692312) (lf 872488965)) (node (lf 59926672416805) (lf 1135014320159031342) (lf 8781713129760258621496) (lf 59926672416805)) (node (lf 59928551661581) (lf 138552827412566) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911015) (lf 127553751703656) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758472331) (lf 3424599) (lf 828739301008605196) (lf 13758472331)) (node (lf 16308920467) (lf 117653516124227) (lf 16308920467) (lf 16308920467)) (node (lf 48933972254741) (lf 8265105202209998159902) (lf 48933972254741) (lf 48933972254741)) (node (lf 110621361578709332567834670) (lf 85221681004558) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10256777044238822162438) (lf 11543273516) (lf 8707836061681529323540) (lf 10256777044238822162438)) (node (lf 106115288703145) (lf 86871887822876) (lf 106115288703145) (lf 106115288703145)) (node (lf 761931) (lf 6715398563727063498796) (lf 761931) (lf 761931)) (node (lf 16980549861) (lf 1130494776941264932) (lf 16980549861) (lf 16980549861))) (node (node (lf 99517413531813) (lf 1008893184392585246) (lf 9002983975657512042532) (lf 99517413531813)) (node (lf 12819292319) (lf 116559910174766) (lf 12819292319) (lf 12819292319)) (node (lf 15101305049) (lf 1144013269854961716) (lf 15101305049) (lf 15101305049)) (node (lf 8523800687) (lf 108864000450616) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 13221601413) (lf 3309873) (lf 1130537662861443182) (lf 13221601413)) (node (lf 1062952877763674252) (lf 1144013272338382900) (lf 9076861041537218084932) (lf 1062952877763674252)) (node (lf 8117504253868195217548) (lf 6420241642551826022428) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175145129) (lf 1130511267736879112) (lf 16175145129) (lf 16175145129))) (node (node (lf 11745222795) (lf 3342691) (lf 7231862345302922264590) (lf 11745222795)) (node (lf 101716973740197) (lf 1080976073842098252) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771093) (lf 918829992770109486) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946281) (lf 1107970730014720014) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 253979) (lf 1597512) (lf 1098960780235505686) (lf 253979)) (node (lf 1564843) (lf 11275583518) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 918828887218683948) (lf 2056395) (lf 2056395)) (node (lf 17114783987) (lf 1071946881670430756) (lf 17114783987) (lf 17114783987))) (node (node (lf 10846928735012479320070) (lf 123156577935456) (lf 8781587019075087368230) (lf 10846928735012479320070)) (node (lf 1614019) (lf 139650057355316) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 918839882334961728) (lf 1925349) (lf 1925349)) (node (lf 7584096321) (lf 138001998446660) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 882780298319101960) (lf 10134610055)) (node (lf 91277957880799342247591950) (lf 1080971125167358006) (lf 8560262142076933308496) (lf 91277957880799342247591950)) (node (lf 53331750412365) (lf 1144000075715379228) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824881924623227781164) (lf 1130538755527983112) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 114358739894408) (lf 3162487) (lf 936857583674327054) (lf 114358739894408)) (node (lf 31339772698647) (lf 1008922871206674499) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 1008906383364194358) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7583965233) (lf 972862741596012564) (lf 7583965233) (lf 7583965233))) (node (node (lf 52228882882575) (lf 15033983072) (lf 9076545771971115532324) (lf 52228882882575)) (node (lf 4094074909) (lf 11678318638) (lf 4094074909) (lf 4094074909)) (node (lf 16980386013) (lf 8264961095818015064110) (lf 16980386013) (lf 16980386013)) (node (lf 16577896665) (lf 1130522264866586662) (lf 16577896665) (lf 16577896665))) (node (node (lf 8486322021408760414342) (lf 918841537910636588) (lf 1071964470836232240) (lf 8486322021408760414342)) (node (lf 1026937276964839618) (lf 123158187999296) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7852597349) (lf 9371954901322555981888) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 114362497851472) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 1071971070926241872) (lf 1597573)) (node (lf 7181033515) (lf 95668450951214) (lf 891820490707468344) (lf 7181033515)) (node (lf 57730333745161) (lf 14362001486) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944167) (lf 1135024762163740750) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 3457359) (lf 8560226073697495678984) (lf 13624270987)) (node (lf 1369155862660497452) (lf 1080971125838446656) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 5704933395) (lf 9297978755151535980574) (lf 5704933395) (lf 5704933395)) (node (lf 9298240007368015970476) (lf 1130533258238197772) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 117110136283283) (lf 3178881) (lf 1062930883168043028) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 1144037461594194016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 1080980470076670036) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 936833944711200790) (lf 2007157) (lf 2007157))) (node (node (lf 123158188507292) (lf 774706001822973982) (lf 1071965573972082724) (lf 123158188507292)) (node (lf 8523358271) (lf 116559775957036) (lf 8523358271) (lf 8523358271)) (node (lf 17114603743) (lf 864790089736650804) (lf 17114603743) (lf 17114603743)) (node (lf 2056427) (lf 127553751547952) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1409392645) (lf 3260711) (lf 1130534363923857512) (lf 1409392645)) (node (lf 90671650296583557193433100) (lf 819754092724666420) (lf 1044943978355294276) (lf 90671650296583557193433100)) (node (lf 100344827939107644646129676) (lf 139653010145376) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9076870068535266164902) (lf 698136016694919176) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13758603405) (lf 3391835) (lf 891820487754678284) (lf 13758603405)) (node (lf 31339638579221) (lf 138551552344136) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632900) (lf 783720904437121068) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203907735783) (lf 1130511268139532302) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 100615985488007) (lf 12080021539) (lf 891802896239460374) (lf 100615985488007)) (node (lf 864792845495992488) (lf 98966515908636) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1827037) (lf 7527082324569524437036) (lf 1827037) (lf 1827037)) (node (lf 16443547829) (lf 1130504672546062372) (lf 16443547829) (lf 16443547829))) (node (node (lf 125906229469349) (lf 94569275613228) (lf 936839987327270950) (lf 125906229469349)) (node (lf 17114325151) (lf 138550143057966) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 9372026952319524274228) (lf 843877) (lf 843877)) (node (lf 1148555360443547838) (lf 972878684984377400) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 7231862348606289805445) (lf 3359031) (lf 6124958618387998687240) (lf 7231862348606289805445)) (node (lf 26941189349415) (lf 878307492667850806) (lf 1062963874557165648) (lf 26941189349415)) (node (lf 8707854109071898083468) (lf 8855211860285916020764) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960235) (lf 1130517864806744072) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911367) (lf 3260777) (lf 8560027918612425900046) (lf 96217938911367)) (node (lf 134702859460757) (lf 1144026463994478659) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834406084) (lf 1008901985317683246) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856913489) (lf 747682760227078164) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269899) (lf 1335374) (lf 8707745990788493377558) (lf 1269899)) (node (lf 1466523) (lf 100066161770526) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 8855392013067104190508) (lf 6510321749) (lf 6510321749)) (node (lf 17114783959) (lf 1130538757407031332) (lf 17114783959) (lf 17114783959))) (node (node (lf 88859811120685952352403462) (lf 139649252352126) (lf 9076861025044543668262) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 12214452278) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 9298077853035035983936) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 1130522266879852612) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 3506497) (lf 891813890416377864) (lf 13355901063)) (node (lf 96218744414351) (lf 1144014371850010678) (lf 8707908152260916215888) (lf 96218744414351)) (node (lf 62128917192783) (lf 1080949679992717340) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127639757) (lf 698140415009931276) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5570207763) (lf 3449251) (lf 8781623034677966864398) (lf 5570207763)) (node (lf 65424633159703) (lf 1135023662652096579) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 954868685393788992) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507057856721) (lf 1071941933398343700) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10551960982613777399822) (lf 16912449571) (lf 936838887815643172) (lf 10551960982613777399822)) (node (lf 8389107741) (lf 1376328) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 7822284274044454305838) (lf 14832803997) (lf 14832803997)) (node (lf 16577667257) (lf 1130533259983028262) (lf 16577667257) (lf 16577667257))) (node (node (lf 128104447402149) (lf 963864884029186092) (lf 127556637229104) (lf 128104447402149)) (node (lf 8412670172895966150788) (lf 13690830920) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 112155421147208) (lf 7315693605) (lf 7315693605)) (node (lf 3195149) (lf 127556637646952) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597575) (lf 3473695) (lf 1130538760359821392) (lf 1597575)) (node (lf 11745452171) (lf 918829986596020270) (lf 936857586492899384) (lf 11745452171)) (node (lf 13758980235) (lf 17046683726) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 9372026971011221946454) (lf 7449927719) (lf 7449927719))) (node (node (lf 42333143932939) (lf 3342675) (lf 8781695088973470040072) (lf 42333143932939)) (node (lf 3557187603) (lf 1144019869408149568) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 8265006123018195828766) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574799) (lf 1130537656284774412) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 954862087519248530) (lf 10469531676) (lf 891820488291549204) (lf 954862087519248530)) (node (lf 171527639580724) (lf 1135039055815114819) (lf 171527639580724) (lf 171527639580724)) (node (lf 53332287332425) (lf 1144031964371599446) (lf 53332287332425) (lf 53332287332425)) (node (lf 13724936101522781667380) (lf 1130531059885998102) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1368227) (lf 819741998096760862) (lf 8560226089090658467876) (lf 1368227)) (node (lf 4228243487) (lf 138550008840236) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 9298023803242437673012) (lf 17114587295) (lf 17114587295)) (node (lf 114852565098911132447113276) (lf 130852286480432) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630683653) (lf 3391789) (lf 1071986464089030764) (lf 4630683653)) (node (lf 90673421238057828838834188) (lf 98961281540148) (lf 7969930296323065118788) (lf 90673421238057828838834188)) (node (lf 121510062301381) (lf 7084261378811794538524) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282160193960349040712) (lf 1130485978969063432) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7527046286980775231620) (lf 3539291) (lf 1062958373106712588) (lf 7527046286980775231620)) (node (lf 31339638464533) (lf 112163272900684) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 954857690277511212) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140203773452463) (lf 1130517865209397262) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 819742003734659206) (lf 12215148598) (lf 9076536757075279380502) (lf 819742003734659206)) (node (lf 417835) (lf 112160655638556) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 9297969755648862617644) (lf 1810587) (lf 1810587)) (node (lf 139104664330421) (lf 108862658011172) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6641602578041397330052) (lf 98967322124340) (lf 1107976775717486630) (lf 6641602578041397330052)) (node (lf 4362543153) (lf 12080185396) (lf 4362543153) (lf 4362543153)) (node (lf 827427) (lf 7822284278442500816950) (lf 827427) (lf 827427)) (node (lf 8523849825) (lf 1062950677531951160) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 2617319431) (lf 3178809) (lf 891802895299936264) (lf 2617319431)) (node (lf 61026184060943) (lf 100060793167926) (lf 1044953874094162008) (lf 61026184060943)) (node (lf 52232238784527) (lf 8855247889082935050268) (lf 52232238784527) (lf 52232238784527)) (node (lf 9224444023324234301610) (lf 1130531058946473992) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14026924173) (lf 3244397) (lf 747675606690611214) (lf 14026924173)) (node (lf 9002857885867424759956) (lf 123158389325902) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 98967321378868) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584194665) (lf 828747553519894548) (lf 7584194665) (lf 7584194665))) (node (node (lf 10478164980977407000588) (lf 14228414548) (lf 8707836062781040951318) (lf 10478164980977407000588)) (node (lf 2056347) (lf 10603839518) (lf 2056347) (lf 2056347)) (node (lf 6241820749) (lf 9372026947921477763116) (lf 6241820749) (lf 6241820749)) (node (lf 16577650871) (lf 1130504672680280102) (lf 16577650871) (lf 16577650871))) (node (node (lf 100616656707719) (lf 783720897659125804) (lf 972878680487821360) (lf 100616656707719)) (node (lf 55531042086981) (lf 131953610063926) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990891) (lf 1080969471202017344) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 1130533261996294212) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1188989884648439812) (lf 3195205) (lf 7674728314962298044424) (lf 1188989884648439812)) (node (lf 131403384938639) (lf 918839882200670272) (lf 8781695132953935151192) (lf 131403384938639)) (node (lf 62128917192777) (lf 783718704742776862) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057823949) (lf 85221546786828) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161191059) (lf 3391869) (lf 6789077440436839301140) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 1008923977362178134) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415255) (lf 1144019869743693888) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507124990160) (lf 738675561106538518) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14966579351) (lf 17046986878) (lf 7674674287159932289060) (lf 14966579351)) (node (lf 16980123837) (lf 14362673238) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 95662746697774) (lf 1826911) (lf 1826911)) (node (lf 15638143161) (lf 1107976778201088038) (lf 15638143161) (lf 15638143161))) (node (node (lf 101716168319113) (lf 1080958476085649452) (lf 135253218738224) (lf 101716168319113)) (node (lf 126457193447558) (lf 15033172040) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906709733) (lf 131948912164936) (lf 15906709733) (lf 15906709733)) (node (lf 3211535) (lf 138004548599916) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 548871) (lf 3277079) (lf 135253219041398) (lf 548871)) (node (lf 1044936279962468516) (lf 810743594935025710) (lf 1062968266563715120) (lf 1044936279962468516)) (node (lf 44535120437257) (lf 116561923440716) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 8855392030659290234956) (lf 15906676933) (lf 15906676933))) (node (node (lf 11342520455) (lf 3375437) (lf 972886380290703368) (lf 11342520455)) (node (lf 1071961176664227982) (lf 954870336271843392) (lf 9076861061328427384936) (lf 1071961176664227982)) (node (lf 15101206733) (lf 9371729702649489375262) (lf 15101206733) (lf 15101206733)) (node (lf 139104127590605) (lf 108862054170636) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 29139004465171) (lf 3359103) (lf 7674584206371291693076) (lf 29139004465171)) (node (lf 135801968418967) (lf 1144031961552699459) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 138549740404808) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896691) (lf 137998776008726) (lf 16577896691) (lf 16577896691))) (node (node (lf 1581215) (lf 819744752848519196) (lf 8560172045895129923620) (lf 1581215)) (node (lf 16980091053) (lf 95669054717996) (lf 16980091053) (lf 16980091053)) (node (lf 6376054863) (lf 1080959575597367342) (lf 6376054863) (lf 6376054863)) (node (lf 135255501242552) (lf 138001863180336) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 1597587) (lf 3227941) (lf 1071975468972752984) (lf 1597587)) (node (lf 26941055131661) (lf 1080959579020197934) (lf 8707836081472738623544) (lf 26941055131661)) (node (lf 59928820162629) (lf 139652204838996) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257831) (lf 9372081028500401651824) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887797121270128132100) (lf 3539285) (lf 6789140486433576091660) (lf 9887797121270128132100)) (node (lf 16308936883) (lf 13086867528) (lf 16308936883) (lf 16308936883)) (node (lf 64327135158341) (lf 1080950779504295966) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826438291535) (lf 738675560569667598) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 30238650327059) (lf 1376419) (lf 8560226080294565445652) (lf 30238650327059)) (node (lf 106115288719529) (lf 1144052854756982908) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101272277) (lf 1144046258022760560) (lf 15101272277) (lf 15101272277)) (node (lf 16443662517) (lf 1107970730551590934) (lf 16443662517) (lf 16443662517))) (node (node (lf 10773132750418740527108) (lf 107212987547678) (lf 8560262117887677497380) (lf 10773132750418740527108)) (node (lf 12953575583) (lf 11677532206) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 9371864822732938641460) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548160517701820) (lf 138005219033136) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13221568645) (lf 3178801) (lf 1108015261108060268) (lf 13221568645)) (node (lf 846771849111306380) (lf 1080962877555081268) (lf 9002983993249698086980) (lf 846771849111306380)) (node (lf 121509793800333) (lf 864783497901375516) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638257833) (lf 137997836484616) (lf 15638257833) (lf 15638257833))) (node (node (lf 43433863667727) (lf 3514795) (lf 675618012652552206) (lf 43433863667727)) (node (lf 93089501971846011145191444) (lf 1008918479804039244) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510599237829) (lf 819750800967778350) (lf 121510599237829) (lf 121510599237829)) (node (lf 1144046262788341934) (lf 1071941932995690510) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7896026205551422750854) (lf 13087801408) (lf 108861717872662) (lf 7896026205551422750854)) (node (lf 1548443) (lf 131951865233436) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 918828887084433452) (lf 1728715) (lf 1728715)) (node (lf 13798732086116386390102) (lf 1044925283906158628) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1368103) (lf 13087604808) (lf 972886382303969318) (lf 1368103)) (node (lf 565315) (lf 123157382692916) (lf 565315) (lf 565315)) (node (lf 942115) (lf 1080963973643878454) (lf 942115) (lf 942115)) (node (lf 8389533793) (lf 1130538758749208632) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 10134560903) (lf 3473723) (lf 891803994811580424) (lf 10134560903)) (node (lf 61026049777679) (lf 1008913531129298998) (lf 1108013064970485864) (lf 61026049777679)) (node (lf 12322920488879339945998) (lf 7822284264148849655836) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 59930162339885) (lf 1098963530357309448) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 14026907785) (lf 3178869) (lf 972855590743572494) (lf 14026907785)) (node (lf 31339772796967) (lf 139651063988302) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426781003799) (lf 1135006073419169844) (lf 65426781003799) (lf 65426781003799)) (node (lf 7584161873) (lf 138001998053396) (lf 7584161873) (lf 7584161873))) (node (node (lf 8117414155484147122316) (lf 14362894422) (lf 7674593222366639472676) (lf 8117414155484147122316)) (node (lf 4362575901) (lf 138549069316126) (lf 4362575901) (lf 4362575901)) (node (lf 8389369885) (lf 819750794525327406) (lf 8389369885) (lf 8389369885)) (node (lf 140204310192311) (lf 936839992360697894) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 6715398561535624495238) (lf 94568939323436) (lf 936856480001851440) (lf 6715398561535624495238)) (node (lf 97926681115943859833552900) (lf 12885540928) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 9371909865326282195008) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 1107993270875504708) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 1044949473161969744) (lf 1138821)) (node (lf 1044936279962452104) (lf 864786790463569966) (lf 1071984262045827120) (lf 1044936279962452104)) (node (lf 57730333810761) (lf 138552156323916) (lf 57730333810761) (lf 57730333810761)) (node (lf 15369543845) (lf 9371909871923351961676) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885804043) (lf 3539277) (lf 1098987169857306632) (lf 2885804043)) (node (lf 62126769446959) (lf 1008911876090257472) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728595) (lf 9297969747952281223198) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167116) (lf 1044920335097200652) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46732801187861) (lf 3473791) (lf 9076545763175022510100) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 1135030262339436640) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 1135019267558703180) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880243) (lf 1130511268676403222) (lf 16577880243) (lf 16577880243))) (node (node (lf 1843357) (lf 1144021518205829148) (lf 972886382169751588) (lf 1843357)) (node (lf 4362592311) (lf 11543314476) (lf 4362592311) (lf 4362592311)) (node (lf 6375989279) (lf 8855256909476329340980) (lf 6375989279) (lf 6375989279)) (node (lf 2072827) (lf 138002668585008) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 1062977065811017832) (lf 1409359877)) (node (lf 33538393350157) (lf 1144009971319816227) (lf 9076861034940148318264) (lf 33538393350157)) (node (lf 100344827939109294114947140) (lf 139652339056726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781959) (lf 129752774959212) (lf 16577781959) (lf 16577781959))) (node (node (lf 11610988677) (lf 3539287) (lf 882782497342357516) (lf 11610988677)) (node (lf 8929043885775664726162) (lf 117660831105096) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610133) (lf 9298122870339612098590) (lf 64327403610133) (lf 64327403610133)) (node (lf 110620845065368920025317422) (lf 137998239137806) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 100615985488019) (lf 13087637548) (lf 9076861015148939018260) (lf 100615985488019)) (node (lf 12953526453) (lf 11275567132) (lf 12953526453) (lf 12953526453)) (node (lf 778323) (lf 7527055302971760164908) (lf 778323) (lf 778323)) (node (lf 16980549845) (lf 90170355744804) (lf 16980549845) (lf 16980549845))) (node (node (lf 95119098552453) (lf 1008913529518686238) (lf 9076861023945032040484) (lf 95119098552453)) (node (lf 17114325175) (lf 117659421818926) (lf 17114325175) (lf 17114325175)) (node (lf 15101305041) (lf 9371900851529957670964) (lf 15101305041) (lf 15101305041)) (node (lf 115457101795695841518534718) (lf 138001998348344) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11074183301) (lf 3391797) (lf 1108016360619688046) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 1144013269854871604) (lf 9003083072441500418116) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 774704902646890524) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080992019110461608) (lf 108862054137864) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11745222791) (lf 3178857) (lf 891802895702589454) (lf 11745222791)) (node (lf 101716973625493) (lf 1135019267223158860) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 95668786544686) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584211053) (lf 698140415546802196) (lf 7584211053) (lf 7584211053))) (node (node (lf 1286299) (lf 13691543628) (lf 1107967979624464406) (lf 1286299)) (node (lf 1564827) (lf 94568603549726) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 7822338316140471222316) (lf 1663131) (lf 1663131)) (node (lf 16577880279) (lf 1098968479434702884) (lf 16577880279) (lf 16577880279))) (node (node (lf 10847144912193109418018) (lf 123158389915744) (lf 8707836071577133973542) (lf 10847144912193109418018)) (node (lf 1630403) (lf 105565330604086) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 7822338327135587500096) (lf 1990885) (lf 1990885)) (node (lf 1729451534465237056) (lf 936856485035114564) (lf 1729451534465237056) (lf 1729451534465237056)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 108860778348552) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 1135007172595253302) (lf 8707836094666878156880) (lf 91277957943850287122169870)) (node (lf 62127843434573) (lf 7822338307344378200092) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091627) (lf 698136016963354636) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1204243) (lf 3252619) (lf 972886380693356558) (lf 1204243)) (node (lf 65424767508519) (lf 1008922877850550356) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104419557713788950) (lf 1080963977402253366) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 132507192107241) (lf 1044920335634071572) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10551816850382935736334) (lf 16107462768) (lf 828752495148138532) (lf 10551816850382935736334)) (node (lf 8389107765) (lf 12080971828) (lf 8389107765) (lf 8389107765)) (node (lf 15101304989) (lf 8855256906177794457646) (lf 15101304989) (lf 15101304989)) (node (lf 16577896633) (lf 1044926383417786406) (lf 16577896633) (lf 16577896633))) (node (node (lf 8486322024707295297670) (lf 94568939372588) (lf 1098986069003108400) (lf 8486322024707295297670)) (node (lf 954875284410613892) (lf 131954281152576) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047258181) (lf 9298239982621621616704) (lf 7047258181) (lf 7047258181)) (node (lf 3260681) (lf 138002669551696) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 1130534362313244752) (lf 1138823)) (node (lf 11745468587) (lf 95662344003630) (lf 8707746009480191049784) (lf 11745468587)) (node (lf 1663051) (lf 15033172046) (lf 1663051) (lf 1663051)) (node (lf 7986815079) (lf 1144037459110920270) (lf 7986815079) (lf 7986815079))) (node (node (lf 7453250302387237781643) (lf 3539279) (lf 8560262102494514708488) (lf 7453250302387237781643)) (node (lf 1369155863667154990) (lf 1135012670153392192) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 102158438002440724053245970) (lf 864777995108745246) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298226494919463764140) (lf 1071941932861472780) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136348821) (lf 3244417) (lf 1071938082557001748) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 1144037459110920259) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 1135023665605214292) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329415221) (lf 1130517865746268182) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 303139) (lf 878296495940796446) (lf 1098987171736354852) (lf 303139)) (node (lf 4228309039) (lf 117659287601196) (lf 4228309039) (lf 4228309039)) (node (lf 15101321375) (lf 7896071253637961613364) (lf 15101321375) (lf 15101321375)) (node (lf 2072701) (lf 138004279394352) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483134469) (lf 3309863) (lf 1099005862830047336) (lf 2483134469)) (node (lf 90673421238059478307651620) (lf 864790095440904244) (lf 1062958376864809028) (lf 90673421238059478307651620)) (node (lf 114912724082885) (lf 138554572243056) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908841) (lf 1130481580922486792) (lf 1908841) (lf 1908841))) (node (node (lf 13758734477) (lf 3440987) (lf 936857583540109324) (lf 13758734477)) (node (lf 29140480991253) (lf 139646433034307) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 864785697729937452) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192058031) (lf 108862054187022) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118208171532423) (lf 12080930868) (lf 7674584207470803320854) (lf 118208171532423)) (node (lf 499755) (lf 100066027552796) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 7822230229749414133804) (lf 1810643) (lf 1810643)) (node (lf 16443416757) (lf 882795697320525860) (lf 16443416757) (lf 16443416757))) (node (node (lf 125905424130181) (lf 107213927809068) (lf 972868784883105830) (lf 125905424130181)) (node (lf 9371810785588483047582) (lf 139649654702126) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 876645) (lf 9372080995515052818484) (lf 876645) (lf 876645)) (node (lf 1148555359906676926) (lf 1130522266074546232) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1105927) (lf 3408183) (lf 891794099206782984) (lf 1105927)) (node (lf 61026184060971) (lf 100066497462326) (lf 1071971073811923024) (lf 61026184060971)) (node (lf 61028331806795) (lf 7084333436405832597532) (lf 61028331806795) (lf 61028331806795)) (node (lf 15906726059) (lf 972862740790706184) (lf 15906726059) (lf 15906726059))) (node (node (lf 783713206178758790) (lf 3309929) (lf 8781388847497343172622) (lf 783713206178758790)) (node (lf 134702322458773) (lf 116553870327875) (lf 134702322458773) (lf 134702322458773)) (node (lf 8117540287063797563540) (lf 1080959579355742254) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856913457) (lf 1130494775867523092) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1286173) (lf 639043) (lf 936857584211197974) (lf 1286173)) (node (lf 2056371) (lf 105563719991326) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 9371900847131911159852) (lf 6510321741) (lf 6510321741)) (node (lf 17114783927) (lf 91269867372582) (lf 17114783927) (lf 17114783927))) (node (node (lf 100617059377319) (lf 139651064332414) (lf 882806686598234160) (lf 100617059377319)) (node (lf 46734412161093) (lf 116560447045686) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 954868679756595264) (lf 1990887) (lf 1990887)) (node (lf 3260675) (lf 1044942876092203076) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 8707691939896383438856) (lf 13356032135)) (node (lf 131403384971431) (lf 1144021519950659638) (lf 8781695128555888640080) (lf 131403384971431)) (node (lf 53331750395977) (lf 1144000075715428380) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127639725) (lf 738675560435449868) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5570224147) (lf 3187075) (lf 9076861011850404134926) (lf 5570224147)) (node (lf 93694038668630720082395158) (lf 1144030862041055299) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122610110881991) (lf 1008911880922333248) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085498367919587536) (lf 1098963531162615828) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 86441664369572064459407374) (lf 16912769148) (lf 1062939679261065252) (lf 86441664369572064459407374)) (node (lf 12953559221) (lf 13691584588) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 8265006131814288850990) (lf 16980353229) (lf 16980353229)) (node (lf 16443580633) (lf 1071947981182058534) (lf 16443580633) (lf 16443580633))) (node (node (lf 101716168335497) (lf 1008900885470511148) (lf 129755660517424) (lf 101716168335497)) (node (lf 127008023044231) (lf 639048) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564549) (lf 954875276826345544) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 127556637384808) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204363) (lf 3490079) (lf 1044953871208480856) (lf 1204363)) (node (lf 15772016811) (lf 918841538044854318) (lf 972886383511928888) (lf 15772016811)) (node (lf 1053954476615417994) (lf 117661971955796) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798631) (lf 9372081014206750490710) (lf 7986798631) (lf 7986798631))) (node (node (lf 42334217674757) (lf 3375445) (lf 9003056017858387312648) (lf 42334217674757)) (node (lf 7717953587) (lf 1144019866924638272) (lf 7717953587) (lf 7717953587)) (node (lf 16309215443) (lf 8855301933377975222302) (lf 16309215443) (lf 16309215443)) (node (lf 69826572574767) (lf 1107970729880502284) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954862087049461892) (lf 13087506460) (lf 936857584076980244) (lf 954862087049461892)) (node (lf 171528109367350) (lf 1135039060579942512) (lf 171528109367350) (lf 171528109367350)) (node (lf 1549287205854937160) (lf 1080987067146436704) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 13724904574675183108148) (lf 1062934734277804054) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1400995) (lf 864777994370547742) (lf 8707800041680603316260) (lf 1400995)) (node (lf 8523341871) (lf 139649520484396) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 9371810779537410097204) (lf 1843297) (lf 1843297)) (node (lf 139104664527037) (lf 138004682096688) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630814725) (lf 3457325) (lf 1130534364192292972) (lf 4630814725)) (node (lf 90673421238059478307602444) (lf 954862087988478004) (lf 8560226106682844512324) (lf 90673421238059478307602444)) (node (lf 130306155323589) (lf 8264852999531353325596) (lf 130306155323589) (lf 130306155323589)) (node (lf 1621353597059760200) (lf 738675560167014408) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1171471) (lf 3318163) (lf 9076861010750892507148) (lf 1171471)) (node (lf 64325255864357) (lf 954875276826345539) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400518164) (lf 1008900885806055468) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1144046262788374758) (lf 972862741193359374) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 963857191810515078) (lf 12214362166) (lf 747680004737122326) (lf 963857191810515078)) (node (lf 94905178124558540946620442) (lf 10469621788) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 9371756731943835041836) (lf 1827027) (lf 1827027)) (node (lf 9298262528114529304756) (lf 138001998184484) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8412526040113757855906) (lf 100066833752118) (lf 891820489499508774) (lf 8412526040113757855906)) (node (lf 11806208975238779568176) (lf 112162266251316) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876647) (lf 9298023804341949300790) (lf 876647) (lf 876647)) (node (lf 8523849793) (lf 1130534360702631992) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 1543626759) (lf 3211577) (lf 7674584199774221926408) (lf 1543626759)) (node (lf 25841409253391) (lf 954863187500105782) (lf 1062968272603676760) (lf 25841409253391)) (node (lf 61028331806735) (lf 9371756723147742019612) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 1062934733338279944) (lf 1941613) (lf 1941613))) (node (node (lf 1171593) (lf 3309933) (lf 7674593210272011567118) (lf 1171593)) (node (lf 9002839869819446395028) (lf 131948912164931) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834291348) (lf 954862088324022324) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129722695729) (lf 1130504671472320532) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10478164998020038606868) (lf 14227767363) (lf 8781623039076013375510) (lf 10478164998020038606868)) (node (lf 9224227824150015983770) (lf 116558836432926) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369941) (lf 7084360467899201519662) (lf 8389369941) (lf 8389369941)) (node (lf 140204310421719) (lf 882796796832153638) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 127005875314855) (lf 878297596391964716) (lf 1062950674377408560) (lf 127005875314855)) (node (lf 46734412128261) (lf 138550679928886) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925315) (lf 8855392024062220468288) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 1071964473856475204) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188989884648439812) (lf 3227973) (lf 7969876220142187741192) (lf 1188989884648439812)) (node (lf 855780147877691534) (lf 918841539252813888) (lf 9003074076237361938520) (lf 855780147877691534)) (node (lf 12396644407632502292552) (lf 864783498035593246) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 132507057823917) (lf 137998104920076) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013723795) (lf 3416479) (lf 9002686729286012026900) (lf 12013723795)) (node (lf 101717107859607) (lf 1080981565829988419) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 112161460944968) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507124957392) (lf 747682760361295894) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 8191210140077751713934) (lf 17046683715) (lf 8707691955289546227748) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 15033761888) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 954858784151896110) (lf 6510338135) (lf 6510338135)) (node (lf 135256306680024) (lf 1130538757541249062) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 128105521160357) (lf 1080971124496269356) (lf 972891874627551280) (lf 128105521160357)) (node (lf 1035945575395639430) (lf 16107044936) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 139646433083464) (lf 16443580645) (lf 16443580645)) (node (lf 3244303) (lf 130855172530286) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p37395 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ca2a04c5d90bb600a2a03c3cf0bfa5016026844907e1111e223843b0aa1500e0bc8140899f0f3c31184cea80320bc47b87e901054ffe35f93fd8e9a179a9fdc6ef27d94fe643688f283db06740f653f791ee23b29fac87d00f94fce0cc805d26ef187c9bb40858caa1a4a041c083000202129f8c30103d94fbe1e3803307c94fb632a86c2a7d71bbc31086c2a7d30ef414953e784461a4a9aac3cd26a94f9637786c2a7c74674982918ca6cf203440c487da6ce21f29f0c03326ad4f7e0cc861f05ea074a998c62726610c7e18f83bd22e94f761de8296a7b70f3430083f2a6db0664176936d01054f6612c81d0a7af094c06b53d582ca01249a253d38e0a1d2a9dbd3b710714f4617682c126924eb29e7c00d003a182c26483f2a79b150422553cb8bba1b029e4c5eb0c7d4f1e2ee86c8a78b096c0e85357878e17dc25583e48a230f3c9ab450f8a1e14fc28853c380ee4bd29e0c4990a194efe383860b0bcd4ef625683e4a777182c2649358a53b0f3494e4003825a000c04053b985ea4eb29dbc86d11b218ea9dac031005a42aa9d9c8d701024ec645f87f0a75f019c04543158c5e01ac1ff431386260d2c18a534d832e4d329d6c19927354eae9b08640a7531ed436453a7833209640e880c9274b20cc3ffc8ef0ffd4e8e008800d02794e86006813ea73f06640e8939da6d602029cdc61900c6074a9ccc3cf07f14e5e0cc80f105da074c0968835100f238c40342e380e20ff216fc2e306860b7a965c07725954e5627c83f8a7274e4c3e587c51a514e4e69087bf1a45051629d8535075e1ed20a0c145003205029c8c757264d06f60cd804b03791a6607c81188d2b1a642e686948f6f0d241a087b6907f239441f538f842609ba9c6c60f03894e2e1858303040d4e26262855083df0eb41d881eea70f2d5c5a9831b16a94e161d5830ca70703e409f53818b961734360537f90da23620d4c197006e08cc0d4537da40648143669200a6f7067431881ee92270e9496e486b92260cfc43c886a921b243442cc8f510b14de624d871291d323e44744219833e0864014537785de074a9bac82911d7238c4755373868e0d64123537180a2046a9b7c19d0c5a179a9b6c1d326d71b1c3f4536980fe2096412936791f21faa9b2c8d3109723bc42553638c7a07449b0c6c7119d4d7e47b8846a6bb104c7284fc3842e09fa77ccfc3057a3be29adc4b51202228e47a88a2a6b30f349abc04707e51c362f387930e1a15429aac05107e50f8e1e383e2a6a7065c0d4535184fe1b0a9a7c3c70bde10141f1534d857a17c401d81aaa69717bc204863ea6930c7441788f710b94d1e39e87a4a68b03e408d53438832155c2184e258b3a0ed43db47678f2216643b387b49c4705341ce80c702e91ce63c8874d0f691ca639c87290bcd38863c785730e5e1ea26f6c79107521eda276c4ed1bd71f8440d4de99c4237b46f487bb1bd538867128e230f7e3882712c7c30f9238929a0cc3118661f245f647a78aee1e9a091c78f0f4a1e9c38386050bcd047608e80110245002600480030852029299fc05107dd4cf63f587d580161f543e9533b8cb2107a200c07508014ce63c8874d0f6a14fc3894401879e141c3178400a66f0ecc3dc53358c020fb2999c60303ea193a998c19d05fe07e40f6532f8dae4cb630a8640a65717c40d45329879e4c02993c3af0f654c963d686ac899f13e41ff44c38986133c2a853238c2a1b4c32052fd800e000497e532185560d7a98fc57108a14c7639b8784a6370f3c31283fea633014408f5317a616217a458c01f027d1f663ec88b10a3d1ee63c887b890c3238c4305307879e4c1a98ac3cd0336014c0145313842e091a400c8f91001238647b88e0a6233b247638550a61f183c02983f0910722fc441530d8c561002985c8f910494c2618d8b6ea60f13ec1fd53058c4a4be2981c7c3173d4c0627d83fea5ff12b45fc482d81f60d7a3efc7df1059025e0aa8096a5fb17bc31f92c107c922b647188b0902f22b440b52fb879e0fea97cc3cf07f94bde3198280a5eb0f3c97452f3874a0f1296fd2df102d4bc623192ef8fc62072976c7910f6d4bae32a86bea5d318cc1fe52e78c6207b2972c19d03dd4b8e07c813ca5c32d5c0c28b38a5bf242446052dd842e0a1296dcc390f8e30ea96cc3cf08014b5e0c5819116594b561e7863308014b4e0ce863303dd1fde47787f691232424448480391c6200a46ec8ef11b94b462b5844c922f23bc48b52cf8f1e1e9a966c8f910f94b2e31981eca5932304454c9091151225640688c28fc71f8c44a483d91fe20f2456c90911f51f863f088aca58f220c45f882aa58b0de495952c390a223d440747b38f221eca960c87d11f2234295fc6550d214af610b8280a577175c2ee86bea573172c2e686bea56f197c95952b5833e06841af52b3842e093294fc38f253d4ac6438880d91fe2032957c1ad06fe091a427c8ff109d4ab61e883d30aa14aae24884eca5530f3c31592a780ea0ff2952c2a32547085c1bf835ea543052c2b3815ea53f0a6c17d529d8c160fca43bc8230d8f23dc41746c58d8a175436347e78fce21da421c8e510854a6e07c8028a533126426c48fd91fe23f294bc86f252b242440b52939222207e463881e920f2424483529186860c3a3f2c7e510254a3e0a5855b06ce057a946c41b0895) (ReplayFast.packedGroup 6 0x23c244dc8ef11351fd647c87f48fa323dc3e845c9919a172245ac8cb0b9114ce45e8532916722dc299489d917214ca434c8b30a65219e45a8532892f227424b433f90d20cfa432c867067d1f5e432833e80171f5c00547d18fa2002a3edc7db00151f763ee800aa2cf18ac9cc4315879e0c52171c3cf05c507be0ce81eea26f066c9c650d18f264de20d4c5f503511ede2ca87b6a1570f4499d47a78f1e1e9a711c58f1c453d0e1e6933e9e8301d49834e25879a4cd2476c0752651236631393328207054c08147138f261c4a110c19f04411ec63c887b08f6b1e443da41eb833a07aa0f4c19d03d1107e1e8841e82cf053c0b341c5833607120e1c19b038506fe0cd81be8383066c0e041e7833a079a1f7c3cd07dd0fd61e683f48cbb1e5432e47a58f1e1e923d1c78f0f451e863c787a0855f0684157417f82a205fa3d4c78f0f510fc61e683f087db0f341f6484780e64b9a41cc07326611d9e1d78766905f1e44712450580ee4b4a280c3cd261d0ff622083f087f70d4c1a6830e8007000c8c6425189321422001d44b22ce0f3c1f9825100ce0fec1fe84fb0a0214142e5862b23364684001938921a1000e1f980030c3206641e78f411e86018413381d1107220bc43688f711b2211c9a59183008e14441f885710aa245d421d84390dae42ac14a48c788124ef23e9c7070ed1074e30c8199272a074a128c3f30fa601a497a918c8497092c1a282508fa744dc1f9800322ce066430c918d00d623b48cd9175118e4e6c41c886d11b223cc3e991a2918f0fcc8c6806b05ea51148d248bb8a660cfc46388baa20f102488354458c5e4be28d1d2f9000618bc31591a523421b5c3a585b90c7523b61f9918d0006186418491a505ea45d49d6883910da23641f991a3000618ec36b944523411f4e1e7944d07e5171e46888cf11f223dc3e988ed0016171c3a5544d89c2139418a91a4a89718cc1f9944980d64be2a23c03d220d511603594438c564be2184c3cf09f20c520bdc30902f604f2a02c60728094a961d592a49027204c19f88c7918e21a2a09c0f92825468e1f980030bda17bc8d193bb2305510603481f7261950fe4368838a8270c2c0a1540b883a11429b1c19904b61b5c9b153f18dd218f299bc599266d4f8e31493c58caa179a9dec03d26964b048835395a6c218fa973c19d06164b9a9c4c0df07e50c060ce83010c6207a2986c19d27e14b2e369863aa56318bc9ca517d9186228647f88a0a20f0f1c2f793bca0bf4ac41df47f189a24e221f9c3f322e90f961e383e48a0706640e943ff83321864a0943f3a0be0ffc1f944df90da1fcc04143ff800610540418003082a1fcc43688d907fe16d4a05864287ff000ca05864087e7417c001919b27c646341e783f30eea1dec96591a523461ba430b85ed0e0a18ec46788f7105e23b4a2084df07fe138427d874b226e0b9417a941b22cd137e319862b22ce46841fcc19927890fce8c683cf23364f8c8be83f309f213ec8d2913705e22dc428184de87e746348cd93e320be0fcc88387f1079e0fe403a83fe8fe3000c31b862b23421b5c37f8b8087f300bc8be83cf000618dc89b805b07f210348c1943f07fe18bc319862b234a0c4c8d082f10dae1bfc67743f9879e000c04087f30fe221b445f88d9106e4cbca20930d23410fce8c6919b27c6417c1e7800316ea10348c184cb00a20fcc2e583f8a883000c03b807122ce50f4868543f800601dc9e7916727a2468a965c05d259606748b352cb80ba016c8b3913705fe4b2aa1ec61927b150ee2f786150dae18f2a1cc6e90c8150de46b9425917e1fc404153f18c624fc2a05c6e900054f8e001863704124f0c8c65301879e18cc9805397805e01fa9bfc03327654ba603b92d4a33b4dfc3f9485d8dbe18f2281c07725d1000e8c6919d0c4a0f3c42e850300c6000c8ce8773234a187c0cc82f50ef2468c382877d233613943a588f111c620d40e952a79072172443688cca33f01d4a05485da54e44da281d19d231a18941e7919f22cd13fe0319396863f15c426c4003a31a467431283cf000601ac1fe4003a86e459c8be918d20be4f8c03a913705da000c8d2805d26ee20bc47b885d063d000e9f1801b001a417c8ce918d0c4a0f3c0018f431e821dc48cd840b230618041f983f10ae2509427f85030e9e154420d85e6a84b46341e7942523394fe602e861f27f150de8ce918d286b1894a19c3cf233f01dc1fe50aba33e42aa46dc8f911b550c6177934926ed1fee47b87faa81f08c42f9842d281d19b63cc866ca85f4d7c14a542d84a60a52a0ac199282950ae021808aa85318044315427905e23dca11c7e900f54d569bb882f11ee211c9ee486389964d52404c90910c60cfa001d19d27c6015c8c6807700ea01ac8b3913720be508c3be87730ef2466c8d291a305ea187c27287050e9623c447988e310da1fbc4048002a84701d4035807720be015c038942321a1509631283f8a847459c8be913705da45d4a10c19904b2020c9b581cca83f1e646a853d983324f62a0ec5fd0caa1bbc349541b833a4b2a9fcd3770e0a1d2c9fc883889bf1d7418944db89b614dc26f541986f2091a8cfc231233d505e1e683f2a82b074414b935fa6be20ba402c8f71009504e17681d2a80b0f34a02537783324ddaa08c25b19b5503e328866aa81b03c4096540b8c4a)) (q (ReplayFast.packedGroup 6 0x433a266c1fb01150c563ff8003099a00248628d99219e4354866806b062a434c30c93bb21b6435c86c82f50daa17b49db93ac8fff133400487ff00d24b5449a81fb011650ac3bb802b008e010489a877d05be45ec02f90a9220a465c8c0808d01e20b0425983c7234924d63ff806925aa13340048003230e44d4023805f011607dc07290a9011a000c8c1917322f60ef400180e52152461c9dd89350a524d640c986070e022fba49ad17b232e461c25184cb220a0b7c07880350582044449c8934a5a70d0418b47ff899a3ce43ff8009100e44d28d2c111126b24d4005480780061df44035199884210a48ba9180900f459402f917b05da201a3fec08d0ff945d6023913d8c020fc2403d17304b21bb41de92d28fff3ce48b287ff000613348c393bb232e002489a805f01ca42a48b9808d04b21ff40e884730d8e464446793428fff18648c847fd84b24682266c0030ffa1ffc6cc84cc8ffb1ff4023806925aa022c0fd91748fff000c3fe804700121ffc79c9175226a45cc3b9805f231e459412c91a5233244f417a81d5106a201c45b940d220a3cf49e99196a34b187c3b991988fff000c00491a5226a45ec8b980e52152023402f916505da09640e688330ffe212c065847327b946963fe804700d64c6c8d2808aa34f14fc2d951958b6a0f8a8c2c547089944f627291988ffb4634035931b0ffa461420291a68c87233c320c6430b6a190279fc45f23293cf6269929c9e7301ac97d4d99a19e21fe035931a908f16740bf445d8b2a16ca22cc41d012d0eee79d8f3f0aa1056e17682ef227905663ed8836801300249c48b7481eb10a41f1400980ce002498d83bb0086011c0088003231a04fc0c481870efa1ddc16f80f508e244148bd9173232e0ef41608d9881eb0b7c882917b22e6465c1de933281e71ddc26e400987760104023802b0022019c001938926aa4de409f938b0012211c8c890a9230246649988617259a460c4688640801305a40218041008e00ac00190cf08b211748c88f391e7a42a48c0910522ca02341e393310332018443d887f0fa21fec3fb80f501e60024064815b02b2097c13288baa7174e241dd8003008e34049aac06726a94e2604483baa6f3019c97d5363a5824c3a9b0d361261d4d5697d9187a32210148c047fd881e100c8c343bb80ce0eec97d87fd0116080c8bd47fd80ce022c03392fb0776000c3fe935503ee45ea9aad191219e42ae8b29173230618649d5933a8127024c21d90aaa68f4c3c2f7803d11a24b341f247fd80ce4bec1dd800322ea433c8bd917303ee03943fe84732322459499d86190d8e1dec4679197268717b431d533f8842120299dc06128794cd630c81d0a61f17bc31e50d38c564b62866d0d5080a4332266d0d3081e43521ddc06700064bec26683bb275e07ec867916522e6018412c86ed261d4cce1608d94a6570ef4a0a5291a5220f12987c77126aa4662969c29726be07321ddc003099a019c97d808b01ca07ec1dd92fb219e1ff447fc45f232a23d68b992d30dde1bb45ff43bb8006463430083f1282e000c09290cf22ca45cc854806104b202343fe847308be11748ca83bb01f24e0c0a1816905ca03249d281cc877742a479e8f39084244141dd91990ed644142b8831905be13648cb8547058211443778bc8877700d4046825900c24ddc177861f106220d447f94150fea21841c981730776029c18e8819044e0ad43eb47fda19e42a4046916522e6096403087fd019603e43ff814310660b940e644cd80ce022c0338319261e081c2668067261e4bec47a932aa66310a49a7532b81ca0c648829173230642a4970803526564e2c0a081870eda0b7c8cb82c1077a3642995d1910632466430b864111a24b349a7918127761e02987c8f500ce4bec0728bf70632081c0ce8319219e460c85492e108be25345ff8bf5232a18b496986550cfa179c973c7890e0e1e1a969d0a925a645ca47ac06725f60c6410388f525ce11c48ba831923224414202918127760b7c8cb82c10f020c2c0a08189178d23d68ba84cda70623d40c48529099a1e02973c06725f645d418c9191220a10148c093bb05be465c1608bc0a5c31084214842b2302464c96bc60707e14b4e125919304622e3a94fc64b0ee21ddc38985e68ffb45cc8679165220a42a40cc825900c200d404680cb0ffa1ffc41981cd03a20b942e0814301de1f528d2c20725aa45d28d1c62125d5468606593a503a145d68ba918ea33718b40f5518da31e100c8c05183a2e61bac8c8400b9006002a8bac40f2321242606087d491ff01849d348f98c324d8a42ec5eb10b923de30c943887fb0f341fe48f580e6504a478c059287923be17793f891cb1b44a0748e380ba4f62466c3cd277d232e0cb932a917f1e3c9a348bd88da4d0a45cd2d725c1057e0a5815e82df05340b74175829a05d23cec78b0f39069e0cb81a68357065c0d54161829605820b1c14b02c505760a5815c87c30f1c1f043e7878e0f9a43cc31b253d05de0a6817682e705340b94171829a05c20eac19903a907360cc81cc83a306640e841cf8332073a3d7c78d0f5d21b62049446904321e4410481590f220523eec86d0fb91fce43687f28fb722fc3ed47f9917e1fe2446c8e51119214647a885090cf23fc43347d791fe1f5a444c8ff111121a6484886890ab242442a48b791c6) (q (ReplayFast.packedGroup 6 0x3c4a4cd46522c5200640091a5214600bc86791d5033243dc02c87d5011a42fc02581c305620b4408884af251552562fc82c5292951be027946ea92f07d40e1548ba916020aa4ac1ab10564ec403d5493809e183416b81c2a92330642368c30a91f22ac274548d809a0fbaa45d3b111ae52263748640a90f17c49df54678c1e014c1fa5433a65a020a867c4370c5a433a9dec07f265b4ec49de528990960a5232dc65b0441433ea19926aa19b1b2c32048038be2185436b90cf277d1106016805900fd10dea3392872512110440193b111ae10dc9449467265a4a1a401c43709ef469404190a289eb00b403f44418dae484a21ec053282d10dea339287219a458c21b91af0be2200a21bd1a5214643348b1805b088242fca339287082649ec935841525021034926802d2096411c2808437087a13d403d92fb0fd21b1c27b50cda8ce4a1c8d290a324d610547a092809007110485f91a5214600b402d807b234a428ca339287081a493420a928124d6104c93d8441217e00b482590470fd61fa498586c7035613dc40190cd09ea10dc97c85cb0baa0fc4007841ea19b10f426383ed1e86182c89782c5251513dea339287251201dc03884f690074bec93544f7a3aa520c87b44f589ee13d42a84441a8ce4a1c8d290a3219a104c20a840d24f649ac940924d009a1104a3d850107de17a42e5860b235e128c26588ed251600c48979163058a03c440181aaa74f10841f1533f809205949ea869909460ac49d383e4a19b4cfc8d290a301b643dc02c807f01b643dc9449467250e18543f493b111c2235c90986d7261e18f492685b70bd24334a3d845f24f5520e1339334a67f4a248d290a30066493401891af0c1e51ec93d933f08be036c87b533fa8ce4a1c01591a5214600c48d78033249a00bc8979483251617b494486150daa18f499f88d2a90b0b3c08c54838c1e134c16b83f5016e0712a40c60f28f551fe300947aa8cf519c935536180a64d82a3ec0511e7951ee02683fca8f310cc446889ca8ef17e49df5199a34a428c208840723324a02a33d45528cd4d860fa936087f318741fc5467a8ce43daa3ac12d28e7138496c5471a8e21804028946f07e246bc210822b014d51c68d290a3005600c401791af225e51be0ff860328d70b3c0e15467a34a428c909928928d642fca33802b006200cc01791af249a44bc3019429250251bc3f4808308220ff493d546fa34a428c363946d23aa50d4935546d8c3a238aa2fc2bf28bd51ae8d290a3005a519aa34d1a500f6428aa33d1a52146484c02c928924d64c1403b807b23aa1fa430e86c711c5519603a9304a8c71084a30c5fb07c5514630e802d28a1517e2fc81aa81eb17ec07a545d8ef24a2aa2dc41b0cb95166016807aa8af4c5c18e480390060442a2ac0712609514e30e805d28a3099c9cf544d8c6607aa970c06901151ff603087fca34b4b848d253bf806e08ac9a95379807a0af40d5533180c60bb428152e1a4264efc8ea92e10c3249ac0359379289a18ec46786c72662018c8b1944f89f63ce2a26d2e10bde17b492693bb25154cc630c81d104b64cc2a25c6c7119e511e374863aa88b18340e153bf80d24efa9b2c29526ca1902a1ec5350a1950e62e592f8a74b0dfc95952e1a4d601ac9d292e1235e4f4e022808aa74b4b848d7928104024a1c9e9840f27494f4e909926b00d64b848d78201250e4de40f991d50c82233c363933b27a5504e12c8ccaa81f1cdc86853f98c06070299fc89b267e14029e9c0df21ed433e98590cea77f4bd493553bd91ae19029d6c0e508a14b8607280eb03464a0490990bf049608ac93d92e1171d4eae01f85fb27360af49d3c8850fbe06aa9d2c0eb24f54e6e25683e4a72b128c08f538d857a4d349c5d31706414e2603082590c3250529bcc6d726614d8e220927aa6c3189c30192a583da07ac0e192a503814d5630781c2a6870d3412653338c1e0702998d44325114b8620791a5a50e49ac8cdc06b26094666a14924c9007200c41446438c32190a22ac05d272d113e227853908a923fe01e88fea32f1a1437d519184fa461e31692e4a30709f48cd517ba6c642aa095c0f10255459639185e6a26b0e8c1e24865907e2192882c2a305b1436e3a588b711a9436615590d0a1af087c2f350d5a5821902867c8d10c71433612e86aea197134c1fa40918cb602441104d998e6e13524e1c169126b167c0ca48ff895a0f8247ac56d0f410ffe03183fe85a70b4c26a4643a6761bac9b0447fa6761bac32143158ad6112a004c47f126a11fc03492d5062a000c00481fb0116010447f831508fe00240fd8d00801311fc03492d5062a002400188f51b32022c01580470082010c02f9191230242a488283c721560234078887b13861f426ccc31508fe01a496a800303ee366279fc115020536668c8918322f63cfc6cc50ab80724cc279fd173077a19045f188d3030e212c5ac80c7052d366604480e521524b84240889b11a6190247ac06925aa44d244cc6eb0c8111fe855847f1b31201e2fb83e488ff000c18a90ab10fe11fc79f80e511e911fe855887f22ca45cc12c8009226a017c0018315100e03948c790a9011a466406587fb1132169423f46438d8e190a855d0ab1e72433a862c4cb282d42ae79c8315000642ac8c847ff8bde23e218ac7ff062a432c49ac06925aa) (ReplayFast.packedGroup 6 0x3b042df863aaa5b17842ed8359069e1bcc36180e304fd54ae0a981552a5200a42ed92f91ff5549e0a98155033a00a41e795271ff554a61e78ffaaa4f14f42a783cd08a65482a92d30b2a47234431d5521879e0f34743823113da10b47e449df82a605544ef89db0051547e1168e76aa3b00a41e78e86aa3705540a993151d060114718840d2a3350dc31e48bf8ae60e0c45f551785a206faa8ac0a102c1544e338867d0bcd54462368557014205849459504aa1f0e242bd94fd259e1c8ca81487390b221caa86c19f033a09faa85c131026e00a2a84c2d729f5541e1e683d1089554162ab94c8aa0719ec33785e6aa031cac39d85e6866f15fc2c18de6847f059ca3e844e8173182ca3e94170172059a11cc23f066e08e2042c6f1010941ae8eb91dd081641aaa7fc5750e5e53f61c487a4a99b15eca6654f786ca0a2ca7b54fb8c1a0712a7cc3b3050f1d542cc87b485070a1c1a68282a9ef084c11d54f58d02112aa79c1d7062553c635c94e8a9df075ca76c3fb050153ae2ca94e987664bb2a73c88d1039539631881e8a9c71c6c16554e186fa4b3a0bbc59107421d140bb426f8426031c13754df8c1207029e5c5d727950b1e11282c6a5270bfc03992e2a19f1c3c867490d921a1eba0bbc1290f5e4a4c0bb54dd8e620b6aa6dd4d504dd536630481bea9af1d5c3da54d5903e2112a69c60d0c121ea2a68c213051a08eaa67c6690ac61e72a66c389259d0b2619e82250591532e35c9390a993106421954c78e621e92a62c6050109530e3ed88b4a98319fc33985e6a95315b41c38595075e4b3c3da92ed0cee52a2a58c387296102ae05780ab005152fe2a08450a97b1134a5dc607282d52e61c394b78ada1e92a5ac419085d52ce42c881aa96315b4a4f54af8c5a07a2a56c6b907660a04a55c06f050952a63148122914f205445354a78b1e031c0bb54a5848e18240e154a38932142aa50c41908c949362e7924ca93f1a0c967549b8d0a02dc126490fa5de1192435c78d0e8a0a6c43549018c5e4e6244bc0c70b1e1e3435584651126225c3f188671042243c0bb84e70f5d214e1b7871b021e0b2c42988510fca24040b1879d28e3026432f824ca8d3163c09492f102ed517624c84d4a8af0d341245421914612d2435c86b0f5d0ae615c823ca6c70dac2ae80a1021e058a94dc0d105094a2e4468810a50f18bca245281911a10ca93dc24704361a3a935c05125ad49362ee868ea45f075c13f52138c0606fa8eac07525f546be8d7906700c641628d7c05b00ba450a8d2c5fb277d467602281c0a333517c15f9456a307016403d5163a6f2441e4128082a1ef01b494d4437a6d24efa052c437014a227493550cf81f60aba32dc65b06bd42fe0379190a14700c49b49486a097016c03f50498c3217c4375863ca08b0ed42ce87b49e8733cc0c98d02921316543da489d80e2510a43ec6f30c9d20ee017939710fa441a403c4b3100d20063f1889c89a301bc8c140a589a2469485190f700b20294926803300fe1fa436390cf23aa242441d84d1234a428c87b8059014a4934019807f0fd64c2c9668801219e47542da861907ca4a1c251946f235e06ac158811d24264efc0b290be9077433c8ea883b293e13448d290a321ee0164052924d006601fc3f486c7219e24248ea4f3d8c324d2a41dd22f09a2469485190f700b2433c8ea916305da508490944d189a21fa43fd86c70fd6469485180a5249a1034943840b250249ac8cf9163080e49ec01983c7219e47540cc90f700b203a490990bf04b213de04681cd0192049c3ea44d1814a49348d290a3006643dc02c946882af0ecc3da40a59002433c8ea91a5214643dc02c90452092029485f8157250250a4265928709a246bc018826500fe104c9b18f4284cb17c4018861900b21fac3f4930b0d8e232c0d588f1266a140c14d836b04be0994404883b04751346400805102ae4a04265860f282d055e05290bf10021344943947f24f646640ab44d1a34a428c20a815789ee433c8ea91a5214643dc3f486c702ae4a1c478921282af1fbc45680a5217e200402884370c421804a3f927b233249aca0b84a32732138428f40a59002014486791d521ee469485184d1250e186479e928b0bda029494084150882467431f40a589a24a1c40080511e7a4a2c2f690cf23aa18648d290a321ee0234265941707de183c21091af014a20c482540a5a34a428c01687f5261602940d58157225f0ac408e504b91c6484a268d26b0c022004a1484370c420144a0b84c509a2150498293990fe301d428644d190021804028941709a20fc421b862121ee4694851808d005a026402c904b208e11443f886f327321664362825300f6484c3f587e90fea1b1ca38945d245d200686791d5234a428c87b8059225e00bc400922f00f604ac8b1949b293f18649359465250d5276017840b2735526e87b91a52146016486791d5225e00bc03d87e90d8e24269ec921282571fa440286c70fd6066499882ed01e217040e689090255526615e81a6a8bb433c8ea91a5214643dc02c81cd05da52649354801a25e2004943945d242510f6307843ca8bb433c8ea91a5214600bc87b8059284e4cea400d1a5214620048d7802f21ee0164a4a945c9003484c87b90cf23aa469485181ff0c0600bc02c807b0fd61fa436393d90b8249ac3be92811002)))) (q (q (ReplayFast.packedGroup 6 0x1dac7f34c51829e314469a853d0a963bb40878d4f0eee135a776cee10eee351c2058eec9aa314f42a78453068e053c2a587a909ba3d3c69a8c511aa2353c77bc71b021e3bda7a7c42d084e3ea47f18ee10de60b0469d86611a7935361188079068e0d64126853d0a9608143bc87a91e9e3534210842d1e6e1df402884d91c4935366a686f30dc62e6a6a6c54f0a7a1144a0f4cc3846221741a38359049a153c29e8cc30dc633043798451000610ac65d4cc3846221741a38359049a153c0a9853d02aa4c5430184532a623534a8b87a91976330c21386610de633026a6c2311a9a3ea2a98c231068e0d3c18c83c5196f0ef465b540d846201e442e834706b20934a0684d101da1bcc3718cc0a81b07d4a06552f82aa0544a8dc27d01ad50369828f3a932f037c14248e5a616212242ec359069e2174140828504a616fc01588e52a3e265c2fa9353104e212c371829491cb0d641a7885d05020a1412988e493d70bfc9d148e582aa054c98a940d11ca27ac7ff540d93d63a1a472c6d104620a5442488db11ca3f244f5c63305c5265e2a785450a7a152ca98953890bb16fc1a38359049a2174a8f89eb0da2546c4cb8e3f281a4d7c795540d90ba546c4cb8e3f068e0d6412685bf13d61b44a8f815502a254bca9892e52a7654f43f6884b2a525032a9ec02b0a9e151429e854b23063a9ca2a83baaa7700ac71f9531041e0bfc77e805b00f61b442a785450a7a152c3f6884b2a523a9ca9cc2e3077554c63198f3aaa5f05540a88cb504ba503606b8ea6932f265c1a38359049a16fc42e89eb0ca2547c36885f50352209c46e866b0856212ca94829504b650340aa815101ae4bd475b540d9d52038c7b34997aa360d1c1ac824d0b7e21744f5951f005639dc71885f526a6208c36389971cf639d602e83f8932f1b4473b85f500564d4c98588d110564ec441188051cea3a3c7439455132d39d630a863d081a10547418e871d1a014498092d50a0a39c473a84e105ca016ca06551b868e0d6412685bf10ba27aca8f951b1cee17d402386d10ca200ac9a9882711ba212c335842701c254a4737551b8a7a153c2df804708a60d1c1ac824d10ba27ac36886512a3e546c2fa81a9104e237442588e50cd6109ca9480e11d6554a612e8294aa37011c79b842d1aa7022465d49ebaa3e27ac7a64d4d885a32ea4f5ce97005606a441593b113d6011c7318d2f8a9e151429e854b02aa05448c189ef81ae4c424f5ce970a9e14f42298fdf085a2e4242ec34706b209342a781530a7a055498a845310ba3f7c74b842d04622e4246fc62703d5217629e854f02aa054c98a84530b7e0114015834706b20934368885d11be3a0c71885f313d639ec0f586130c4e546c74748df82aa054411888df085a34bc4f780d72a6927be6978545069e07ac31887b91aa61aac6a648df8462237c7af81eb0c663f2246fc25b19692176368804f008a05540a99315005606cc4f7823111be392c42e8f5f26bf096c30e805d052a4d7c0e8485d82aa054c98a81f103ea3f5c30a9529286e2172a94c34f06aa10547e48fd30a0a4b5431988ed273f13e418848df8462053c21685f311ca34bc6288d3511be096c44183e307ce043c76a8e3903ea103477749ef8da201140aa8153262a00ac7418e310be627ac73d81f51d1e1854a8d49eb82aa054412d861d00ba074441b93b101ae265e8c18e6e8b7f054c0aa8997033654bc01483cf0b7e54a41188e868b7f0d1c1ac824d132e05540a9853d0a9e4c54229952f0b7e0d3c4f589ef1d2640f47ed842920264e7c4ef952181c60a129cfc25d01c63b124f7c34706b2093429e854f02aa054c4cb931508a6066c01495212a5d265e2df834706b209340a9834f02aa54c49cf951f13d6265c1428281033a00a41e689ef2a51265ea8f815302aa277c4cb903d04b63dcc0ce9537aa5200a24cbc9df02aa054406b815302aa54d40ce8029079a265aa8fd5372a3e3a4a9cfd5310b7e0d1c1ac824d0a9e054c1a7853d02aa114c1e68029033a0a04a99953513be54dc9cf8e92aa6f08ac1188f48aa6b54d412e82591eed54d62a785450a7a152c754825b262154ce0aa815101ad54c62df834706b209342a78153069e14f40aa81511f3239f47ce8f2f2a6208cc22983cd005206741408f5713be099c06b8eac8b7f0d1c1ac824d0a9e054c29e81550b7e3e6473e952f2a62114c1e680290bb64be47c455319e5e08cc0a9815513d610b47c283cd0052174c1f8552f82a605540cd952d805254ae1e78f88aa4f3d7c12c8eb2a73f39ec7378e7704b208b44ef499382a605544c945bfaa56054c0aa85bf045a08c473b819b2a3927c60aa815101ae094c9cf49938382066c2e880288b7f0d1c1ac824d2a4e54ac2df853d0a9e114c4c989eb13df038c21349eb82a605544f589ed0051109e4f7842b084e3a0a4f7ce89085a3f3a4c9c35902a60d3c0aa815104fe277c4cb802913de264ca9689ea932f05444f889ed132e54b60638eb3085a39ba2dfc34706b209340aa8153079a00a42ed85d32a56549c2a7853d07e24be4228952d0b7e3a1aa96c15502a64c5479580e302aa054c1e68029262a0d3ca868ea704b2277a2dfc15502a60f3401489b50ba60fc42108151132627bc2f085db262a0d3c2fa81a9104e4c2c46e88d12a5a0824070950d0d86277c36580c70cd6) (ReplayFast.packedGroup 6 0x14542a28509079e054c0aa903d0052066c79785f103a601740308e4501be3ab2169c7f30fb24cb428a81530a7a152c0aa8f8505a63b6426b84ad12c2257401442d382a6053c29e854b02360b4c08c532d90ba3e540d987f30fb240f40a98155079a2524014503d8812103c440cf8525263e323ecc7f310ba3e543ec8f571102388620a84091c8a337e0238f8491031864a0f863f11a2235c96693b118a238823eccf031f2a337c0238043288231447c28ed91f4a220420484ad09ca1f6266fcf890c663e540158f030a2a15142a58e45082a337c7c2903d0a1a4b6281ec0830fd64b349ab876f1f41337e02d8415283e00ac02980511e5e3b649cb87eb27624c2c46b81ab058a3e84a04876f1f49314602380431f0a21b476c47f390ba3e5481e941f0fe600ac7c881b306b20d1c29e8cdf281a391420684131f0a3e347c48053087e091c79783ed09924cb40d5882b276231442ea87a50d2d50360238f85080a03ac7c6512f82a6054427d813e99bf40f473e854f0a7a337c02380eb1f0a3e34226842917e9337e42e8f95207a507c0158f911c8a337c03f912f281a3e02a0fc5ef0be23e140298f2ea81b50343ba8fa4a81b4ec446b94098c2e18fa9f8c1b9048d44be9d888d70fd64c2c6ad8f850bde18fc30a8f9d28863e226adc05300a23cbc9a68ed899bf017402d8f891eae3c0c31988ec8fe740f40158f9110ba3e540d981510bd2172c30386090c0a3e147978fa119be391402a840d225e128c1f288850fe61f7ca2f8f8100fe017402d8d5aa25f3e54722840d1e5e053c9f8882b225e06aa9f8d3b100fe016c7c488ed1e05337e7d08f2f1f0a0d1c29e83550a96010c76c84dd05c212cc162808919bd40f67c8815502a654b40d9903d25263e1442e8f9527e210340758e44a7e3066c0ce80eb04122712949c60722f710fc1f8503d90ba3e540d9835902a60d1c0aa903d0052066c0ce85d30bc2091c7ab8619252645ea996c4cb09923b641628fa0a527174c6d794171f12148c96c517b9f1a39f42a7853d1f0a1134202917b0d961a4a81ecf8d10ba3e5473e854f0a7a0f347c2844d080a3f8e2148aa29e9f0d1c29e8eed8d1e39d63bb87a49bef1cbc3d24daf82a60554a044d5d8bfa193a6adcf0325263d5a69ecf9d1db23e141a38545069e14f41aa854b0eee1dc43be8fa109ba4bb47d28f8105ba12cc3d682c11b5d17d63778655253e193a2f9c3470a7a1bd421f87770b7f1e9434a442d8e5e13620d9c5bf03663e6473e842d1f0a17cc0298047005634f479781a910564ec472285f51f1231464768c508beb3e5479781a9261623442fa86131f12510c7ce8d538d9a18ea69ec0531cfa01441a38359049a3cbc7cc82331db20d1c29e83550eee1ea47d082e1058a1e6469e4c519aa23c0a2f9c0471c8a3e442f984151ab517ce0238e4500a63cbc88381a8885b06cc73e8f990b7e153c29e854b07aa17cc216845318a208cc7978045009e391476c8d531f22135c20584ad1bed354e0228e45005635741f188850fe6354a710c0831c8935762068d5b90ba3e526a9c07d00ba016c7c48f5726023c0a628c53d0a9e0f5422981b31cfa3e64216834706b209345c8485da60a3e220d9c1b31ff6510c0d985bf18a2397c0228f492a3e21747ed8e93005640f48d28d53104e212c982902f080a1b5c809952901c23b126a9d1a51056220c07a8d4f81d6404a628c1b30b7e21747ed802b1aa640bc2068d4f1ff6314481e943b05c6233c31986c71cea3dca628d53304fa31447b94d4f836616fc42e8fdb00563a4c6a78f49009e354c817840d0bde3bcc7628059088220ec3f493b120461b1c46b933b1ee64fc430b90471ff613e496a4d4f9a9e40bc6a9d3051ff5353e8d2882b27621034220807f10063b1402e903d2a6609f47b9485d8056014c02380512a3e3d2472f8ef310ba353c8118d511e3e01ec02e8ffb26023dca6a8c05b00f5353e0419183082a3b147fd9455205d217674987eb26164d4ca4394990bf240bc7de87792081029e04680a6884f03b444e8e4e83670d1c1ac824d0b7e21740d984271a9b510c72744279a8a153c29e804708a603ac0238231084e354a26fc4df110906ce42e81b31a8b510c74341b390ba16fc0d9802b288608c47fa86df1a8a1fac424829504a654cc8c18eb69a8b17ac2a781530a8a14f42a58155259a4c2c0d483bb262a3f24216840d07c534de996844099870a54129953301d9314602e861913e119b6209889d1fe906ce42e85bf0366314466185f5277e209c46e823100f203b444e8feb20061b94215866c98a306cc2fa93bf10564ec442e85bf005605540a8930518a210dc220805d1d6e546c7b14c518de6330c1a3823106b209341a78d370efa0f146288fac9a6f400c0d183470a7a0d542a58ff108163f2402882e11dc6136416284af1a6d330e2fa93bf10564ec441387f7046200ac6618005814e001403d4d359fd610447f84cc380560d1c1ac824d198610ac2fa93bf10564ec41188d3523063aec44e8fea9a6b108471283470a8a0d3c37987790ed638841e287b50dc6356c6a287bf1ab9330e2168231068e0d3c21386f30ef20f147d48c518dc60ef46a241b390ba08c42df802b068e0d64126854f02a614f40aa940d1986353498a804f036607fc2298d5118a210b47d48f5f00ba01ec3f486c726ee)) (q (ReplayFast.packedGroup 6 0x1d7c35f42d78de219542a2834f1fea18ac66f427da8863fd2090c27d0ee2048213ec1b30a8a18843788655069e337a090c62103a6028c0d986550de20d1c1ac82470c1209f40aa8153262a066c29e854b0ed613543d282d700520484957864e8243054c0a7812115562ad451c8ef713110b5e310819b002a4ffa13ec15502a64c54a218e4f03360d1c1a783550a963f242058ff51fe2188432788d903fe1dc494f8f631f5a0c3c1e2900705de0ef452a40a383660d640a9834702aa09f405182d7084e4c541238084884f510c727840d1a890b5e051842704fa028c20988031fd5028e13e815302aa028c16b931509a3134420684131f9d134672984051c950b5e051827d03a618e420a841320163a249da901500063fac36b822b290e209c415884b27620a5412d8f672602354478a40a384fa074c0d98359068e1344123885d082a10340518e8d1cee3a0c74380310c0e10fc93583ed060639c42648e6f1d360164a4a40a386b20d3c01685c706060a140518f4d290e20ac9d88d2e81470c0c36b89d901463d1416b8ebe93b31b5c79b82d71d65028e36b8303068e0d543039293087e01441f684c905c2028c7688ea105af08aca4388e52a51028e1ac834f06060a140168637029e028c1158ea7011a016412e89dd014235844ec82d693bb37e462149d98142041c50d8a1d0fa9028e36b802d145e1fd498594871d4e023402c825d014627644ee8d2b020e1f52517c02d0fd621246a89529052a3a8c98095348b8f153c2a2853d0a960eec2e38ffe90bb13440e986399c62398c71f85c78dae18542f89525290d134613e81d302a6055498a84d11c62398c72586d70c2a10247278e57060638d40aa815303360f3c014804f1c72023498a8e4b007217bc1e392b11e824bec97c8e6b1c761384319805f01e2390431d82f50b8d13460aa8153262a066c0e983590a8a0d3c20a840d1fa63a0c7ef8fc9005a0f3c014804f1dc20c0c1428eb3011a016412e92ed079e4ac47a08fe71e1a1eb46a880f1146228bc99e430386b20d3c0aa815101ae4bdc17142d78fd601ea13ec1d30c72134413e885d04fa18e40e982d7060613440aa8153262a38846c094371ab536061e781d306b215141a7815502a24ac497c87b90c660a0406b95350b6236146c087c11b053b367638ef51e4623c40788f77025a0b949724d5ba04e50ec7e94cc380b2016c75f88ed1d4521760aa8153262a3ffc7e49437287509f618184d10c72074c66181b31c4205540a993151a8a17bc32a802d0c12510c374885d0c2618643618f6304a609f475b84410fd61fb4966884b07c60a5421093e69a8b510c7e44cc39986351474b4cc383a606cc36b8d5a810b181c04244d183a61ba471081d30c7218dc66184d11a0a37e697a8208998739dc2f88e8728863a5c628c6152a310c0e0e9863905ae06cc6618e8d1d121bac7438d5b1cee17c404193b111ae18f4309861718a20c0a661c6391d9a3e042a7853d02aa054c7669315089a06cc304863903a638846fc86550d26088c04187ed10961ba466181d29e7b094ca994df98a9e14f40aa81531d9a4c5422681d30c72388416b8fa10dd63cf47e984291bf13cf60e982d70c723b347d086eb02aa054c98a8f3d1fbe3f8ea1b932e9f4305540a99315201640547e786d71e793b360e986391d9a074c71080030dd62ffa401c89d01d9134631b854f0a8a14f42a583bb2146200c02e805900b63ffc7b18eb71e2213448c882ff041d3e060a98155262a3f247f584df2155388671086389ea7177434b4f3da86e50ec98786130c2e31448274ecda20e521a710c0832762235c8664d5b9d0e0f3c0a981550336182498a80291d0600ac0278e7101061fac9d892cd11ae201ca1d930f1d363a5c30b86190caa3a7c73d870726dd35369d9930e90bb4c3c46b93b10882038c75b463985ae074c1ac8545069e395c6a68e631c9e0f3c31c80e31c6a0a14976825d1b0a1eb49588e6a8c7318e46a686370dfd18e66a68e6303a61b5c42e8e4b05ae395c7188d5b0c72394a6adc0e31cc60d641a78e35050a09746c14cdf8f6a1afa31cc6e90bde42ac96688d10c72184c30b8e6b1c9e314627c92d890bb38c40e9815302aa314216bc1d302a6055416b885d1c62392c628d3151c7e200c6a68e6290bb522c0e947f380a21a62042c43f01090c0e74f8f532146200c02e8059209e3df4a978ecc85af074c2f78153029e0c0c31f88c711a2235c966930b2762020c7188e39007246941f293571c7e128c733804f05ae0482181c30311a25222181c61902a60554966930b10da1ba432088d72762020c7188e4f1c8238e48d2819d1c7e013c1e7802885a719549b741d3836639f442e8f950fe6074c7c082d31c8a00b420a80830fd64ec4966930b11ae54ac1818f850bde4d5c79e934b28123e847ab86130c2a3e943028707033a4f147ce430382a6055498a8d5b1e5e00a42f8819d0c7e18647ab42d390ba3e543f981d303660b4c181819b033a081c4e2430390ba3e543f981d31f0206cc169830302a6055401483cd1f0a21747ca87f303660b4c73e854f0a7a03ac7c687d9889a3f8a181c047008a010c7c28f2f27563b62169c40919be40f20e9c7f310ba3e540d9815302a20b4c09f813d05ca0bfc1818f571f4a1f64710941f03a6502402e88d11c8a4b3462847d98a96) (q (ReplayFast.packedGroup 6 0x4244f38028824317e48014109868e0d640d18247005a01f40a7805107d6313c6a58ee3021e020c41281a6815301f42a785450a7a152c1dd809b005a074c02a81b3014601f47fa854f02a614f40aa9315089a33fc0fa8f6300ba01fc3f587e90fea1b1c05383f903ea066c0a98155015250740d78aa3005102a62a783590a8a0d3c29e854b02aa054414089ee8137020c3f486c70fd6074c115802d00aa06cc051807d1fea0424966822b0446153c0a9814f0a7a055479d9315089a3f24a0e83c707c63ffc2de85f707f2400c7b1863903ea3b8c624809b0151042602a80a300fa3fd42a781530a7a055402e8f631e764c540fa844d19fd02a696687d502120f8203ec0550146074c0d9835902a60d1c0aa8121260a3a3c72d900f100640cc36d807d0c0e4c541238f47045602a45c7842102aa054c1e7819d0052014477793151e8e0d1c1aa841108ee4b541f6901f0992148481b82e1058a34e2054ce8f02aa054c98a8f4704560f3c0ce802900a23bbc807802b045e104480f93011e36016c6a894950fd640dc3fa930b099202a40d3810f172908be747815502a64c547a3822b079e067401480511dde00ac0a8822f1e36020c3f5930b293227ac7dc422f8c6633446a882e50fda4b94425942c80fb074c0518055260a403c40190330db6396c7168e8f02aa054c1e78121033a00a4015863302923f5c203842901ea3d1c0278eef198a08bc11388ff1e36016c668807d05ca1fac3f6941b259a226c0f883e109023ee425884a908b6115c17582e9117523fe0aa8153079e0674014802b1d1e403c07a8f47009e3bbc21484070c66020c3f592cd11fe4ca480f4cd180b603c403e87e9100a51d2662c1d3014604849828e8f1cb60154807880320661b6c7eb8407085205540a983cf033a00a401580f51e8e33142a7853d089a351a662c15502a60f3c0ce8029044606bca268253284a213414a40f5880e03d48d24c438e461c4a512c19d144928b65168fd3080e402a516c40b08223f3a512c5fd06aa152c32a85e70ef21dcc3894a1980fe4dac1fc480380aa200a508cf67080e3d7a42ec05d284e0fe22f9d015080e3f7a21bc7230f4903d696380f482434c1402a80a303a6054c0aa8e8f1cb6403c7b7802d00ba048481985f31fae4c547a380ed0cda10dc2da89f08be701740168429080e01fc3f587e9259a1b1c1f185b511c6074479e8ec082430174016815302aa1b6c12d83f9106620dc42593b1052a01fc11584071e8e4c547eb40558146074c09080551d1e40cc72d85f310ba4bd47b7805d07f220c498592f91b5e01440278fd7234a3d1a42ec5f3014601540e98e8f024240cc1ac8153068e0d3c0aa8303050a3b0412e885d262a091c7a3822b1bf232d242ec1d30146015472d85f302420c0c7478ec120663bbc7eb885d25ea3dba42ec3c7011a0164016819928a20fe42058831203e1f547a080f11e3517ce0518ff500ab04840e981b306b20d1c1a785fd0dea015412385f31cc6217432781f503fe39041408d2a8be70d1c1ac8055048e06cc37a812103a60d3c0718285144a17cc50888d92a6a332a2f9c1d301c60d64090834f050a05540a9834700aa091c98a842d03661bd42a785450a7a152c51686130c4e189431195351ec628643dc85f319b6335c667869d262128b651281d301c60d64090834f050a05540a9834700aa091c98a842d033606cc37a85fd029e14f42a58a2d143207aca9a8d5b005206e402784d71ec601746218cc500fe33443f4810f0d8e3bd4a368ea09ab754d44dd4a198242038c51281d306b20d3c142815502a60d1c02a8247033606bc0fa80292a6a2862516c19b02a605541e78a2c944b05540a9834706b201541239315033606cc37a85fd144a28c41e78625145b00a40d7864e944b04840e980e3068e0d6402a824703661bd446c9535069e0a142fe83550efa284432786250c4636bc18781b9078a3eb46648cc50636331a508c1b30dea0d1c1ac8055048e1df409081d301c62364a9a834f050a066c0a98155035e00a45178a2d078a16c450887cb144934be2fe83470a7a193c2ea8eec885b00b40198e8280ab04841ac834f2a420154a99812103a634bca9a842c9a5f0d1c1a78d5a885b06cc2168d2f260a35845188ba69ac30d1c1a7877d0789015602a814f02a2121c0ca4d5b8c4e07ac0fc83c480ab06cc37a83470a7a1a5402a87a499bf1fb44258cdf1d2e1b649ee4cdf8fda212c3f5930b0456469414a86d91fbd01560d986f50d2a05540a985fd0d26177c2f08029005610b40a787770ed61cc439787791ab6337c08e80549ab706cc2168d2f0dea04840e98359069e0a0407195351ab6413c7bb8ec70c3e17ca6adcd5b0c3a17cc02e8eb10db24caa6adcf6b1ebe102c36c8d828be70164471883727624c14518807e885b1bd42fe853d0a9610fc93583ed0d2a17cc2164d2fa60a393a695c25b1c920d1c1a783c50db20ef46bc4cdf868e0d5431381f52426264c0f68731009e0c9416e485d8c4a393a13ec7790f4904860d986550de2048442e827c94633f242058ff0945f0d1c29e8e74943700c40168e7693b3535c35f485d8bfa1a4431083470a8a0d3c29e86bf0f4a1dac3da427d814609f231cc04f2a110b5ea8087a4824306cc0518359068e091c09086550de218240cd82d71fea18a41e792d90bce) (ReplayFast.packedGroup 6 0x152c31085f4801700140058e3500e2393a01ac6e90529002e7188e45000a00341ac834f017e393c03b8e4104fe09641f0800b1cb64cec419884b0c72397c13e87f50529002e72280051c9e01dc03a834f017e0d6413f8e4104b20f8401a81991c7638c40468057001a0d1c2df827d0bfa32d4123800b038500d671d8e41069e0d54724830d05da331a005c2b10a7a152c3be946f05a2395c71c84d91cce12bc07880351442002c08845bf87c239140028e4f00ee390412c834f017e0d6413f8e31068e093472f823119690f8672280051c9e01dc7208259069e02fc1ac827f1c620d1c1f085bf049a397c118864d0dc634c22dfc5bf07c2393c722800500ee390412c80751c760d3c05f835904fe015c1a388831c9207fc3b9832b048e39ac17a8d2c9107096471d82ed039a20cc42593e88b7f0f842fe8e4f1c8a001403b8e4104b201d471d8e3100ae0034111822b1c7e07fc0e28e4905620bb49a481cc87c300147278e4500ee390412c834f017e0d6413f8e3100ae00341a3814f0a7a054472d8209041a186499d883310960f8431c8e5f0c121fd4a0a82950772088c0ca81c5090e122c16885be8feb1b2c36b8e630c564fb231cc2310dbe0a52256c501087e093222bc5b1091909f6111827c87c302fc07642d79182169a13ec22b29be38fa0e9c2d70d1d06be3aa8508834f054c0a7802f1436521473841218a1a3ce2051c3bd14f501f6303804722f5001602a80eb0009015600281b30146069c31681af00aa403c0fd83e103d9015600280a3033a06bc0a9815500aa011413e4055835e3a240e980a3034e12b431681eb04a600140ce84571f9e06cc32a854f0a7a11341ac83470a96091c0908003290e01f465d88270086212c65c805507ae1a4c65e860509b912b600280a3033a06bc0a98155011209f601483cf1fd506be00280a3033a115c0e9815302aa09f425681fb03e618e41e781ae8c733fd42a785450a7a152c7e490ab110a1f7ca4383ba895b0014051819d08ae12b43fa86390fb310147e446398fea028c002819d08ae3f240aa81530146067431c802904fa153c29e800508ae1f6231cc7f503a612b40518005033a115c13e8359068e01141238639215622143ef94871e751fd605181a70c5a4be231cc045021232e2256c1b30146153c29e8005033a115c22681a70c5a07b41f081d304fa0d640a9834702aa3f5c2148ff5079e00a402282471e8e08ac5c843e18c5a19542a2834f095909f605181a70c5a06cc32a8545069e09f40f683e11d1e12b637789d887c3074c051827d000a06740a9815507c20114a8e43e1833a115c74184050dd6054c0aa951d033a115c74180431ce20f849868e9f0c2e4d1c25984ad1d361dec74643e1808639c473b834706aa3a0416c82bd19b909f600280a3033a02240a981552a39069e2a78005014614f40ce8457089a09f40d3834706b207cc12381b3011218e20d3c27d000a028c0ce81d302a605541f081a71d12405480786d70fea0f3ca26802904a60114001884da90e200e94488268feb3fac0d3c00501460d641a787f5008a36bc0d347f583a60014051827d07c2067422b8359068e091c97a854f0a7a11347438fc90852351c2028ff48c73054c0aa80290ba2177c37f869287c3088c1f08045132516f6747822b1e8d0f8697a80a884fb00140518359069e07ec31381a7932e07aa090ce890456000a084c1a71d05028e08480a28153153c2a2853d0a963a1c11583ba81470d6409080a3000a074c0d9834f04fe0f840549535045e116c01b822b0962521c413882b0fee220c13e90ab2a4d09f6303804707e210840538eb7008e09f2258cec104b23dba22dcf2b04b23a9a117c65527d502a60e983e1069e0d6413f83470242091c05485db13b608ac97c8f3a8153028c1a7835904fe00142a781530a7a055422b844d015208bc014445782a605541e6804700510f861a7835904fe028c00281d31d0e39ec7378259045e09f66d792f8845f153c29e8047089a02246678ccb08d633320d7c0890051069e1158f368243028c002854f02a614f40aa819b262a011422680a90051042606f800481530f3c00281d31d0e3f2421480df079e3d8c1ac834f04fe3adc12c8a1e814700140a981551fd60f3c051819b008a00a2051cf671d1200140e98359068e0d3c12380030456037c13f8ebb04b232d404489de80fb054c0aa89b5136e00a202ac6cb052a0a5c111822b077a000c7d8804503fa264a002c05500fa3fac002807d01463f242148e8681470014084812108d6074c21080a300fa3fd40d9854f06b2054c1a385450a7a152c0aa9315048e507474383bb1ffe08ac05494251099048603e8e8700fa00142148fc90212074c02a8005014601f47fa81b306b2054c1a38155262a091c210941d02aa054c98a85fd0a9e151429e854b07763ffc11580a91a92212469a930b07da4efc2648120800b0014084c07d1c9d03d61a3853d0c9e09f4102409b8bfa03d2002c1b303a6028c02a807d1fea17f42a7835902a60d1c2a2853d0a96055404d84071a6a3a1c7e49315048e0eec115800501523ffc07ac6550dde28bc34840a982aa054436d9529052a4f5c75b4005805a212442687f52762001204dc07d1d0e074c03e802d015203d47e4809b01520d1c1ac81a3048e351c1e6834706b2068c123815302aa))))) (q (q (q (ReplayFast.packedGroup 6 0x3fd47438feb005a104c9de40358192001402b8079025616f47fa8f891d6e3a1c0468cb508821fa436387fb26763d8c01a80cb04a609747ff862d0b8d335e1a3853d1107048c2a2834f0f6900d675b8f891d0e04ac65a84410fd21b1c99d8f630fda212c3048005001a01e444186550c5a00d40764cb58826335c7f548839d0e3adc0958fff11063fac65a8cd7881a34ac7e44cb58dae34da01ac6f10d86094c0ec81c1044600d22e3ccff27d916f6064800500ae04ac50d810900fe1fac9858ff51f1202a44658f3a82134dcc7c48ff51d0e104c2068feb1f9202142e340c9800a01e403880ed00f2001403b80c904120d3c038835904fe015c006812b09624a4c0848f6f1e563d5c73d85bd1ebd0426002805702123e748198f4d1d2e3f7c2dec40d2145042650d9373000a015c0e98837276201fc66c8267196a1ffc084840d0b791ffe7ca840d1f09074e30e83f903a2069e1338eac81930d3c002807106b201dc13f807500ae003403c812b03a6083466b84b11a5603247ce8f851eae3ab47ca8e7d081a5142064c0c9034e3b1c7608ea90ffe3aca0d3c1a70fd24ec436388d71a0223c4a3690329a033dbc7bb943b1ebd12c632a862b0de21b0a064c12b1a5610b466c80c9081a3d7c78688f1106e4ec46a840c999b210b47478f1b1ede12c404680c899b33b042068eb299af01e40028c5980e203b2257cebb1e2a3a247b381a7005a023412c8c58834f01fc22081a683a70014038807903a63e540768e7d000a01c475680771eae015c03c812b095e51446808f9c895f10346958f8483a70014006812b0c1207040e1834f00e20d6403b827f00ea01e42a2835502a23404a9a8c7d01da12bc66b8d2d1a62336433b81d307ee18bc66983170f72331c4ec8cda9a631f1c66a81930f9233220e9c01b003a04ac1a3853d03a534b6346848719b21f1c66a4d2b887e1402680c34f000a01c41ac807704fe04ac32a862b0d8633fe37880ec99a3195437793fe83d30d641a7806f050a07a2662c04b1989333e1ac834f060252ac9864ccda86a3e22662c609048a0702627c0d9000922ee006804100090ff61a3853d0d2a1a4c30287a4852f054c0aa85df0bc200a202ac0eb01ca0152112c6290d8505b6002806b1f1105ae0b5816d117504ae112812b199a3b12095c225198a0a5c7ed8225001a04ac8098ccf189e397c018802d1e923a4c30783fc989f333c14b8fdb044a0034095901306b20d1c04380e71d26093401b8c4e999f33446678f73052e3f6c1128057001a04ac80980871cbe33fc749808d1f320964064c0c9284533fea3f83fd0c1e0822668c0bf199e3dcc14b8fdb044a0034095901306b20d1c1a78f9904fe0964074824d2666547c65a4ccf99a20892662cf1f00ea3fea62cc0c90fd10a5e1128cd11ff63e647b982971cbe00cc62c822500ae04ac809807100ea3b1478f825900fe1fa407480c9011a3a4a62cc2971cbe1034019840b205e3fec811822500ea3c7c00e800d19ba3dcc0388ec500ae3e64241877d1f79120e12c82ed23064dac0e642978256353a112c12b202606ce0748004825704ac0d980e51d2504ae72f8225198a3b1402c812b1e9200c40d98e93199e01342098411205e408c30090c5282e3bcc2649495208108960aa81b31d26333c026814f06b204ac1a38249017a10847a48f99198a3b1402c8031079a38bc0a4834f00fe1fac3f487ed26161b1c425889b1ff61bb42418cdd1ee609fc9ec82590b6a073414b829503560a6c1b2838f044a3164404855b1016058266ec15302aa067403b8028999f04ac7a48fdb0bf600fc234853d0a9e112c6628ec503663a4c0a78155199e397c203805900fe32f43f58223259a02f40248ef322c652744038fbd20461dec8204ccf86b20d1c0a781550082092405e4cbd8bf600fc9b49352825706cc749815302aa066c02595371ff6015c0958cdd1ee601ac03880751cbe3b1478f8cbd1fb600cc7cc82590c8601fc81787e90d8e07440e6861f05da411c3b98fbc997b01d40388ec500d6397c02b812b19ba3dcc1ac834f197a3e6413f9412997b3b1478f812b19ba3dcc0d98e93009632f4817861926da3ef47cc825911e21bac419883710964ec414a807f044600bc89b82cf1de532f678f8ec51ee60d641a7835503fe3e6413f8fbd061a09641768d66825733747b981b31d26012c667805719fe397c2098407082232f47fd902f1fb6408c78f807128524f3c7628ef3005e34040ff8d5102563ef2680c603068e0d543be82dd038533fe667806b1ff533766678cd180ee3fea667c1b31d26012c0cd815302aa54da662c1b301b63a4a0d9ccc51d8a02640d98ccd80e23fea662c099198a397c7fd806b0365331605f8469013201e40764cbd882610447fd902f233e408a093c2670c3a117c8d040c983321fec36381d1039a03242e081270fa132ee0678004997316440ba4c8180e254ca627d3331e9131262f5863c943f13446a68fce93df3e3480a83f91ecd277e1a792ec93b304a43a28f26932f103420a8fd29327340466580c7190123fe75b888388be3ffa3fac077289918e643883be8beb053c0a881948b7f1dec3d244af868e0d641268683069e001403b807104fe1514378953525da336466d848b0f7a33521f0ce411c8a398c12d932a84fb096ca1783f8822317f400d801d06aa) (ReplayFast.packedGroup 6 0xd405d8627001a001409580f58bfa19543778426817702ec0478f6281770034002804d011e0fcc51881c7009604ac01a85fd00f20ff432a86ef0c4203d405d43f3838e023c0068005025600d42fe83f307fa19543778621084f02ec32a8013002a10961a3853d11061afa1fec02b00ba01fc3f486c707f23ffa1f9c00d000a012c026807906061bd42218d2f0efa0812181cfc9080e3faa161c3f903a2187c82740bb8d1e02ec34842658bf6458a0d3c5fb26f1065e2a5800d0c4a0054095854503f220e45128ccf0a1a4b52096c00d2609023e0069305006b01e40958359029e0d3c01a808f280a1ffc0cb8413081a13444cb85c71f92069c006802b0092012c2138ee11e6e3f7c18182850be23acc02c825d13ba01ec42e87eb0fd23d7c98588050c664b5428281ab11da13841728107025a3c320d3c3cf0256053c0aa8cdd017a3d7c06e8223048a18647598f3711c600c443b88ca832f023c01a812b280a3f5c20380e9201d023e0478ff5011e069c7b7805d006a3e5465a8fd7006604ac0a7815504ca003403881971d8201fc7a387eb0fd2091496686c7017a4f6415bc421232909961e7808f006a054c0aa82651e8e066c025802884cb00d40d3808f1ede017465a8fd7006601fc3f5930b259a01e40a781a30bf6065c10483e503560124777810f165d069e0478035196a3f5c0a88ff5079e3374024804b1dde3d1c2fd9163034e3ee402d89eb1e35069e0478035196a3f5c7fa83cf19ba012c7a385fb00923bbc019807f22c61fac7dc92cd100e4e6c81b877b203d065e65a8fd702d717ec019814f02aa01fc65e87eb04464b349d380bc811f00d403c812b029e05542de83cf011e05ac0158033006200bc66e85c7104a02f4212824507e505ae04785bd006a04ac0cb826502d6069c13283cf19ba01346a2416b806a16f40cb83cf056e3374026804b1f0a3f7c36b816a856f00d42de808f032e0994095815302aa0adc98a8425000640547c68f670be20ff215bcf851ebe0b0c02e82b700fd1096303947a856f3e14a9a842484cb04ac2e380990292053c0aa800d00ae01dc03880bd088209149498f3700fe38ac7af82651d65065e04785bd006a04ac1ac814f069e05541ea82b7032e003402b807104fe110422184b1017a088c122807f197a3cbc22d842488833e3423f8f66832f0adc04785bd006a04ac0cb81a788823d9c02e81a688830d641a784b101ba09fa0d3c4410c32069c4f8847f9d764e7447841a782560d641a781a6888304ac1ac834f1eae3e3402e8619034f12c44f8827e832f0adc2f783d5011e16f41e7803500f20d641a78281032e3d5c7c68f9d00ba110402582090606069c66544418256110c0a9814f02aa00a405e819b044632f47974197858654d40cb805900fe10963f493b10d8e235c99a8d00832f3aa40cb83fd80ba23e2161c079017e065c06e86150dae3d9c02e8a1e856f00d42de83cf19ba012c0248077011e04aca1b82b71db23b44774943b08863bd432a952f0de23a8402c8cbd04460ff215bc5bd006a17bca1b8077011e020c3f587e9259a4c2c363880507ca21b4a2183cf19ba012c2f7804900f20d640a7834f056e0a143fa8505041e0bfc1618f2f084706ac0878b3a858718cc661807728763b3427092d4856f02fc0cb943b01c63e320cbc54f0a8a14f42a5931101ba4052047c10b011d05ae79b85f118a23f7a085c6eb2865023e01a85bd08fe1104006804d009601240a4814f02a238a47978f85283e3b640cb83c701b63ab402c807f10761fac7c892cd26164d3c1f281ab225e108c21284a905860adc087810b1e062cb43ea808f02d5110623f85bd079e00d4095815302aa337450c84210892320465d807f0fd61fa496686c70cda4d3c79b8f5f033623c40148071088132ee0a9815500ae0174014819b1e55320601a847f143216f41e78cdd190204ac22484210fd64ec496688d70cda4d3c8248f5e943316f41e78cdd08fe00d40a78155017a088c50c88cb10564ec4640c07f00ba016406d8ea8943304ac0aa814f017a09141e78cdd1e5e3cac375805d0c3201fc3f493b10d8e235c4789335261e286223fc5bd079e00d403c812b029e05540158033006200bc0848cdd0dd6209422480bd04460914795847f26ca286622082531901209679b8ee10c12331412281c5059e08322dec035025616f465d8a190256053c0aa8feb0886037405e8eb70446091402c8f3b00fe20944654cbb943232ec3f5807f19b3016406d8eb6997704ac2a7814f0a8a14f42a58155259a4c2c65a8fc9269e108405e8223048a232c1dd4cb5a80a04aa50cc04b0092013450c87eb010528667e492cd0bde3b8c79d9163100e21b47d690030ef63fc2336c421088611247c6934f1f0904260a781550211171e22184491f9d16f601580330062032e2a7814f0a8a14f42a581550776032c7e44441829e055475980cb1d4d0426015803300623e1479780cb8892032612280bc806b0014064803500de3d8c002803500de032c09580c9021211042de802d1d0d16f6002805700fe1fa436393351ffe096c7c44441800a015c7ca8e8f1ede40cc0168a188213042465a8ff4819700d407180c91fea032401a84412802032401a80cb197604ac32a800500da01bc1128f631e224ee480344418cda3faa065c12b0de21b2c00280c900ae)) (q (ReplayFast.packedGroup 6 0x4ac047805902d600d4064802f0c4e07a47ff80810bfa01e446c864f145e1ddc0fc80f500ae01bc05d8a1b01da4a4c79d8fad00f61fac66f930b04ba517c76540bba80a0c0c22180ba81eb001414b80f483d317f432a86ef021228bc00280f58d1e50142218302805f04ac01a808f00b205ac06485fd00f200bc37786210212026c32780f5000900be095808f00b205ac0648f6301023ffc12d802e819328c49498d34805f04ac02c816b1ffe020401a807901920c0ca029429000a015c076806d04ca20dc9d881e9005a00bc738426587f23d8a0f4cd511e2103260b5812b006a023c04080c91ec603a4132416b80f205ac002807101da0f3c0478cdd02d600140388081025600d41a7835904fe115ca9a807500b215141aa929303d23d7c77f8f7708163dac3b8877d0f720c5c7be8f5b05e2032a0f4c035010201641e7808f19ba05ac002807500e204ac1a7835904fe115c94980c90c4a07a4a9a80570a8a152c13282b70ee614349cc42b7856e102c42e8fde856f3c642418fb484cb001402b8771284e0b0a0f4cea910ba3b1a0b5c0db02560f3c0478cdd006a0d641a7827f08ae00d4a3283cf011e33740409535069e0d6413f8059025650142a2835501d2284451685f325621ee418b816b080e3acc7868fe708be074e17a8d6882d73c5480d82f501971eb46b940598102023c095803506b2054c1a7815501961bd40648059079e3374a2a827f096254d450a8d830052015c03a80e9069e0d6413f95351426285c03f87eb0fd21b1c3fd86d90a9e151429e854b1d2e3ddc98884f71e4501660958035011e032c06492930dea02042fe8fc900b2001400e801b00ae01fc3f587e9259a1b1c0b5806f1ec60fe47ff86550c421afc36183f304a61a3c15b81d082d7151429e854f0a9604ac01a808f01964a4c7e480591d0e0204064800500ae01fc3f5930b234a0eec3f788610fd21b1c2fe82651ffe074c7b1862703ea525c0f482b105ca0c9418e8fac80b304ac0a781550886037405e8eb7048a01640b58f3a819702040478035025610b42208feb0196109479d803107fa3ffc36d847f08b63f2223fc19d0256054c0a78155079a112401480bd00ae01bc111807f1d6e1fb412e928887fb11040958035085a032c2128f3b0c4e067404785fd0caa1bbc22d8fc9079a11242f383fd0d1d116e66c816a819702042208feb085a023c09580350bfa0d1c0a7834f02aa3d8c02e845b0336068c6628245019607fc05e80331f5a108403f87eb0fd24b3436383e307f24ddc2fb8fff200e400c32a86ef0c421c1c37683bd0bce0f1454a445b88823d8c02e8081085a04ac01a8f3b006201fc3f486c707f23ffc32a86ef0c42036c1ac834f26a1110621680db079e023c66e844100ba01647544441869e0f3c0478cdd06b209fc040815502a6116c014819b052e10b401a812b280e18949f2844088b710b401a812b280e0f3c0478cdd01020d640a7834f02aa015c03a807104fe115ca9a8441198a09140ff80bd0842116c019807f0fd61fa496686c711c20f8c4f785b503a23aa47bb85b70dda117c357445b9e1a3d7c7ef8fa90c3a4db222bc62527f5110622b84411f9e27bc019939c88af053c0aa8f4d1fbe00c465e807f04461fac05e92cd28c511060a781550db6110411180bd0842115c1fc8833106e226c9d8848100fe117c0198eb288af3cac7af803127ea5182220c27d1e5632f47af442d80f2001462c808f0102001422b844100ae006c00e812b006a17f403c8e87005a01fc3f486c701da01bc7b183f91ffe195437786210859115e02b801d1fd63a2466e807500e200b47b38f15095e3aec2418fb088831084002807918b2001402b8081006a04ac7438109005a01fc3f487ed0d8e226c02b8fff0db60fe42408f6300de23fa216c6bf07e61a3a064c0310066053c0aa9293085a3cdc22180c8884b07d466243fd8c421bbc32a85e30bca10921f9c65519ad099631086550dde0d641a79351000a006c2fe8621003a19542f386ef06aa152c13287130e4e1c8ca4b93730d21099600d85fd0c4200746684109803600742fe86550dde18842f386bf0a8a0d3c39c408181023e2205dc6f508ad0206047812b010202ec7c884110816220205dc081017601c41e7808f19ba3d5c02e8035025604447ce81d3106e4ec408494591cf904261e78cdd00f2053c0aa94071f0a101c7c686f5088634bc05e80f58efa09141024081817601c4756834f079e023c66e835904fe3d5c02e80350c4a04ac0408e7d28a203d2040c0bb069e0f3c0478cdd06b201c413f8f5700ba00d4312812b021202043f486c703a603d69fd8f9c817700d41e7808f19ba05540a980290256001414b94071f0a02ec07a8f9103363cbc2fd810900f214f42a5931b138a0814132933f1db2135c97f42658a8a152c3b9850c81eb3d5c1a78355099e467c7d283171e060bd452b40bb8bfa101c2058f8d1f221bd42218f4e811f00d40068005009a01240478f850176102c7c494431a7a3e4205dc08f006a33340478f89001a0014015803502563d5c05d8f9d28a6036c75640bb8c4a003407a8004811f0034002804b0092013401a812b06b20d3c04780bb0c4e0fcc1fe8441050a07ac0fc8fc91dc63cec1328fac88830034213c0db00090ff60068005009a28c418186f5088628bc057869487e7) (q (ReplayFast.packedGroup 6 0x314e1c189f098a30d9c1b28c52989f1a0c1814c498ce2516a52bc6290ed128be0d6824a90771af435d883a945b1d5c0a287a4944b1a6c9c84a1f8e6211fa50dc735036a0b7a50cc6850495074e41786b103a5285634194cc94274ab40914a11813205824f8c6810f4d27be32686f893d7085c1d986b90432201431892bc93bb14d4a5f49d98f2a086c1af49c58c9a06b41034261867a098417c49b982a60a949514997a9ee264e41f881091f301cc0f548f189220c72471c353068a0d6441148cb985204a45b148bb86a60d1416d489b854e1c4a441c2db05ba013c0e0486d96122c342f34839907221b42f34881854e1c9c99c486d8f922c22430c755266d212e1528028908f1f2468f483b86fe4a8c95a82a70bcd20e63e48b0c904b388c1ce94da8ecb1ae437f46af8eca1aba402c281100a0a12411d2b521ae0d7a403c393071e324a402c06f03d91ffe094816e849f093c17042cd86fe0b323fdc1bb04951fbe94b83be8fdb01341fa47d9803e050a112d045044a20ba166c249059a0d7a3eac11702cd1ce635e85e68d5f1d842f346ad8d721be2346c1290b1605ca336c5e70c860794187424f86a6093a321c7510eb6179a2fac1ad041d17ce10b82488be31acc35b85e6847f15e411f45c7873251a2093c061024d16f630c8c488b6f0dc4a8842c986d60b2205cc60b01710ff62ba83fc877715fc1dd454f8bda502202cc5f900b113de236950488ab105422a44ed80765262268c05d2905133e03093d8892f0f2c24b44b186e2110a181c38306050b9e1ba82e6895f102c9f044a9807a201a241c373299d04b6304812c815f182c057448180a64cca23fc57b29f9116e029913688af0ea46f693e30f6911161d986bd03b64af2221c5652a2911062b2905f2a2910e60eb9384885b1d443ad9512884b16541d787b4884715ac24285b281730fb42bc80b887fb045c39b84d88227193408943f38d7220ba1f0c4ed02e50eee28b92aa86ab0eac917431d8832157429943038e621e8a173c56702c10b0e1a68341056f1a1412642978e820bf2132c68d0f4d08661d986b90f6507e62c787b50f620e3434d890f02e907a63a993fc83a70ed42ce882f0f6a1ad49fe411381660e140d68331255e083c1a9808701120b640898218832f0ed4423416d871e0a2c10983bf067e05ae1738268825b012c12281c4822310e42228550821307c498640f58c0a0b4a064c6510d5902ee02e9334815f0144865409b80ce03e40a14059858a06aa024c00d25f100d635f8755120100be03680d6801704ac1ac834f005e00d404d800b1c8a395c02c8e35015e394c05d8e4f0c4a501c72584030092390413f82591afa117c9fd8e62809300d4017809b1cae02bc72980bb001604ac72794071c96100c1e78cdd084a012471f8e392756065c72440bb813600bc7278035005e026c72b80af1ca6396c2078e450dd6016471a800b0256053c0aa83cf0176337472082590c864cec72588330892212c05e8223052902ee72b8e531cb6103c722800b001a0134725864325ea3902057c09b01e9016601780590137026c0328c4e813700d402a806b1fe2026c02a806900d603ac01a812b015e50147f580570256103c75b8e871ec63fd40468109024e3ffa057cff11fd6100c7e4409b80aa021c5ba4035813600d40358054815302dc347409b805e39140058035079e04ac0a9814f02aa02a472d80af1c7e066c0258425198a09140ff80bd0052390404d8e490886015c7318e530db618741f040af805e002c06d802f025600d40548e5b0192394c8cf8e3b1c8a002c1e78359069e0d5471a80af0136398c142845f04ba4c1495880771cd60c5c0e98e40815f467c71d805f02565014725803f0bf60f3c11180af26a633744118e410d8e4f641fc861f1cc639ac08884ce815300bc005812b280a02a407484d0815300bc0058035025602a472d80db025a38d400580e91ca639141e7835902a60d3c0aa8cdd1c8209fc12c8a1500520444731845f1af902a6017812b001603a472994051c96391401a83cf0dd602a466e8e4101b6190c71a40a98bde003405488d1287618f4731861721a613e47354035806a02ea054d30b259a17bc0a7802b0092012c1f28e39084638fa01ac05501d622ec01a812b06b20d1c1a7835502a201a4032827f1f123d8c7f58eb726760964375883302d6212c3ec82950c0e4eec9ac9405044602a426581c1038a07f416e416b810e264a01ac0351fe903d601780c981d2002a02cc0db001500d609585fd005e0d1c2a2834f06aa00d402c862711b2193c517877703f607e43b882db1c8a399c71f8e490f6a0f1415f83bd1b36367c3dd8d9c80b300d409585fd00b21884084809b0c9e0014122877d010303941024059806a04ac1ac8545069e0d542a582811f12016405d806500ce54d40438d5d0c461df43dc830f0a26020205dc02f1c9d023e01f85fb26a5016601780588103054463e8cdb19a627646634035805e00d402cc059000901e60a98155137226ec0144035805e00d402cc0e51c9d00d609586ef069e1514976802f00160194034816d2a6a0d3c034835900ca09fc033808719b61dc43be8151069e0d6413f8c7d068e0d5418683c50bea331c29289d919a500be095815302aa01e401a808f00b205ac017819d01021bd418183cd280a00a403780ec8103) (ReplayFast.packedGroup 6 0x2abc28b8aaa95d7146c28e8aea9963160c2c2857f19611fb631985e6889311243f646118e6a1842127c24f07dd18460dd86109f7b3e748434f739ee613727dcc34b06820b6a07ec0fd02353e860cd8fa09f6b15ec3d4450587021412152c49d05493eb624e81469f530a9ca074fa5881a48f27cecf9d24b93e860cf82489f3b10349194f998aae15546e74f95887a113a7c8c04d08a13e2632f800a9f0b17fc30182da9f032fa428b8bea9efb309428b8c2c98df156c2ab855518dd093e029824e9ea7173c7a94f778af2112a7b1c19b1ec53dce28082de9e7f02c401442a5854a3cfa7b7c5590ab6312a7b5c609233931ce2ac855b0aae31ca7b3c8a1096931e62ac855b0aaa31e27b1c19d04093d7e30383ec8fdb181c3f6485d806621727abcc7b18fd1d861d7876112193d3e96f81729e9b0bb48cc424f86fe0134028824e9bab15642ab8dd490974ad4425835e9e93097412c91d09e8f099c9044f45871e0be263ec28b16d931ee63e828b18f51f662bf84e8802f005c3ec4f3d9c963cee9b3868c82df0e740a6816e9c771c9471d4d79876a35e26a2c5731a8908e60508665047212c2221c0a10cca110a163c14b021e0b1c7254f3787864512183c151060e05fa77ac47f298a5332394c6050d2506f624094d9037a113a12fc5730e521e920b7d29510aa20240b7825f05ed210634f8591029a0a6c1cd878d051a3b8c109890b103221043d78ef504d53cbe14d8ee29197232c5ed43fb8656075c1fd835499db183439f465b8c120712183c30706bd0aa600f82a90cb5338e6768ce3063633da50dc331143535f61da814f0f220e246be470f876a32041438142860f0c1c3874873871e21ca793c6891e471cb43d14f1f857e0af488c4d7982a21e4495a8d788e1f03fc38782ae987f0a6c17dc39905f50ace0a5814d187d08d62b984d482c7052c159823502c53c6e0b39493048d3c6634d8d9d8736367278ac7151c7d3c463ae813e9e1b0df4754c3a31d513c0e14d8e3e9dff0df46fb4ef786c60b2a77ac2f502e53b361548ecc9de7066495381ce9ddf1d3c3ac94c09ddb095417b470d8c5e1c32774c8191dc7084c1b587d69dc30dbc3ce4ed98b9618246a54ed18bae4f1a766c32b087110de1c384368fdf0c6c3f74847908e33da765c32b061d21ce18d88729c7f0db471f8e4a9d8f025420f4a13876a1e440a892b514264b3a751c7551d45284e33b8a12887715c42a8843b09b93b1604c82469d830a6c4094ebf87523a4a729c36d1c964b0c72947118e2212841574ebb8d0638e43d1490d85560c3a17ec39b121a0bf23e9c7870fa61e22710c3b10bb6178435f8e209d6f1e4c156835e9b3b16246ce4eb387ae12fa758c80d1c9509961c382649a0334043354ead833606741034e299c522c3a754c329078937de2b98df69d4f1c543d14e3f821e38fa751c52327813a8634087a09d3f07a4746c5771d190cf6103833d04193a6e10881c704fd3a5e1d28e9386660f12747c37d0f493a363438e898e5a1e82743c5770f4e1e9433a868722c93a0e1d1832707893a0631285e69cfb0d0c1884d458e5e1e824c9c0bf10cb0eb46a24235857a0ad4432823485670dac1594443a9a2264c2214e779cee0d5273dc3a30eae4a4273bc353087139c6a7d8788858f202c407880910a20b1a159c80b1022202441f82b2867b0114a7d42b3867a0acc11a4e6f8e2a1e02182c30504fd39ae154835e9ccf0924731c04b1cbf180c0e14e5b855609c639290d084db09c419c826c90e721cc43c4e53821e538a399c7330e4a1ce2439c873077d392e1b68561021e057a724c04302311a361cc868c9c8b014c9aa42fb8252162c17d94b302e53906428881a9c7f4b0c1654e3b8e66179a667c56706ea333c1734e39849a092402594448e430f4c1e684d48e3b4d9c25845b98e4216e438e423786ca08da39cc6bb0e7138d631686be84770d9411d4e3185ba013c16d4e2f91061e8a65cc591074205ca39ec3830e7a15cc3d44b0d874232e256ecb19161a1a7456e4e2d808e113a715c6030bfe0b7a714ca8d0f7e2c52710c19f033a0a026fcd1df22de08cc8564daf83b60a0a6cec7450f5d04d62ea8690825f04d409780289b370ddc9794d85850a09fc6c1c62d03d936061c194c69afb4ad42bd814f299a284c32a882e9af315dc3d38675142535863df8c348fab0eb43ea4d5d875e535a6adc075028535461098d3c9a9f158c330879c867f207c19f488385b618244414d4d92221eba6a5c207041e01a49724d498086046a0e5c993047507260e581c92985351e2cd817e9a8b166c09c817e9a7b1a844124d378c9a1c0269ac993046905ae40c881d0fae210c0b54ccf902a333a698c3a9078934be35a87b298931ac462442e985d2202211cc811107e08e2696c49107c3162c1f04d0191ba234a509c78f208a20bc2ce8629142533fe341945707890b363c7837f059a092429e82d10f51337e1fa9467009a091a66ec5d90bbe1afa66dc015004e046a661ccc30f011cee1bf873b0d121e8a66cc6830df1335e1ba92a099a7127c3a787271135334619683c4999f24143ce4ccd90aa202a665c0670285330e3a087ae997b01a40f64cbb841e081c034937a996b01a48c3483b876620ea640c75720891f563ae8139062114162ba87d483cf539428281e700e6143a62cd3750e3d)))) (q (q (ReplayFast.packedGroup 6 0x388c355881f1a990c161a983048643122434286fc8353031c6a841658f2220ea073c3830ada531a053c3a90f6901ee1bf92a313b21b0a01bc0370456029c01f87f90b6a20ac9df403f899e029c3fb8832806b017403f40318642188c32580310ee21dac3b986030bfa18040b28cc119ca1f7c0d4885f2616039c43f875d197a1d54200888519c2192c0b28cc100621dc43b587730c0617f43008ce50fbe06a442f930b01ce21fc3ae8755110a0c843118cbd080219242e68c4b007e1b6403d8035245901ee176916900f6474a190c6230c9600c43b8876b0ee6180c2fe860102ca330467287df0352217c98580e710fe1d7465e8755080219242e688dd0d9d039e19086e10dc6339c47580e723cd0c8691b9223232601ec93441a98bfa180c3b9876b104e06a4911919324d247dc1de82bf064106a641387df00623394660864b0c0217f430187730ed61dc437086e319ce23ac8f3917123de1e6415f80e70b7220a2073d1710352039a475d17311d647ea670d21722aa0bb48e046cf8d9e1b8c01a91ec9897312c8a8916100f644e2625c6e31896339a46ec6cf0dc6339c44288dd05da312e8a6913311d71e6462548dd806a46ea442cceb0f8633c201fcce722ee48448a591b9007e3d32413c623289200c23efc03123361dc42fe8cc1110a497a03dc03f28bd00c666086010bfa1dc403d8031248a1b8c8f440318ee2188c3b985cd0c9217f4660807b104e192c301876b0fbe46a484c927f0062497c200915d23320b94176941b239d1f7e3b88cc100f61f7c37190728fbf1dc431187730b9a19242fe8cc100f6209c32586030ed61f7c442c6e323e51f7e0198401006a1f7c367915f2506466417282ed28364742413d2270d9e48a401a921e80f7339466081650c9618042fe86490c0617342f487730ed6188c44288dd00f623ac6708ce91896209c01a907499d34174367803520c9338684786cf006a4292625c03f09560afc625945e91d7188c3b587730bd2173430186490c02192c0b28cc119ca17f444288dd00f61b8c83645b991d616e428c832119c21f0c3aa8ce9060634a2670cce10606346a03dc40b19de33cc03d86cf242a00d490c4cf3a4721b3c01a924e99df46043678035231501ee01882bf0356466441582e5276201ec37191e480f7506c677805d00f533be36780352385237646e840b246e485c8c4924b080200c48aa919905ca0bb4a0d91c091bb41dc8509063210612ac15f803f0b724dd40d5488599de221483b87bb0f9233f48458757080233aca0d905b05da41a2442c40b11ba462492587c9006222141909317035533be677840b0f761f243cc8cfd24721d549cc4cef8f761f243cc8cfd0eaa24048474ce7a0d6466c8ec40e781ce42ba672c1650c9633cc6728cc10c9617f43b58d070f4215b43e68d0299cb33040b2864b0f9233ca442c885057e1e648c44cc18c92192c5c048dda43622163cc9216904f41dc36790788fbf46a436791aa8f37151c29c84d48ca7164ca5143db8ad2469c26a43bb981a2e6c0508b4685d3308c618851d17fd069e2b884d482cb192c30085fd0c92180c3b9876b0ee20594660901b0c96059417481a685d702dc12542e98f8e2dfa114c3a90451069e3b8876b0ee6180c32485fd0c02192c0b28cc10bd2347c3ef8d150ee21dac2fe860102ca192432587730c0633046828d0b19ce0f6c21087410f7a349c1d487570eaa33bc68c81a70e363394114c3770789069e248857f0ab21e2c2fe86030bd249fc81591ad24561e6c0d3882711ba0bac25c889f10d20ba432982290cd50bae08282bd1c563392174c8a907760bac17441a78922069c0d5808f09720a6c114889f1152202417583ba8fbf341468f8d0b19ce10842518d0d24fe46b401f83e7110a1f7c047822d241534363cc91a9244e00fca2f92c707cd342e28e851b1a2a404c68c4cc1832634346828d1f1982146c68c87550f7a349a660cd0d1a16339c68283d91a3e1ef469383a91a1e19a466083790789343e1dc927f2352489ca2f82bf2715343668586610f761f1c6818d2308f21d54246890124a9342e68687c71a15339e9238799248905963b585fd0c96180432486030ee61dc40b28193201e34946838d2119ce146c68d87550f8234a2673d00f1a1e341c692848d08f2000c9379273247a489433282bf07ae023c625d3750b710596325876b0bfa403c68386491a4a180430187730ee2407c690847d202a339c68b857109b6135408285470932114c68d80990afe05946258f6f02ba225644a85a699cf403c6838d21202a349423e818d1896344c2c085550b4e230c4068e4b19ce408e1bb8fb90789407e2fe86010ee2406e243856b279a16ca80ac51b0a3a346c68b90138ae25172807c37d0f45186e30d9324a01715a42909298a00f335c9b38172a0071a046a24e9f9a8a411433a8e9e9fff0df44f84ffb87661eca7fac62527313f9e33a945a9fbf031c4874d3d818e34f2793c36d02bd271603788de90d747d420691e4908b0cc44e247ff870e3c9a02cc3990ffd00ee01d805886b30d64005865f068e09320b6c84502d9214e2af885287370e6c43548978742225a220c37108813f6e5f1851d17d13f5e1cd8d649d6f054c75b4fd38eba14227a4d07f080a425a7a3cf4721c243d412d90e69e8f3d247a391b69f9f0d041884fc995d6) (q (ReplayFast.packedGroup 6 0x7369db93f282b3189410641219f5e1e543c9819b079e04847dd86031d01048601c8637041903be7b48f611a563dd2070cff31faa40a4315887e81b313e43b440cb8bd6354a03ecff31f9a102c728403983e607f406c81cd00fa00e494380cb06ae0d44186804506b61e4c2a187910a92142c30e87690c1e0fc431482811f5e3e2c7b28f1320023fcc17686d704b6103c6b78d6b1fde121428d8d6c81970c24070883b01dd00e603e81cd01b207f40f98201007220ec06580e101df3ebc7c58f651e263f341ff85ef2895038621e93bb09963ebc7b28f13200a4f4477340cb907618747f9843d1f5e3d94789900909ca13fc77384d30f0900e603e85430a92048403e81cd01b207f40f980eb00d60f3c022879506b615341a8879106ae15240cd80e501be09fc04b802901de040c065803919ce038201cc3c7080a3c5c7b48fb31d163af403183ff033200e4046815881c33d847428fd11d6a3f8404681268197183c431407d80fa3d0406580d900fa10041e781cd03fa07cc10087950f26066c3c2860d0bce184c31585070a2210247c990290dae0382288c35b06a20a041ab830f1fd23d847d58f871fc20bbc36b825b1add141e36580e10812103c0758fd081c33db47c98fb7205a40a47ea82ef04b617bc9db81ce81970d5c1a881f303fa01f4200830f06b61e4443f862b050203847b68f931f6e40b481482ef04b6032a070c1f300fa21fc31580d9008a183c1f8851103fa10040e68201081e03ac1ad835105020d5c187901d1f1e3da47d9901705de1b5c12d8d6f232e4c740e2407d839a03640fe81f30a0e0384442843d09fa132c03e40e186a20d5c070830f0136141c03e888581d621de7f784051f9901f6022835b06920d5c30783f127760b740e2949b016e093403e834906ae0b741a8830f1f5e3e2c7b290091dce40147f782ef05821bac6c745079fe6103c0758fee81c3038430e850710fd18767f984091f99141e022835b069214ec2a485cb1fe61024207875b1f9a3fbc04d843d00fa51ec26c824d0e6e0712070c35b06a23ebc7c58f6501c218a4140900104b63e2c7d7834906a20d5c3b6875b078a401404d83bd1dce0b7428340e190fe3f342028fef0dd20ef407093891d71073610081cd1ff1141e1608d5e839b08047cb81f31ee207f428381cd01be3dc47dd8f1d05da0d5c1a8830d06b609fc42f80eb0c39217e3ca879119cd141e10081f31ee207f47dd879506b60d443c88357080240ec18782ef0a0e037c13f80eb19ce18768088ec3206a147e22f8d688a0f08047cb81f31ee2073612d8259206a227476140d983fa07cc100835106ae0364363851f1f763dc47cb88851e3a3fe40e6830920760c3c42f88ec839b147c10080d90d8e07f47dd81f31ee23e5c4428f1d0f261e4430e8ec304b2018426781cd26ee184c17285072075187610081f303fa147c7cb8877079e03643638fbb1ee21e541ad854d06ba150c1a8853b03362274140903501d6187412d81cf115a0bbc386903a915b40d47ec90211f2e14ec2a486090c1a40c481c84d509561b4437d8d88910b1e543c8806326620bb41fc8613039a23ac81a451f81b21b1c0fe81f30f2a1e446708ce50a3e186499d88ad110a3c2c752806511aa3ca4789862f05c523562a185490e820bbc28681cf1e26096c8698f24915b4cec30c88ad1e163a9446a8f2905de073c789825b113a3c9246ac3091e2522b630c87950f2222160319331277207441fc8fbf1f8e094c46e451f83e63d9467281f31e0207f47ae835706a20c3406c8ce12912235445693f706b6147c317862b1efe0a047bc82f11ace0974677451f99e201ac1e787950f26066c43f85e71ec218347bd851f1efe0bc438288848a3f1e4c3c887690612147a678c3cf0f2a1e4c3c8819b0c26185c43f85e71efe3d84306876906123dec28fc4e11eda12ac28f4ce98c5e141e283876899cb339420081f303fa036467086c719e2037c6744cf183e63d92677c0df1d5533960f981fd01b233843638ce501be3d94674d33b1d71339e31586c899cb08040fe944f0f0d3386363835106ae3d647c1861919c20c3c7d382ef26ee073c0308f8b1d5e1e4444e8dc51f3e1aac6e14ce18d8e3e0c1ff8f0708023e2a06cc1f30402233c06c8f971eb21864320863f279217bc7cd8f8710fe01f47c78cc18daa312e7c5862b1f3d0366467887b0402522406c8ff893b31e543c9819b10fe179c7ec860d095240e246ec6290d9121fe3ca879303360f3430785e681b308040f98f7103fa1e541ad854d06ba150c1a8853b0a92066c1e788771fb221fc81d870d0612183481084d5207212ac9ab80391d22036413f8ec304b235fa43fc20103e607f443b8fd9078e0f3c7b88fbb0f2a1e4c1a8879106ae066c3a0861f05de0c3c42f85e70bd21824306903120721c1443f903511ba23ae12986c891bb3dc4177861f00d6073c41a88b7110b51cc3a5487f84b61944779485f9ee20bbc1ad83510c56217a43bc3cf1ee23eec3ca835b0a9a1e4c1ae854306a214ec1ab819b0c1e1c342f3903b061e18ac177885f850240d412d8d66907718647b248338c821b2c36248298bde17b47f2408f90ee023a413c60b20151fe6447881509611fde19792f28fbf188431682088d9f186431f45cd8ae2461426e416f87260d8c14d83bf02de21ba2dcc591073e) (ReplayFast.packedGroup 6 0x3e6ca1987950f221b2c36686bf1f3d00ce0cd800101c2182431980c90f2a1e440e8800103ea03240cd80e10c1218340db8633039e06c42f480330f1e40c478e805b00fe1fac96683e30842042a0e7c7950f2223b40e781d1a8661b2c36f86d70d7e40fa0e7c0332072408426f9356836f06dc064800103ea066c7e68fd91f0e03843048fdd0dbe50ca0dbc0c9000207d43ca879303360f34307936f01c240047fc8fe31f15042e6008bf50cd22e3a070c7950f260f3c3f640c9800200e49e18e50806b13f401a40a3800207c41a48357087a132426582dd07c900d63c987910c620c2c3b44001800206dc01c8e43006a3d840518f591eca10340708f6d0ef63dec3ba8f7f0a9e234446b92cd276216f425180c881c30f3c20687950a9a0d742a1853b033603847bf870d0c1218347ba8f7b0dbe435425740e1881a17bc01987930f1e185ca0488c711a23b5c96682cf0b7a4d5c2518ced1ef5032601984a91dae013c167811f01f2412c78040358072000472180a31eb206dc1ad83490c1e3d9401a8f691a5651ec30f4035882621fc3158fe31ef1000601a80391ca200d401c81b701c2233c36386190f2a1e4c0cd83cf05a210fc72c80010c56217c43f85e704a6393430681d125fa12ac7344001807206dc30c80351c8e038446786c7039e0b943c987911cca0fe40318e3d000233a47364001806a00e473280a31c8e038446786c707f2000412d81b70dae0d6c1a88281087e0b44470861903fe1e443a087ad0efe03246c6810b1cc21bfc6958e4c887f00d401c80a31c8e06dc07088cf0d8e4cec71b8619039e0b943ba8e6d277238f427d940285a300d401c80a31c8e06dc07088cf0d8e4cec71b80710662227473283f900c638f416893071cb10b461ad83490812103c7268e550c1e51ec256845a839f073c129825b1ca2217c73240e1806a00e40708e4d0c1e391c0db86190f2a1e3c16893c90c82398436586eb0d1e10fc72a42d1806a00e40708e4d0146391c0db861905a218ec2f585ed1cc239a4695877b1caa103c72c42d18dd61b7c72a8d2b1cc1038601c80351c8e06dc30c85ef0c76394436b82451cc900d601a86c7119e20dc9d88831259a06dc30c80a309a613d416883d509a2115427f900d01c2104c99744d190fe13442f680831f46104c44c44f589ea0b4616885111f0e3e4c2578fa28a2320a430c86cf0c76105420686d701c10b463c9878f05a2183439f84a30b7a14447c345bd8bde10349f745119faa13fe20a88f689eb11a427a85eb010611543748641082a34ac81244f58c3213d4a23845489eb34ac307835b069214ec2a4843d28f6136412684fe89a700d436388cf106e4ec40db861901461dec269887f09ea134419883e489eb01742f585ed0106410c20984f5280a3a72268c4d1082618f43758cc089a33e3c7f7862b09a2405a269c0a30ef600d436388cf036e186441484d3081a18fa269c8291f0e3f341228fe109a31b5c31d403580ba06dc05180350826103419884d081773e3c99d83f9017513462688f8707ca3e3a268d33b07f202ec1f28fcd048a3f821f2c05308b502ee80b8fef113a3af2029c05306b60d2430e40838bd617b48218d2b203100d60db80a3006a02ec019810a806b06dc04184d111ae4ec401a80bb80ba06dc04183e507f202ec1298fe110be3f32268c8290d9d0f9630c805d1f0e17bc9bf863e821717bc3c9878f05a2183439f84a307ca4b043674083836e21fc041810b1f1618ac9918f9e88ab183c3c9878f05a21cfc26984c91db611547c9410b90fe312c2688eaf11ae4ec402e807f005a036c73f408380ba06dc1fc85110106042c80b4083836e02ec12980830f224ec446b88328a2306dc99d805d07f2144446b93b109ea16f405d825301460d6c1a487910d8a1bc4a40861f849a0cc422d45bd9d92037474c451180ba0fe443f8053036e028c0ff85bd0a2218a4949903e8a2316f402e83f910fe187c31585108c3f34ac81f45bd8dbe16f2288c87f0176094c3c888330c6900d6019803489ff0b3c22d42458f2a0d6c1a887910c56227413f86c8836f028c0ff8f710072397419884ff1e3a06dc28882451fb11876a4092930499144672e805d08163fe481087750ef640ec81c82f50c3e1c142818835116e1d2c3a484e10f5a459c81a41b7866207fc01c8e5d00ba3e5c3ca8793033609147ec803300fe1fac3f492cd0d8e0fe481a8ff9079e18ac2f385e927de128ca2189d9036e006408f8ef0848b091422d44ff81460cac19881ff1ee200e472e8f9709fe3f640198ff90a22187401a83cf0072397402e87950f26066c3f587e9259a1b1c1fc90350c56179c4ec85e9036e3bc49f780f927291876205902109f623b46ad85cb00220712288c039014607fc72e8ff9079e3dc402e8f970f2a1e4c0cd82230362179c315851089ff13fc22d4511a06a141e36c827c89ff3dc4122cff90243088c43f805d1f2e18ac81a81211d22091481883ff8da209f2090c87f0c5640d4111805d1f2e0d6c1a48099049a09f469586db2021028e01c820d0c8e066c3018309024200e43ca879306a21e3c3c8835710fe179c7b280a300fa1dc4187900905de0ffa051c0a31f150ffe53983ff14ed028e1a48351078a028a1ffc64d0f7629b2184c7950f260f3c74041fd8f2a15341ae85430a763fa47e683cf0e19))) (q (ReplayFast.packedGroup 6 0x1a3c1f1908a839f17441e7908f03ea177c1e683d307ce073426a85350ae6073c347908b0f322c7c58987c116550f9e1ae84ab12c10f965758afd0a322bba1f1cac316021984582435d879a0f3c83d4357952a2a2c3e08aa106a316640e74309a0f60b462049088856f0f3c1e68a311c9d07d615b8121079a0f3c03e82d11c9e07d2168c2b702420f341e7807d146207d215bc3cd079e01f415b82cf03eb0f441e981f4859f0f3c84383cf079a0b3c2039232859f0f3c92842b7879e0f345188e5685130f3c1e98fd284fb15aca8341f58b5e16ac2a8412182420f3c1e681f4848b039406f90b9006e43ba0fec40d210907d683d81f188064212090c40b024107561bc8ebe83a30ddc3fb41cf879e0f4c0d741cd8ae21c820dfc88d085d06de2d681b18f2216549564121879e0f342089230822b165421140f389660f9a077c6550cae0a12070c5cb0baa1a4a06cc0692855032e435906e819311240578166814b17e41158803277d028e23d84751be9025e96794cd0ada0652041c56d1d1d01fe02e83fe8057117c75c4001805600043c787911a0e34243de87bf1e8500e69c9803880a74b242d3403999fa33dc3de8cfa8067013ca35402b807200ac280803300a60004301807d0ee240243ca87930f1e1e440cd8e511f9a101c7f7803f20021eb403f86270bce1ddc02d8b2b200a1e647fe407f807200ac280803300a60004301807d0ee240247288fcd080e3fbc01f90010f5a3d94800835b06a21e4414094111f1500fe310887c8057014c01c8033010610f403e87710a86152404b85b10a52144c27087770efa402401593d500fe23647b28e511f5e23bc802402b80a600e40198083087a01f404b83490efa0004301877708421e543c9835703360b7472f81bf1cc60054015822300fe179c46c86130c42038c7b2803f00ba029201fce331c8e00fc71b40978002153429d8096810700042a6853b0146020c04bc44d198a112a041c08300a600040278603038202dc019808300a600040278e5f022a180c0e0822306b615340cd807f0c9e23642ec86211eca038c04b802900ae029680085071f15028e0418053000251bca49887f2852188c3c1407f8002153429d807f0902113437a84528107014c01c8033000214ec2a480831c8a03cc03e4083869214ec1ab85490e6e13643be82dc80ff0d6c1a482b680a7014c0198ff880ef4d747f74053806600e49ae8e511fde10340298fcc80730364032803301d6019c034801d0f2a0d6c3c9835106ae066c13f8077007221dc7f78eb91eca3c4c7c58ff904b2180c3b885e7062e402431082f50a3e400203bc0eb01b200cc00084810a020d441ad806500d209fc1a4879129361b147f78eb91eca3e2c800845f0db609646c3405b8dea193a01ccfcd1fe6100c7f74033806601fc00080a2806700cc02d80391fb2016c0cd860f01c23dc40008121090100e60198413082a020c1e780010f2a15341ae85430a76066c01c84810c1e391443f8501087a088c070870d0562184c3158421094601dc052902920a2132482687050e3e239c36393b91e823c92052c87f0c264b2c02e850108420004240822311a2233c46d86c7014a02ee32886cd0cd5029605d8543079e066c29d87950a9a0d74307870d1a56029481293b91e823c8203bc0ef1ef219443668d01019500e60008fd501923f9401c8f61283601dc97482e52886138427c8fe11fd218540d8870521b500e60e3861900ba09147f081b1119e1b1c28182e51e8200e478782f51fd106c631d86d71f0d03261e787950f26066c306877b01c2179c0fe8fab1ec2091430981cd0da63f82041c033079e00043ca854d06ba0d242a183510a760d5c0cd85e90bd6038438680ef01063f5441481fd0ef60c3c7d583c51f0e0bbc1de8cea81070004722843d0e6e020a03fc03300b6000472e8e4d1c8a10f403f85ed0e6e39a203fc19b00663934307887f0c5639942a183cf0a761e542a6835d0e1a39b402d8e5d00fe014c72a407f887a128c43f861300023914158840f0daa39642648e690e0a1c7c474952280a70004029848080670f3c3ca835b0a9a1e4c1ae854306a214ec3c8835703360f1c01985ef081a0324070870d0bce184c315807f00ae01d4038806b07ee38f418b82891c6e390c7368e6505ea099c0cc8d6b1ad235cc0ea86a30e864a9a03fc033081a066c06480e10812036472187930f2a0f3c2f3862b0a8614ec2a6835d0e1a39b472c800106a20d5c7a08e3d062e0bd47328e4306b60d44140807f1c8d036600093d280c31b5c030827c819300cc204840d0c1a18242e585ef078e0d441ab82e32872015c03a807700d638f47218e591cc239a471b8619048a39943288267019239b43ba830d007103260cc870505ea1724a1f81d48067000402d80331cba028e03593d280b7066c30183088067102c000835b06a24084019877520763d0478e805b28363dc417a8245206a3e5c140807f84b6331a02dc77506a20d5c9e1831680673d047dd800106a20d5c78e80331ee20c34176800116e100e63c987910c5e0362019d41b273e4ba2000c001278600cc00081f5007239447fc8413082a10347f78ff301463f32019c0c9286e016c019800103ea19047fc405b806600047c581f51ff21e543c886cb0dae38d480040338336000407086090c6603240fa80331f2e) (q (ReplayFast.packedGroup 6 0x15f429a855708da17ec2d384550f962ad46fb8fc88bf7009c00a88c311121f2c4bd8a1f1bee533408f865f02ce026427b44af876612ba1f1c94707c603ac2fd89288c6f1a6c2304635876a0a1a1f1c947030e009c00e83a9050e04fc2f989290bb219341f183330dfe1ae46a5461f8fc623142d3461d8b3e14a230cc5590aae2a6c2888a7e8c2b1834711461387ae48c2307c5810b0a269a306d2df0b4d17ee199864d07c6083a2f9c3af06521d5c73e8ea88bdf15c426e45e986ee178e1d485bc8b6b16d455e8471154517261bb85bd865e0f122dac47708da2a9a2d7ce230832031c236890e8adf156c2ab898c8a9f3c1419f454d8d0253322a2c8bf023213722a1c3870d061e8a29dc387293d147e6fb811e8a23122411ac5770469142e7258507914e12e227fc287076a13fa1aec35d244113fe1e78027003a0f4c3b385990eaa04f428944fd851613ee10984f9818e209227ac3d1079a15e424480b50899137e23794c889a702d428244d18d065382257c6b9050912ae34185f289530f941a583c4891b0ea4143443f8af202d40b3440d8af603a41fcc38902cd0fde191913487cf15dc6c043e58e620e0c16e435da0ea103490a43578f1e053c2bd92ac86a30cc40d682de8613262455180a113d105c605f8170859f1d0428742938cd216da122c815063908d61e883cd29e9080610081c2836715140d985b28407053c2b781b083eb00dc4a641cd8ada11720a3c147159a19a44ff41478cc2198c4f641218b26142a03ed1f722e608cc858405d8f7a2a6a01fc3a51f8500de0e6807d079e00dc11a84090806494a01bc1f500fa00fc01b84030242080402e85fb079e47c40fd91c501be03948768147216d00de0908203079a0f3c01f91e503f646fc100805d2462037c07290eb216a1ff4235803684070f341e7803f23ca07ec8df820100ba07d42da83cf079a037c07290eb216a051e12c822b028e4efa0fac1cd00fa00fc1e781f50812100c9298121040648741de91f083eb01f401f8121046a0f3c1e68203061207d211ac3cf079a48d4207923083eb0f3c1e69214811f29fc1eb8a8680fb00fc1e78121011e471c0fd925d079a01f4919408f879e0f34919808f231e00fc0e6925123e60394122842921710736075803e828f2394149408f879e0f349198121007e08040474121807e007400a808a811f497403ec40501d6494202ec3cf079a4634001405b91b6212201fc5d90ba20f3c1e68121039a0a2411a8147007e016c167807d06a217641e7801d24be017411681ed03d626dc1d58217050a0374125407d82420f341e781cd051217442ec8147059e016c01f8235146207d403e801d002a070c0e092a506060dfc8e3926104b6274c4e789bb0f961fdc4e0405d879e0f3491991c724be498402e822d011e0fe20a3c3cd079e0734144864d028d0d4611a83cf231d0b3e11a83cf23e5051e167814705cb26043e08972856f29444c7810f1e4d051e2ec81210bbe10fc4a08351056e009c00e82e5030e051c1f289670252249215bc3cf079a0adc16781cd146204840fa807d12e61f343e383e706ae2a6c1a8848d06ba12a42ce83f7255912a6013801d028e268409483e4891b177c2ec85d1002a1d5c9938145091a1b0c6c0826503ae0714102443f8eae4c9c36180e307f50ade1678333056e0f9c54a87c516490f9e3e6843e86bb29543e68a6c856f0f3c1e681cd05120ccc3bc8773059e41141ae847f056d0f9611a83cf22b10d760fa8194859f07d44b64235846a07d44b6851b0a3a0b3c4b989611dfe12aa167c51b059e0d5c58087c506a22c92184c3bd23c90b3e3e6851b06ad08d611a83cf079a073414481f50c9a274c4e787bd0a36275c1a889ca846b0f341e781cd051207d411a864d139214744e742899f3a10542059234839b0f9c1678235079e073409081f50ba200541e983e506121bd432682890606070c3bc876b20ba41d42848535259e53841c3908b20de08b465b4309879e0f34184428983ea0b3c11a83e5039a04841e783d30dea193418187a1201e14d428482890ee641d4671851d139108d63978234859f073409081f5079e0b3c1ae8b1906a2421c1e783cd09521bcc18444a995fa0f3c013801d105e4e444d78a67028e04a482c435d83ea0b3c58981cd02420f9c1e783cd20f6102484486f50de6422c84687990f5a423c3b59090859f0b3c1ae84a9095b1ef44eb44a986a20f9c22ac51b12cd0d764e982cf839a0f9c28d864d056e1e1c167897a865b0de497942cf8c9a1f2c3de835d041e0f8c4c04229865a08a2090c121059d0f8e2e8801503aa3afc1bb81c486bb2a843aa8a8a856f0ccc4bd87cb128d07361e781cd210d073e0e787c10f7a2c7a0e7cb250f8e2caa0e6c1cd03ea0f341e7807d0bbe17641e883d3056e073c1ae872f0aee0f942a8859907c61afc28e8add21190d761e781cd06ba1024844876b03ea1154254897309571f043e38b2b06a22c12254c5df0bb217441e785e307a621b457e8b130a121eec2cc8b1888ab146c4b641cf88aa04820e6c1f50bbe17642e883cf0bc6073c27083e70a360f9443681cd046a2b1c3478b130cc2422a22ac1f5091908d61e683d3046910fe3e08aa087ef15dc24641cf839e0f9e1e7908687c72bcc57787c115f1073e0fa85df0ba20f3c1e683d3039e0f940e684d50ae6) (ReplayFast.packedGroup 6 0x48a1e6c0150bcd00a600a8028868f16643aa87b0840301141004315808e0fba184c3091f8d09f6000827d1e6a3d441608ed284fb3be415f82c51dbd08ce000827d1e6239fc1198f9a83f7189c0fd8cbc861300047aa82bd1df50b96771887080ef01dc7fc427d80020b9413e8f4a85cb08b41158e9484fb08c473c41f5845a0ffa0e1c4990a4213520dbc22b109906c634a8607089902b600a80ad1e7d028e7c08bec811f005430482d2805700449d04027884211dc23680a31bf9008e451888a803b03441d892dc802b00544b681c3004e06dc3e28980802b070c01185df0ba20f441e681f50b5a16c42d481b1003a4ab43c780150056036c37e8315089a1a5a00ac015150609f4573401d83ea16c400e8427011e256213ec7bf15c906c601181b08387008c0e1827d03ea16b42d481b193be06c213ec61d038706dc4c087c312e506de00a8946828f0ec494d412b8b2a1ec201bc3af25d9005613e81b7028e064c4b680270ba2005401b81c3189e04aa01bc14706f200dc0c9896d004e33fc0954037938e008c0a3819312da009c01b877d19b204aa15bc0b3048d06de00e85d9028e0de475481b725ca008c199864d0dfe03ac10641b7828e0de475480230bb20e9410b8e971009051e15b819312da051c13e8027036e0ee4244855308d218fc2d388c3101a24bc2588952856f063448f427d832625b4288819305ca25b211ac37d1d25073e1d487b2828f08d40a38ab1032625b43e08640828f051c11a819312da144413e8577039d09f60a38235056e09f401b85df0ba20f441e6844b0d220df473a427d84fa0f4a15bc147046a03941e883cd089a18f4227427d832625b4238847d15c108d60a3819312da008c7ff80270dfe193409541b78b060ada0a3c19312da16d40a38235036e177c2e886930c9a064c4b681b70bbe17443498697031a09f401b85150ade00541be81c10eee3bfc3be9023078a0e9c307861884fb19344e341b78bbe174413e81b70d2509f60a38235879e49520a3c4a904fa197c01181470dbe4df20a3c4a90046197c0a386f7068e09f40c9896d0ba20f3c00a83cd159a0c2411a8003038a1cf43098af2828f12a40db81468953197c01186fd0cbe051c807877703e909f632f80230dee008c93b83cd247e09f4900434793d22a8c3328ab084fb051c32f85d1002a1b445668ab113fe0f5c1168af300061cf40e24235845a1b7c4ff41b780461bfa084c41320f500ae01183cf200200ac7f7408f80460f3c47f8fea80bb02dc226402380ba25b40c7808f0212008c02e896d090a09f411a856b0cbe002c0d8897b13021efc4a340238046023e02e86ce8047008c53f808f150611ac53d408f80ba25b4084848b03ea0f3c1e68527011d008e0db802313021efc4bd431583ea16b406d801d000a4ab41a4835b0002091a011c05d12da07d42d485ad0212007400a80230f1e52c495680bd000906de084805d12da165424581f5036e0d3c00587b50cbe1dc4380405d8212009c18a810900ba0d1c2c184ad0f8a251c2a9837d031a3bfc66d863f0c320cbc254463f8a2a07d230cc5a7118620344b0891f1c9624ea2a9c56f031a1862047d231011e29ea256c05d0b690fde197873120450f8e2bd872f06f7047c0b343478212009c4c04309879e11dc8f842b78b022b9a101c37707ed04ae4eb87bd13a50176084848900ba042411a89d30212009c256805d84060424013823500ba04ac2ef85d907a20f343268333061200dc1e9851501ca061c22685530ae21b2430792f30b4e0ddc461897b101a1ef415b8af886132ad43de8ab884070424013823500ba04ac2ef85d907a20f341848579089a080c364431592f61ef44c0420386f63a5c07283d3138d017602e8b2b0f962a8202ec7c500b904ae084802702561ef455c847115cd04ae2348235156a11c4572410999ba1874084846919ba04ac2b5827d1f1206c2095c10912e604ac2398479157904ae0848973154611bc553410987c6042466e81f5002a0f441e680230c7e080c1a3812b017a121c18a43478ada19ac1a392ce87c707d466e81090bbe1744348863d0a220f8c2ca896c8c7b177c2e8863d0d2504ae3c885950b5a177c2e8869107a20f3495684530256051e0a38b1f1406199456946cf832625b2366c1c50415042666e81090c391a3e2c285a68213042466e81f50b6216b40d88f8d0dc6002a335c56d0361042666e861d19ba07d42ef85d90d8616c410b83b30cd6036c13f8595003a06dc1a3800b1f1a197c0c982490f6a2a5408483bd1f6119ae2ca8791003a00142d692ac82bb041404c815c88870dc4221465786fa0f12328c6650b6d19062888ab88c7f25b42888cdc8c7b15dc348461d92da1446288802712e61f344a345fb865653ca2a2ca1f032914461d48511078a0df4013897b0f8e25ca288c333125113fe44a8e4a89eb0e6422ac1291a590f8e3c892ad069e0d1c3da876d0f490f4e1e783cd06af48c40fe925286130f441e686f30dde3dda013c3e306ae13fc01383d3006e1154288898906ce0c221e9c02709fe1872013c35709ea009c00a83cd07a615cc397854486133f242b78aaf154e2aac551857f08da169c461880d02c2392c1848c4f1471115601b87cb15690d5e27f8357071213d21abc45506ae13d222ac95908aa0f8a27ac3e30f9625ea22ac4f512a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1541be884b06be002c002865f0f4e02f202ac14900f2067c00d81a1078601520a4c07902aa05243f689fb14020ddc0b787c713ed1fb63f6864d10691fb60ce819b0fd920de41b8b1b0cca2b3a41bc6690cc62b2241ac0130036022a0aac19f0036068402ac05506bd052642f89271d5a193441a4079906e004c0cf801b03420d7c1e2800502aa02640a4814f02a2004c00d833306520cbc4c8898513a226d403c89bf137a0dc43c582e704260e74760485f8016217c95a486b81a209fa431d17f23be08ac859485f924e0ddc1e189771d5a19340b789690f8e25ba41bc19d0336249c1e1820484ab28dc12a8a4c90672a5c54887bb153909f63a282fa83671efc3e48b2082df063c0c9827d032606cc4ae8977128615a4293816f0b2a16cc24587c912dd05be0b789428b57122c2d944e58ad2149c2d9427d836624dc4bb891b12861c6c40187bf127a10944be41b38bb6174c0ce8013003600940d0856d036614542938525023e505c96c827d129224dc4b18491031e16c40c4891b027e248408782431e7a139438a893d01161e94195883289cb415c88f8407223909f60d9852712b906ce0c789370026009408c883710be246c4ae88630ada006c0d98561021e176c0c98e4b1286202c4078393252a241c451827d0b6607342be859312fa05cc0ba896325b22554272911f08be1eba13ec56d0f1e178401085ab04fa121c38a841f129e25242a883d7091e12f2431c561021e15b42ed801b1c96203c45188630b66164c96c912090c709f42438715129e3acc4a4485f8ada1cbc26c827d234d20de0c489208c73193475643b78ada108c2428681297d0c2618c8a3302b60df417842c5883251e213ec56d0bc2174c3d094b90916121c34942558f86291a0adc11b02b624da0c5c7d70c71056e162818b1286056c95a87910f1e05be4be87bf12ed056e0c58943071e246c1b6814b0536056c0128013023604640ce801b04fa25f41da83b3027a2484498830912ba37dc4bb878b069e258c094868d02de20643eb825522810d3e2cc8ea2861306740878f3d221243f44b182f50eaa446a13ec18b1286246c14d815b04fa24c41d887bf12ee37dc4ae8e3f0e2a52dc0ca427d8f56062c12983b70316250c3e2818912d1062e48d815b004a004c08d8119033a0f141d283a9126225f40c589771dfe25740879109124e3d8c88880df04b243020c5c7bd032625a20adc0250026046c08c82c50036056c09e82f1074e4ad441b818b04fa0d3c49382ef10c60c220c5c78f0f22062c17848378f1e1e4417880250026046441b818b949a292c0c587bd148920de0ce8ed705de3bec13e8863124d0bc649b831b1285056e08d815b126e00940098119033a066c49382f121f643e417782bf2202218c87f42f1924e06740cd82ed05e2440c88782bf10c644321a7c19d033e06840cd831b057a250c79683a706bd056e08d819d0336056c17682f1126e0b0415e892722d6218c8b6415b823606740cd815b22620af449b415b83360d3c16082bd124e44ec431815a869f046c49b42c5802600940a7811b0232249c41b8937004a006c0a8834f027a06740cd885f1eb63ccc7848edd05ea0b147e28fc110c71dac756485f833a066c42f82bd1dfa0bb4795485f9daa0bb47674837927a0d3e1a78151033a006c01281a1106d046e00980250342066c16d82d90e6e046a426c1a103365374519484b829e1e3c1c492b4908f1654a78483b8f8a1efc5874837861a3c44187483592de198c4bb483386820c32418c7530e9a12a46a24829863630fa412c66f104a4bb429a8541259e0d1432e482586820d3496785390cb9208e2da932690070c6c78147b988de5282213c6b90f7105560a981550052109ca8647fd8b3e1ff4a488c0c8ffb11d423d8c048fe70a14169827e8fdb081c4da47eb83e632f23f4c78b0abe219a3ccc21f1fcd1d8e3a986bd1ff51d7e2ae83d708691d2e36787b487c31d041f047498ec61d7c1e647438a2e12442d3917d0971023e10b808e8e7b085c96e808f84fe4acc04782468e7316643d847298af6533423f86d30e51070e2b685930b663514397900b0386014494945078a0e057a399cd6f252a388a390c5950ada1ed436792ec8a173f7c71142438ac2043c28542418482090c1af471f984a2fa43df8c268e1b15a41ed85b30a7e1fcc26c47058b2a1b1237bc2f105da46f237ad14f05de44fa29ec7a50a6a14f43da92b503d11bce37986f519f21f1c67d46f58f9a1f2c69246f3908e3482378c7311c5d1b562408f6b089d1b4e1c384370ffe4b3c33b83cc8d9f18a49678655024510963ab84248d5f01c497d466d8caa18ac1e6466b9bee35141a1834126721ecc35a84a88c87193437f4641892215fc27542518b26094231fc5851e9e169a31ec04d08920fd430587a8802b005487b461d802a3a7a30cc0151095097e00a825e8c27005471d412f802a04ba307c0151ddd17c600a8e868bcf005439c45df802a1cca0b2c01502c9176600a88228ba3005447141d3802a074a2dac0150d5d07a600a81e8885b005421642d3802a0b4a07ac01501e9044e00a81128b5b0054a6045a9802a19b22b7c0150be1154e00a864288af005422b4511802a542a256c0152a1d12a600a950287ff0054a8943d3802a5402055c01501550f4600a94a8879f00549b74123802a) (ReplayFast.packedGroup 6 0x49c10480df0036046a093c9270c9a1a4a054c02101020094493819d0336039406d82090c9a006c0934081924e004c0cf819b056d0096178816f124e004c012819d108900960b7892700260dfc0544021924e06740cd802106660202010c19f03365064010401b8036009437a819489570d8c25541278bc2176c2e985e5024e2a3458a87c310d904f62f085db0ba6179409e8a8d10722c3a456c0a1132e12c2387c5930a4a108a37ac70f032d04f609e87cb0de904f654b87cd1635046e714811b027a2a72453c37d0be12266a5794e50f61225e37f86550e0103562c985aa81a703540698029025e3b32442c64d10ff0834022820690fb1d44155831090ef158408784b890eb15cc3978d450cf619bc3d2877f0686191486883cc90e7158c20c853290bf0e247da45ff8bfe17f43d0484d83ee022a418c011001a050a39ec04525c119ae0a980ab06b119063e287bd17e117ae722844e83c70eac10b827f03c61e3c1c385eb0156054c73545eb870e1e3c1d5821706b24c8439e45d190621cbc33542418a2e1902000c001048103ce01e80f2817717ac05d41f1881607c20fec40503f90c161a5830483530a340d4452180024d820d9c569036509462908250884f0ecc21340d983ee0362163c34d0ba10806301820083930dc4163416386e2058a0ccc199039105ae1cb816a82db21d40b645a9875616a2154c1530551212e1c28f1a873716241cd483b829a225a127cf5f049d20de1b18872906b17f476c4261872e0982419c3871425204e1948e7a8ba30d6c2e847ed8b321d243da474b85561c4a39fc74b1bd91bde05b8a18856f0e1415b40a98bc2174c0cf819b048e02a47d046938dee1cfc54b87c70d262a3239fc7c90f9a0cc40b78b0e8def17842ed85d30bca2c6c54887cb10da1a4e198816e8aeb145c69644ab87261fbc34643f98e8220a21f1c71510050f0e18d829b1ded0f061c384aa875b0c6c2204127824e2a743e08a9086730ce4220430987560c5a178c0e702dd08fe1b3856502bd056e3ba876d05bd0556248824280f33b140b04013833a066c009815500f2063c19887790412039411f896902b600844a1423f871208fa16ac28b077d01e601081550e2a004c198832b00f21cbc4a18937127a246c401895c80f3004c0108943066205bc1c5819512d2046c0a8807884cf202c25842558aee3a82119c28b088106ce2c985210b650686133825d2369055601089430042004c198816f02aa065423f896902b71f2c4bb415580260cc40b7815512d21f144be4155833a006c012819b0e1e41140cb877301be082209ec7bd152d049e3e687c51641046e3e587c5164d01e63c883b5256901562bd83f880273ab43268f63004206740cf819b01be0154009807904fe0ec47dc83b302de065423f8833107606cc59340139d5a3d8c326805501ca037c07585e10ba606740cf8013236242b48ed90e3011a049c8f0811b0d221a4c2bb87a5068209fc117411b8336477c6fc86e113f5004e7568f630c9a015406f80eb004217842e9819d002600940d0819b02361a44349847f0aee1e946c0834105e2046476587570eba002478f825482373d8c072892b1d5a3d8c0cd919b00f9015606f80eb01ca00842f085d3033a004c0cf819b0eee1dac09e805502361cc439b82d506821a44a0b827f089e01e40aa892b106e44548bb91eb2406481c20193aa82ab066c8ee8df923ae476c20189e680ab006c00280210bc2176c0ce81a1033605bc0ca90451c4201e436080550f1e05541a0879f061e056c1788df904662e7a178c2f1127908ce3d691e282b700940098119033647841e1830882ab17842ed8e210d8200940098119033e06840cd835f075a056c5198a0914d229d434f83c280ab1784710802100f2174c348838b00aa006c002819f0342066c6fc823305e20d7c1d6893c827b037c07580e5004206740cf801b004a06840c7818102aa0d0413f830f00f204f41e0893c82ab1bdc11f815500a908fe009802507c5055601085e10ba6179439f86910aea08fc0b380af02a91bde01085e10ba606840cd82d90e6251f4348823f00aa05560aa8a8d152e1bd63e38a9082ab20dc0aa8b1b0f962c220aac29123d6480c90387cd0f92100c701407980f2276c5068291144d01e603c89e3051e27ea03cc28b051a2a42010c079065e0554010834107461fb21e0c3c10dee1bd48a246f785ea1bdc8d843c1a3c61bdc8a74155804201e41d183a914ea0ac41a0832f109a29bc3de8a650322046a03cc3c100420ea44ea816f0782055403c43c180f200841d4816f0782204c58a87c71641204e0b785e10bb6174c2f287bd0f7621b21e0c3330c7101e601083a7124201e401083a9074629d41a083c10fdb06340ad45bda1ba43a417a90c680f3008403c83a5126101e62de880d0f1a053401083a3071a1fb403c8a011e5e292a03cceff031a1e340a68021071a24ac03c8f2f147d01e603c89368fdb29bc5198eff14be392c0c689868b7b00841d188191c46296c010838d126e25dc4958eff12ba063403c43c3a2f2445c15e91e086931aac06381768293204c9b14079853605341b5878d042620244058e4b123500860108149066601e40b7878f0f2227444ea81558f7a27320a4c02106920f1203cc021069216f202aca0113ee1f1c4fd40218026067c00d81a10042)) (q (ReplayFast.packedGroup 6 0xe246fb80c900ea229405781bf0aaa23b457d85e7151d06fe1c48df7114a11fc38a8075078e0f2c25a889f112206fc1a3848d0a061a6c547858111ed06fe23f871507960f1c1c48df7114a12d445088c31afa01d457d8747037d02be06480af15fe153456040af871237dc23f94cd0af6001c24680af13e22a4a452cabf15d22a142f3c5990bcd1d1e23a85030d1f06345444503891a2a020dfc68f135503261c4857b00ea0f1c1e583c90842247ca66847f1bee197c38a80c911da140c0038afb15d206fc57f45c58f9a2bfa281c42111da01d41e383cb07922c5c57b8b23037f12d423d81bf1149001e39186050b8a0f1c00385c10eaa0d1c2ef80f5247648cc8df87470b7e23cc90a943f05de140a48fc42100ea0f1c1e583c9299a53fc23f819d0cbe23b438a8921096a2294446842f123e2bec48d8b1692432ba448d8af6923f11dc2368ad9156e246e35a834691ff11b446648f7879211d423048ef80ea15642b18ac491db01d44768aed0aba2b12476c5550aae2afa471c8e3150923ae38a8f668fdb247403a896b0fda15544af855911d353fc4bc47ed80ea25ac2bf83cb07921fb43a087d9115623a44bc878b10ce053449187cb03062512474c38900ea25ac1e587ed0e821f6445588a1078e11fc38a84b51bee257a3f6c8e912f201d44b587ed12fe23963e288e48fdb01d44b5857f079635f449188eb075e1fb449f48eb871201d44b587b30d36255c30f807512d611d4236897113e2254230fc3c90c3e1182474c07512d6239e3e588e5831a2512471c7cd0f962bc42a68af48c7b1f2c3e28b2887eb11d454040af871215ec31e805500a202bc1fa860710bd237602394ba91af22a43a087d880eb064c03a4023878e0f2c1e480228977228425d407580ea251246ac3cb11ad008e2ae8431004612da466c39d10e920e624385b28b57106c05444e989d21a6c3a0812a80eb01d44a589510ad6121c2d5851508ba25fc3e1897101aa233480188388b5701d44a884870ad60f2c0c489230b5625fc212845d127e14944b288c58b161fb2459cdeb09d516ae03a8951031e24741e587c312e21efc4bc86812006039c47a895f116624e2133c6fd0e460f320abc04d2539025e9cc92fb0b9600341f8407582ae25c413385950b56025c24585b30a6e0d1c3aa86b50a1a142403a92f88b57099c2d588c50916235446dc8cd1295235604b9251129611ac4ab48cd92be14644b248c5a732240446645ab84ce165404b85690b5522de45b89a290db15a42d9853f0e5e35141ed926b09b1099e0c4897f12461644436814b0f1a055c13388398f7e25e204bc8c512fe0ee41e383c90b2a063c46a883929620624496891d0aca02842588811111a10d432f809711ea0d043b687b491b30e441c98998907314944bc878b0ac625942ca8d5d031e14541e58839124641143a0891d12ae052c2c388d78e42523a41cc3930b1620e4094893e91ab055c4b848cd8d6a04aa462c8cd0f7e235429288d70312231246bc78d07960f240a585650962202c0c488690b1226aa46ac15712f225c4a588189132923363c685910f7e2334293895e919b053428a8157078e0f2c1e4855d10d2202c44f84b50e2a25c44bc94b108fe24b4258891c916f285c43a8aa482af063c45b842102ad23160c78982916f062449141578f921f0c45b8ad113162b542b6859501ce109451d8a5906360a6c0ab8ac1050e0d046fb87a51e2a2afa0abc4ab10520a3c3a08157143922de3e1897f0726165445b8ab308f210945388ae30792163c43a8a2b076653a4143869b16061184977868c916f22dc46288cd01ce24e2466c933084a0ecc49f828712120c6c14d8965118f1d0417d48c58726255c43ac0c710e922de23c846f154916a61d985a891671c5412148af8ada16ca453c88d086921d61e4858f25e205d2133c3cb079221b44b88565296221a4133892c90db063c48e483b8fc6118241cc14d07960f24299882102e5208e1e587ed825213ac45788210d1912fea1088b2897712ec29584be8f3f0e0c3988a2c83170e543c6821306ca062a06ac52501a91d2620c883a8e7f085c1e689ef1c711cf610b84af0432036c3a9874d07a60932394c1ad19751c861e483cb10cd1bd61d594ee8da719d405446cf8d0a4b12349c6830df919b63b987b48bcf0ea41be85770bcd19ae06882828c732ef459d810f17f1187662c81aa8c2707cc39e40138026229a069c01301a5183e00988748ba3004c2e841e38026078a2f8c0130cd5179e009873e8bcb004c3f645e18026208a2efc0130cd9176e00987488ba7004c36745b580261b4a2d6c0130e5116a60098720815b004c0564015802600522b7c0130c39097e009825e8aa7004c309412f802604ba288c0130c1d12b600985f08953004c2f344578026177a0e9c01303a510b600985b483d3004c0f443ff802610b21e9c0130b590f4600985a8879b004c2b742f18026154a15bc01308ad067e0098510833b004c256419b802612a20b7c01307fd04f600983d28157004c055412780260f42091c0131199046e00981228153004c1e64029802600a2031c06327bd02061a1879f0e250096248935a80432f3c5c5828b1745006e35584fa802700944938013033e066c01080a9048e0e1c00d86390279006e493819f002602a404080210336091c1c38025033a) (q (ReplayFast.packedGroup 6 0x5142a0857d0d3621a429987211016208444981610132114c2158a9313622b7c71180c908da28a42348acb065a27740d892be885735742be85410a7e1d5c0a293910ece0ebc10c86b50d6210aa229c329128910ae00380750ab60dd41e483cb0f16052c434880b02c21c8445588fb1182227c42f88a50e2a1e7421580a90e4e21f45748e4b148510ae32f87150132001c03a855b078e0f2c324860b0f0e114c28a85a7096a10ac55f487d879621f4486812511f213ac32685150f0d22963c086490e9602a242fc5530f02192472d80a88c3f01d430f8a5314e229ac2468eff11ca298c5308a350a2e12da30fc3c90eae357464093910afa1a6c30f885f163a2b8c10c8a2b035f388c06381ae90bf1d5c0a2876700ea001c1e5879f10022bfc5498a491d1e3bfc38a8af10a2e090a400c7571aba14fc155814527221ad4358819b1d1202a2155c2ab1885187e4cf8f0d136505d603a87c50f9a05d41c7839312fe187c5358c811361187e1c783910726187c4ce83f31415187e6408757043223620bac0750f8a25fc30f817500ea1f2c3e287cd100225c431ec28707660d0431a807511ca27c431e84b70b4a147445b463d80ea28f44cd8a07147611b443a417580ea1f343e581750c79187e03a87cb000e156c452885f0c7a2bd458185170afe229c53888231366187c41748a7800e01d42ad93910c3f2b8c34d8ab308e2187a42fc8a500ea1f343e280070796217c57f8af1164615fc28b84b714923604181879f0aee29ac56588231362411441787410caa1f640f488ab0ffe203425889fc90bf229403a87c5114e217c46d88e500ea235c2bf88e3096e278429d87ff0a6a074c6ae899b104628d2471c0750afe27cc29d87ff0a6a074c6ae89a91046298246bcae9096e290a42fc8e511c6236c46b8a4311ca01d42bf885f11ce411410c899b140e28f44118213051628d451284f891cf001c03a855b078e0f2c3a0874d0ea61f640cd88ab11d61e8242fc0750afe001c1e585350aee357451d8a350962208c405885f133523963c78d8106060e0c39885370a6a19ec337853d03d20d2c38987b10d6a066a46bc8db000e2ba446b8a41101636042588577157d238e03a88e315d212dc28e8aac91c7001c1b3807511c6146c28b8aa891c701d42bf80070ab612dc46b880b1182058425885a701322afc23489f11d1a1a041a0834513ba31240f487b491af01d41e5929511521f643a09045043226a45108e2315ad12de03a80071c96043c40788a3096d229e03a800707962bdc583851711c628144538ad50aee1a046c088d70f41238e00383cb0a86313c46bc7150486293a453c00700ea156c1e383c9014212c4408880f111a228c21a84b70cbe043c1818a4e914b01d43e687c50f96001c2ad83c70792229c5948b230ae63514801853b0cbe2b5450280a1114a12c2453c0750f9a229c2e88970914f01d43e58978914b229c408485f91ae4112400c07510020a1c31a8341076605d46fb8af1135228844f88ad711fe2afa0bac1751639200657b8b291646183e6a285230c1e19ec33787f18eb21d3c054412f843a04ba191c3231b351fb607093ec8f5312244ee47098d622092361c6890f5109be350839d04dd166e04c8385820a01520b3c3850166059a003c00700eb01d44b541afa5de119a0cfc59b033e05fa003c007123902e6094868d1bd613ca003c8e512fe001c47388a510be02e40d785a38fda257a25ecad90a2e2b5a224c389068e12b40ce86550b5906bea668515035e1664337867b08fe176c39c862b0bbe4be438487f0835f533423f8605035e19541a341af8bb6179439c83b30c561b0a05cc389035e35f423f85e7017216140a694cd0cbe11fc38a83c707960f247e585a30b4a21a49188887113e10bc0748055020a12f455f880111c506be0d781bf871206fc05c844900a906be0d783c711d106be0d785990af6145420681811b021d5408f8d5d2746143a474c5a5246106be2cc8515094206ba42fcb2915ea145c42f48a591ce23a242fcb030a0605d43e68b1c900325fc4af848d0fdb145c4b24747876a0a1c56c468f9c46283a2f3c9ab0a2e26a225fca890a2e2a12003c91d031a001a25bc3c70796155425b41bf80a251f4a5d885e800f001c0df87c5128906fe003891d00ea063454781bf29fe12fa2e2c0e90dfd12fe03a818d151e06044d68591029a1e341e383cb07922bb43df8b110f8611fc58587150a9a23b425f44498892217a0dfc7bf162102be34d88f71501001e48e87ed00ea001c05781bf0a06171457d848d151d171634785590f160f2c1e485990eaa12343e38a9329e20d1c8228a81141e1a6c4cf8581018e053440084668a072c0c2468a98837f06fc58181750a062c720bac7550b3201d458883c929e20d1c8228ae31456236434d89b30b02031c23392ef02e9140e03a87cd162106fe03a878b0f962bec0c089ad037e23bc28187c91615140e0a6859900ea0f24a78834715b6288c34d858f018e1c844498466837f01d40c089ad0b321f2458594f1050e0d1c56d8a2306820d3434d949b09fa27e2064c3c90b021182057c7ed00ea2c5c48e8007165206343e58a9e800f0324a66800715aa1a0459180af031a2a7a057c0750f9a2c5a003c389019201d4057800715f62b044f885c4800f11fca6683891bee15ec05c8006815f) (ReplayFast.packedGroup 6 0x22442878864922b313c5dd84ff17c5243e3e287cb11ff18d461d47f5872e084c0a48bbb0606334c398867b0cde066c3f886450f020cc45b9414986e2052c14d81488a1f02fc47d404f99a61cd4054404b838a013c0258054808701040214301a702177a17fc7f506020bfc2874061a226430c893910b00c244a247dc58129411b0632a86210dde1b0247bc60505c123ce1cc863e91df145431f437b8a1e14249d1849906f523b629a93cc919b23345c0461b8e9e186a475ce67049923a68ff91e7081641c230dc7590ede186a416c7f10aa61e0a30dc61b0f451b7ea3285088a97085c1bc94a5258915262a585488daf4df436892750dae49e2368c6d10dbe49da0a9c1531059239e93d824a917706b445d92ae91c715642ab8c0e91c31bfc44b86c891b72f7c3de8be091b32edc3de8bb491af300c3de8c0091ab2e143de8b828e231f045b245498a921c441af48d396ca1f1c5b348cd8f822e12308c36f06da31a227fc55b0a3a13fa217c4190aae22f4308842e916f1054204907c916b246c38480a883f3106406381f8914f229c3e687c50f96389a453c8a70f7a1f046f748a79be21f1c6f9461181324ada1f2c73107ca38c49a2424f849e1842452c21b0151093e1f6860b049d21768499271247a472c42e91fe913f160420c846d08c51ce629184990b321d541a7873925521422449c55b0aaa319a447cde11b3e392c635488b9b9231847258d9090fb1a0c6a24875808e4b5a361c3870e5a1b0a430cda318da043c70048519a2e1f1c68a413b8cb23b1a099c13b026600a2412c5372879208e345867901510b66170876f05b1205e1ca839f1fad12865f0831b17990dee29b84a106f5010e02180548ff3127c389411f801e047c02a47ef8d064aca3eec5550aae38223edcca30f7a32823e8c6b910c11f3e5b487bd16cd1ee696d87bd0f8230da216c42d04311d1e00c800d023d1cfe0f486b5039d1ca63108282861307941844721870e37da029c05304fd1ab61c386830a861ffc391873e8d1f1ae441294f10a6a08643a9874d0c7a066c74446898ffe07a231ec1e91ff5187e3ff882f0c3e4112317c38908fe3a3425687230c5d10de3ff85b5086e18be25487531ff5187e3a684a88a3f0e2450f851e8c371a2433b80a88bcf111435c83b30c9a1ab43d9874d07a5170e1b681608067085c1bc92c5048e18240198e4509b517063f78e2288030e4420045738abe15ca2ddc8171c451696326878083331e4c9904007800e06622d1c0070fb9166e00387d08ae7001c45a455f800e1f6a281c7c90f7e387225fc1d706aa037c10644bd86f23aa225bc55f0e363b82229c32b1ced10ae0ba8dd888030e3c6b543f58f8e1f2c6f143cb8f7a30ba1e4c7c11c3d0f1e14d82c88677197c45642cb8ea604aa164c81910361f5c42c8eec82eb163c0ba42b78e2a197c165859b29ed0aae32687290f0d08f632680e703ae0cac103833d110a23d433d81c483630d94443888b111e202442887e705920efa0bac6a1018e388c97787b8828b0df418187310cbe0b6c064c1a3047902e62c180af88da01d620c8e23018e1aac487405381fe01cc0a140318c524fb418140238c5e06c2003c00700ea008c3de89788047008c4bf4007804600c440a897f000e01d42ad814b07960f243c685830a6500c60188eff12be008c4bf80750f8225c400380750ab60f241e5858302961e3443488871c9600c41e38fff00a616944a8842f0cbe0c0c49c40539ffe001c03a855b07920f2c2c1814b0f1a21a444f83c7096a1c542a18951000e12c4496403182ea2512011c1750062008c246828701920e341d98145141e21d4540402380ea00c43e38175000e02bc1d480530a063bfc57480b911ae3604181832f0e62220429a8577056e182456087ff05be11ec4fa81050142008a05cc175006201d43e380af00a602e4281405382ea00c403a87c7015e014c4bc80b99dfe168a029c0af00ea014c23d847515c63bfc55d8ad70aee12dc6c08a3c80a702bc19d80b9000e01d42ad83cb00a6169c3a088c1039e029c44888a90d3614fc29a88f709d610ac571812514ba0aaca708e8f065203d418940af867602e400380750ab62a244cf814507ea208c2d38a5311824e4444880ae87eb2a2403a851b14f10cee05c800700ea156c1e383c9208a1d040c38a891532051402984bf0ae635142b788330cbe29f44f287f9085d05161fa807480a7001c03a855b0796014c3ec40b9817201d2064c48d0c6a267a018c17500ea00c405cc57f0b0a16043a3899f091a26aa018c971028a05d4018840101720cec3c5817509c2123428185d10c7a2a1205cc1750f5605144b8803108021e2c3e7891511c201d421589650172267c4d98eff11ca179c4d484b7133502e603a85c310461a3405c85a5103a23343f1861b019110ae03a8a8115b2269457188231dfe12f2200c00700ea156c0a583cb079214cc4108401091a0a1c4cf8a8107661a3a200c007029601d42ad83c9079614cc41089650d1a248a018c7ab0c6a41140e98753006206c4200842b030e2a22215c007029601d42ad8721112620bc34d90450e8223542d280c912ad10062e085bb0f161f3c48b88d30c763fda0d8d2d9080201c40cb40b980ea15fc1e580b8828b05d400380750ab6052c1e583c90c3e1e2c3cb8375127e1d5c6ae8c812722)))) (q (q (ReplayFast.packedGroup 6 0x309c29180010132036c0b0803f1b0a202c0e3941b00e6215416782f880030cbc199832906f20e941ac9313258a152c019800100221c9415740f7804e1f143e080f70f722fbc1be8e97170103de3e28585004e10bc07b8641171a143c1ecc60f17d2009c2ab83d9167211fc0ce87150d6e191437f8be31fb610341eb84978b4e041425d88c287b3183c2ab84b1101a230c7ed85a681ef009c3de83a501ee11b460d823516f103de01381d10aae16143de818d09ae169c28a854901ee3bfc1ec8819101a12c45a0851d16750f661be92f3074a08d40c68cb9024a0f6432f8b2f0b6e2de21ecd4e1201e1dbc41240f78b0a1ef401383a503a215242ab818d09ae169c3c6814d09c225d45a48c1b014212c420c85b710162044434865f252a22444468cb9161a22f446b805f01ee02fc06184a507b211842d1869b092e1be414287030c8a19241634549831a2e7477f861a89af0e94461880d03a2135c2588b49046a2cba26bcb9d16622e2477f87da885f10bc3568640885f085c3de85850aae0e940c6832d06f207fc5a48c1b03a23a4c25e846d1796152446c85a70a2a23ec40588871c96170c793842f184a026408283d50066152c26b876f2746209247dc3a1252a241c65c8b0d024a02fc489803f0d36506c16787ae91b30e9410b88c111864a544068b0d0b8602fc04c8d85001a152a30dc61b166122565cd84b1168d127e24f8c428fb7392c5ca43058d6e36ba0b8c1d729e60c3c0928171060907960ce86b70c8a079436fc28301c61bfa2d7c21f05010f0606680cf00510b361eb94b484b71f6c3e287cb196507fe1be92f3074a085c2a183c10fde1a0c1668e3903fe096a166c683059902e649b85a6804f02e424680271752009c2d78bb70f822eca2d7c027176e160c05c85af0a123bfc013818d174e2ccc5d08949175916be01388d889a312c423b8894804f009c05c818d12890e7e3c58f2e804f02e4246839f004e30421cfc0b9091a02e41cf8187004e2da477f893712420fde23b8c02873f0e7c01380b9091a30420e5c4b10142072a15cc3730cd21e2c25880a1101620446678809107e0ae21cfc0b9091a0e7c0c387ce873f02e4013848d0b0a05a460e8931083211b406392f0815f16142d74027804e1f046068027073e1e3405c80af030e3bfc786850909a22e445ad8c0717a62efc109814d06d60a6c404880b1c96250a057c7bd004e303a03ac1ad07ed009e3e080b9015e061c0138583183201d45b240af81720634057461b97122e544a48b8e815f02e40578583030e3c342688509124e186c59f80751659186e0a5839f0f1a186c10984b106e2202c94a880912820a6c5ea807516a9186e5c98075169d14263988cd306060cbc49d819b0c9a1d643c044d186fa150c3418c4f09a20d3471c824d01d234da268c5430e46134429a85370ffe313c1be8e93078a3aec30d877b0436142436f862b015102be47d80ae929311dc27f40af8b061ef43d58c1b015e1f3a4a3c39f0f1a3cba4a2cc731dfe31ba4a1c18d167924be2c0858319551fee33f87fa84b703a438041a1925e0684872825b21bd25065e08e2316a524fe04480ec927b19843328b9c92770df43988303189e1724197834b11051b7e2688cd90a6e14d436f882492732eb45d0810f166524de601851d184d0ba62cf82e89267300c1eb8c26926330745db8e2316d124be90291cd04b243ca47dc187017121ce5a08c2308862e5230dc3870c351d0e3c58872860315fc3a142ffa7960c020f3c2ff03cd1b9623688fa8da31b94368473f8baa1cfa496c8a71bd118461b186108fdf0e1c3f746ad989e1ab22fbc21706a903ce2fb80f282db0d940b647438aaa1d0a0e1c527038516b60ce85ac92570e441ca8393190d24a61c78bdc817324a405c8bf508e23012494c0b9124f11dc2368bf6923b0e0c09e87a48fbb11b423d8ddc8bb7176c6e9846d1bb9176e23a847b1b99143e5f2846d17cd02e605c85db0f962ed42ed87c501722edc2ed87cd0172143c2cf891d1765176e5d280b98a1e02e43e287cb0bb630ec2ed87cb0fb9249602783310f011f762cc8b67181e1d540fc8c1a8bb71f343e285db16d21f143e68c390c1e309c3ee89210a3a300a490c5850b4e230494a8e231839176e2ed8287068237dc3aa85850b32248448d88e5033a31bc49285a7124e301c0fc8c12924f14745fb8e2303f2206459e8eb1177d249646088c3252a20347118c131782392c59f49218eaa166460681f91831176e2cf891d16c902e62878be516ae02e43208bf30b321d5449040b996ae2f942ed8bf301722f9a2edcb57126a11fca6686050bb62fbc491c17517cd176e2cc87090bb624860fc8be687bf02cc28243dd87be0f742b9491f942a065248ec91b033a065247fc5570aaa301a432c28b1735143e28787cb0f8a23fc28786350f8a2edc28787c50c6a3044287863503021f343e285a1183a155c1c88b4b173e30e42db821305160284307865f0882309c1818bcd023a1284087816310ca038c77545a18f9a1f1448e852f0b02168463b8e190e42150c6278e130e2a090c6d6491d8e422d2c61c8c27189e245e5e684ff180524565c384b11665179610d85e48a1f060428786350feb19045f9450f96722f945f38ba50c6a2fcc3c687c10d562fbc287860f17d1143e2c08915171a12c43fa880b179e) (ReplayFast.packedGroup 6 0x16d434f80e31bee039c08e92cf044607c42d985bf0c6e0bfc31981a11272018231bc11d23e2487437483bd224e080659c8be9021e2eea0f8c5930e0a3ce48f886d924ad038e0f885bf0eee0d5c319820d170a1f0c5b940cb8b6203ac07186c50d3e032c32386250c6e1a5433091f88197032c31982010db21ba493e909d08164922100c6950cc23d1c907840923d9078e2b685b5070e37dc07392cf0f4a181410b8cdf03c61a7c23c87dd01be0394123861304020a0c3158833a3e21ba492947dd83e214943bb83570e5318ac9748283019e4bea0f8c8e90db21ca431386210c4a21740f892408e5323a437486d9019618ac93b469f97c61f0c60141e3870e15b43d287150b6203ac07181e30d3e1f7406586270e51032e06582890dd242223eec62b0dc74f0c141469f97a22f8c5fc8b3b10062ef234acba50f862eda330c6a10d3e307231bc0e916d9186e00680d6888b002c0c783870ada1e9438a88330b52049c0738df7069e111426a817516ae2cb45af880316a913565f38b3f17aa200c609444596a605d45e0434f974a2ccc5d18ba110062eb2074c28f16e501e60c38b62801701e46198c0b0ac630c4330800b0f7630d40748b99011e06ee05084b11022223426f8c1681d3123461483a918620de40c384bd0b920f145b18bdb178e0c642c5868d0536305c40e82fb083211bc3f187410c6e073a047c18d168901ee0ba8c1680f3064c005c61b2682002c03c876f00f22fbc5f287dd031e2ce41ba814d084a2f3c33085630f1653e45f38beb083211bc2c7868d1032222447e8867296a353c247849107aa1c545f485690a4e135203cc7c900f206245b24079981a01e45cd86691736109403d94f9176622b4434407b97ba30ac3468819101a063c44a4079884a2f74606856306d21e2c0c78b4700f22ecc441814d071e206494a880d10de05840af8099020a01ec1df8b81110e2f2414d8e4b0592308c0928129069e30aa03dcb810636221c5e44079831e2d1c2128bdd0b2a0ecc10b94f929d61aec3da8c2b03d21d04346882910322f24406837f037601e2005d3410f622fc430d9341186e303c0058695173a24f41488425183605a45ef8175176a53e461681410252452a005cbf10c364d0461b842517be16543c8808f051e1b8c1de800b176a2e0c1d994f929d611143da8c2d0e8220a417d8bcb053201ea047cc0f186e22140b4842517be16541d994f929d61ed460d8c2d02821d342378129095645245e580e301d20dfc047488786fe06b49578a2f11ce0d4c47b4885976a05d460d48839c463062434c18f168d214e5dc868d1789209659b868d29f22d0a3eec92317491f6e3aa812a8f6306245b3476f83122d5a39ec18916b5186e2f08bf3187218663e48c3a8bc317843dd87c317e117865f787bf186d10b643782208123533433d8a150af61c241c4814f0f220ebc2f0842d0121185632480a88be3318c3e68c708bcf37443e68e0a836b192419881b5197500ce3ab832927220ea435a86b90d623aa442f834300651786384891d09af172c35a85e087eb1c2429d85430ffe1a2429a84d685ab065c071870084bf4a5c110c36507220b520ccc3f51bc9047e1bc8d308123178435a82a904be066c0cc8091023e08822d7c46d0c29129615183af0eae4e4419282190d621ad425245a58c9a0cac37f8701112e19ec17887810e4603d419e45a387061cc41818325054619ec337888305e216922d0ceff0e620cbc49d85838c9a14a43c44581991230f40aa8c988a97207c4888d9c885b1c24216867b259d15261478c54884f167421386b901a219ac18581968a7b0ed4029819689af1c8c3d886b5015112fe0e9867f0c921c0407487fa89771ae42f3939113d512bea66857b1d1e181439f819c894b217c019c5290065125e1bf87910e620c0c3ff86770a7910be3c883b31372085c1bf84af295a03342f880ab27e218621fbc3790e7904be1a9834505b9034e19581d7110a034c1aa812f1ced057632684be81ef06b445d815d05bd00ce3c38311061e193432288f8804f009c01980f717ca1f14a7c8c1087b32034461850f0b4d03de07b8033181a12343e08c1086b311c470240f7804e1f441d2803318221ef4607823516ed00fe5df8e4b180d00ce01980f7007e009ca7c847b08da1f743e28e18807f009c3e880f7006611b428787c5183900ce019803f01ee18d417cc2f90f9a1f045f942f998721f145f742cf8b6e3072157c635125903de0c38032807f00cc0138181030e1f4407b8c1d16962fcc2c087cb007e30ea07bc027006603dc0c387c50b060f6432040f7876203446a38137026206040c387d101ee2e7c5f985a1121d03de3e2864101ee2e3209dc13b0b5e107a07bc0ab0fdd00ce013803301ee2d5c3e287cd16d21f445b240f78066009c24683a50f9e08d45a64033804e53e42c2802701ee00cc3dc8c390f9a11ec5f983a5031a3bfc2e48b4b0173245c61340338b0a155c01383f700662fcc3e58c3b0c1e309c01f8b4b08fe067438a86b70c8a1bfc4998937092e103201fc0270d5a2e7c30783f70aae12c440688c3017100ce01383f70b0a155c0c68b4b00662e7c05084b11022203444688c30b4e00fc77f8936807f2e7c61d866909ee3072019c3a5031a2d2c10b81ff065a0de461d831906520ccc197837517c22f341cc829b10a6)) (q (ReplayFast.packedGroup 6 0x6c40d68b4483632f6c14d831b0f1a2d8c1c784b10882202c0e49295184232e430788ca835b0674a66847f29fe191435b865f0e2a308437f81b10aba11a45fe82cd182d044e0a6807b17b601845f68c0b00161ae41d987d10d1e53c43d98c29186614fc29a857d182e1d04346878b0ac610644148819178e203447e88670962120c2488b450e2a308408b83fd0eea3dca03dc061001601ec0698b7e80f7002c03094cb186a2fb403d86ad01ef1efc619407b80160184a658c3517da1efc6198b9916c60184605800b299630d40f28b450962202c94a8cb9161a049405f845316fd01865f68c0b00162ec403d8c3301ee044c0308b991ac22f6c0d684bf178d06b660b84190c6a30a460b858703a619fc32490450e8220bc34d82d50e02049423488791076216a030c669115a0182089cbed1902358207bcbed0ac62ec45b181f1056e2e6412b8bc71ac22ec460b8e23103220345bf864d022606b41988b451a960aac07b891b0e6e14a212bc3690f162f6c14d831b16c605341c88c170832163c71180c71032207494a87d70fc621bc1df825708cd0ade5ed8b63029a1e2c60b8e23018e207c0b6423f87220c6c14d82e5044107c65b18bed176235849c88d5d0d36305c2be84190377142c0b1c46b17f901ee5f68c0b001601ec0b18bdb03e20e44145823f186a1e340dd828b04260d941c8831b053603841108b4510e2533423f883d109e0ada11fcd7d11ca2d141d68bc682c72fb44008c3502c6313c50a887d178e2d14610814b1c96202c40a88910f1a305c5fe84190d56163418e846b092211944c98c2882c7200461a878d0722168c5cc8bc704260a2c03080e18aca02840b1844080f7002c5f68c0b16c601ec5ed80e103e32e646278a1510fa150c5e38b4503170f8c61040e1829a038461a818b03772f1c50f830306762d120c5c28b06360a6c0c540e191ca305c5e38e230636097a03dc00b16c62fb448f8801186a2e64145801b182d01860c08b448017002c0308c0b01c20df403d8bb1030b3a5c5bf407b830e30c403d8b6282cb159433280a109624a2c26f40e180c22fb46058c31001603840b28181168a049c1c38df70b3a41144178d5d0062187c610875317b62f1c9f68ea7100505965f68b63032a15ec60b8175176210dc0934031905e41140a8873b02ca00c2070c061181630c45cc866501c206045a285650375038600580611862302c5f68b9905222d8c0ca857b299a36040708bc70b5a195460b81750f862ec461a94f9272230a42558bda824f1f0c61a406183260182042cf3d16c901860058061010a30345f78b9b024e039c2128bc917ba0e3c18d8185168e2254220880b05164a545d9818929f22d943468c2a830b10945ee80e717922e6c1c48185299a16a45b280e108922ecc61581c3851612aa093c08517362fbc6068c390f1a0e540738bc9031e2d1c44a83bb0aca202c4068871024e2ecc109828b02c60882093d29501ce2f241ca878d03122d9465c8b0d024a02fc0938b810386114c5ee41c381ce2f24346831b053630ac0e481c31845049e2b2844102c60c6c1088bdd06aa2e02071c28b003502160718085171a2f945d28443031e2ce2042c0e3010a2e445d480e7177e1f0c608842517a60c6c110886f10e24a544068127167a392c6038df71a8a1fb43db4127884a2f4c0c294cd16b60384224868d1811021607180e7024e2e1c5c4828f07220d8c0f88b31260610945c5831b077e21c4406823f1c9604144398df70e5e351429384db0f6e02140e641f1830a07c2093c0e3031e0a44093844304262cfc69e81891659049e3328bab1666049c48a42ff975a2e845d18f3d175d09ee59a8b37165a12ac5a1423989f230720f8cb4f02ea2e4a071c0e317ca2e34332818f1672159425880a11022223426f8be681c7038c0738bbf03122d6c3e18c11084a53e41d9890917a60fe460440e3831e039c0c487c301c60a445a78b89173e1094a7c83b317162e5c1fc890881c71f0c0c480e701c62d3c5c48b9f084a53e40eccb8b09562e5a071c18901ce19941b281d901c62cb421281cb270e0ce20ecc3650f86039c2b6839303b20efc18c81f1084a53aca7c83b30d7624240f4872d0bfe1e24293811d0472206440684b1166a0c6c59b423986ca0e4c1df882510a63c7c11c41f18cca1f0c5a5856509620284408888d09be30720ecc86f10e24a5440684b116961094412412790221594050841908de4a02030c12700c22e020b8c18916d1049e00583870ada01845f780e70d8652e43978bc9259e16d438a8c230cee191c4348e4b1006203c5ee88a305e20cac3c385150a4a21dc2488c2a80c305c400580e729721cbc0308715180e2f945d48bbf051e07c459e81d9030a2d6c0738bbf06c60e440938bd30b8230120f8c80317a610940ec41e39c4630120b8c17103c62e020b8c00b070e15b496786770f4a181438a8189031e16a40f18bef18722d1c5b2859101ce37dc5e48c231c96200c4058bdd252a0bc41d5832b02e1078e00583870b5201845f281d98f863042055c21703b209ec75b80aa834348fc936840b212901860c7806081c72d5c3e18b6880c3002c222806081970a2483d40618ada0e1c6fb92cf0f4a18141f681e30ada16d4065856d0b6a0e1c96787a50d3e11e407180df00c21b0431381a10d2901862b683870f4a) (q (ReplayFast.packedGroup 6 0x27e2458d370ce619fc0c78b33169616540f48b3f03f211ac59d4081a9622ed460d84191c46163c063881d0fc63004235846280370184005801b108e02045f28c11013e02040c48b5b091615b40c78b3d01aa30240618185180d030e0738bbf1e7a2f4c11e8b7681030624245884701022e345ab814d01862fc42b18669031e2ce425880a110222054667888d028e2f9a061c84717e606245ab8591029a1e34245856d031e2ce406a84b117d620540c28be711e22fa2040c84701022e7c06187bf173903de3949398818702040c78b31091615b407380d517122e5c06181851729030e4238b9f03122d3c2c8814d0f1a12447258815063a2e4a040c18f028a02043df83950f1a06245a4897516ce052c2b284b1014216444058811102a4a54483888d19722c34092805f02c614dc29a8569184a306c18e84190186124424a8493185a149428687410f5e1a9c351845f01ed058e05f818916ce16445a4856502961e34245884701aa30b460d84190a66124427384e30e3e1ebc293869b08be494497482828103063c0a28189091615b406a8081165a2d84258880b169a241c11e86431e322d52040c3950f1a122c2c881630962202c40a9295120e02040a6818516fa2de44788b7a830b149c43640818ada2c3405f85650b220534073878d091608f432686431a6e0c14429869b03361ebc39187410f4a1dfc0408527091e14cc20c8c13182a3cf45ea416381ce06240c283bd02c609ea0c2cb4301ce2cd40a48b3702c708f45974149853609f20a2c1890916211c5a58b690296159425880a1102220544468905028a30ec3348483183a051e38a84190b1e10d43a183d5094e1c7c29383da828b211c5a584b110164a540c48b690ada0354617868d17c208f45c2409f8f7e303a03cc6b50595006e030800b003601e404f8be501c31efc608409f8016018400d818900f2038403c809f06e619a4109814516ae2fcc0a6839d0b22063c59c84b10142072c15c880b199e2eec94a89070e2a2dcc586864d0662097466141458cd222b43df818f169503865d287bf176d027e5c687bf173d01e60c4878b00f22f945c88ba916b6078c2128bd3029a207c0b680c7180901e60c7842500f22e1c48a8b5116662e8c334880b01424a54667868d0e2a2ebc3ed8525050e1d5448d86b106961dfc3fc861480f3063c03c8425031e027c5a78b31171603845cb87db0d362e4c20c858f035d03860a6836907221e5c3c5848b0b161a340949007020a03845b5864d1a6e225c34b8a1b077a0f1c5c440e1891612ac5c48b6b0c9a34dc50d88970d2d027e33488ad12322cb459b809f1c462cfa04fc78b029a08fc334828b04260da41c88819103e20f447e87d702da08ec11b848305420314060809f0bf2157c41581aa80f32e340a28b56803701840c480610016006c5f88b9d176a303c245818f169222b432f8d371705006e0c2818f00362f945c88ba916b6304414581628037039c00d8b57169e2da45968b5116a624ac109828b0291006e2b680d501ce122c00d8915175e202c94a868d174616945b6401b81ce01e45e68bbb17120a2c00d8bc080f3051c2b680d501ce122c070864d0b4a1c0432f8079051600845cf8b97035b1d14414407984f622b403c84ab17150386070828b16d503865b5839d042606b4070878d170906b65a5801b167d0616073856d091610940c781cd0ba2035428a818517ca2e445d48b5b177e2f4c0e18c08830b06b45ab8b4f165a2d445aa8b53071e0a2c0c241ad835a0bfc59941ad836206b459c8be9179e06ee79e8bea83632ee45e08bbd178a1064063846b0b8d06b60d6828b00422cc45ca8f3d172d06b61ce827b03b206162b2836304260384258844100f614c4407831b057e0af445184b917ad058e00d8c0482931e340704147971a051659c84b110164a54089ce2317cd01e65f58b97115a2eba030c00b1816018403c814503fe30cc2b18113030e2d8c0c68b4507ee30d425e8bdb06f24bcc18c8e970742305c2c78375028e0a6c7298c210a4623ec000880b1421051603081871816018403c8bb1028a30d45b18591182e106435581ba828f2d8c2c88bdb05360dbc0a6878b1852232c3468745200e206417d880d11fa1f5c16085c31dc20844a38414583aa2dfa089c1d1178d03de1ee843080f301846058079173230cc3348563031a2d1405084b11022223460b841902c610ca03cc07900c2023e1be818480f3018403c8b991762084c0308c0b001605341ce808f178e0ddc197818d040617246988b4517b60d2c61a80a109620dc43c685911016204494a8907101220fc65c8b0d028a0bcc61987af0cd209740e5408f829a0e74109808f022630ca047c39d04263bfc07b8c2117b6051c61a878d0292023a0a3ceff184212342578c291e7a2d12089c2b9011d03de1be8e8316fd01ee0508d35096101860058bed00c201ec35684bb1ac230ca03dc07b17b601845f68c0b00162e6408983f3186a051c5e381b101ed051e1f98c3501ee0a6c18d83f3186a1e341b2838f03022d140a584b10882202c0e4890710123084108860f028e3c64614411397322fb46058b63022630d43df8c33035a2f1c0d8ca1f060622fc5a2865f184202842588811182e223420c875f17f906b603d8bdb05362fb418d8b9916c6044c61a878d029a0e3c0308c0b0016) (ReplayFast.packedGroup 6 0x32e45868299053e0a7409283110e821ebc35486a504ba0302165c39d294d0b26244832b0c9a34dc1ff8780837b12240de42bfa7da172c95f42b9889e4c7c1f485aa85430aac15042b786864b4a155c2ab116e0682155c403081e104484042a780da22c401742a19e92424a147c00f0c3504f607c93708063313c01840dd8e76085c34187ef0a8614ec3958539079a197437c86fd027a189c06e828284fb0d342f2425f8c5202a2126c8310d31062e1c3878f076a167482286890cee086c18380db0499023e04782650015023e047818b070627c400541d98a1216820e5c36b042607620d2c5770d021e8439189f106823a3438481e91a5e02a2062c819056a3b8a060c21306d6072c03d8b0d0cce069406280c10ae5062e047818b1ffe002a0c5cbc717da09f412f808f00162d145ed85770d02400c0c587a0833719bc33d819b0fe2127a13ec08f0a9a002a08dc6b90236086431186310dbd099e2bb868109123a3413387a084bf097c5bf427b8516335212fc08f0b4a1224005425788b6113a047c08f186108ee1cc823a824f0d0c256408f811e061c09342458ac20a8c88282db020a1c54283423d810202a2047c08f173108de19783a305460912047cb63047a049c047823684930e9432b4237849208dc5e38bdb10822ec2122c37d046a1bc211bc237048909267868126848b362c0d48e16824f049c5f6423d87ce002a11bcb990016049c11e8b630752085411a8236847b32746ed81a9042a35da108c52b09d507e632380a8824f30c45cc81270016085400585771b02084462881f9168a002c1488bb1178e2d8c1c88c8117b60c6c1df8871101a392c2b78c2083f307e4093423b818e1a8402c94d5271d07e6005821503f108de66a81a91a2108561d98e8d042a12b41a1823709521e6405442378e464ce210ac5d50d7a18f2108c00b024e06045b18b990c5e07e65d881a9182d07c629a817e80970e242bd94d30095078e1a982a70fe5046e384821929e214d408d41d98d560e6a0e4c25f1c4506ee43c8ccd26c5041e1d984370a6a53a43da86bb0d11001e1ba878b0536041c38b82c10e321f5c17b8215000d06e679d84b083632cb40948b3683570dd41b98b3082e3306c6168b67176a0d245ef416382c621945f74163851e0a345c640e18d7208643a988048187161c20c846b08c102ae3848689208901860a593630922091201fcbdf0e8a30b2005c00b03260182012c2130571006e109839d0571002e030800b003600fc0128b730916030c0c78b3903122d5c4238bf329622fc43268643112e0f340558bbb01022f3c070831925ce149c29281bb17d1038614d81491ca62fac0d98be881030eac0eb832b05e22432012c847296200940708c0e804b02043df8024828f4c245b840258102211c0128b84828b15a426c40258312211c5b4818f16960da424580c3296219340128643112e2f8435b83cd01562f34250829b1ca61c7c293855303661dfc4638c2e810352c40408b82813f152c3464081a962063c5a4818916ce211c61d848b018619343218897013e0f345ef80ab17960c6c04040ab842e0dfc95780ab108902060a48c2d0a4a1fc40a3403f80c2002c00d808117ca301439e94b1181e00fc07040c38c9219fc380403f884a52c4607818f167a159c0a5848b06d22ea47118819101a057c5bb86430186058c6048739007d030e5e98129103223f4a588c0f06d21e2c5d483911a6e190c32f81630f3a2efc16082bb02890206030800b003602043b780c317e62e942c88be708321aac285846b17c5035638d824281871dbca588bf1031e2ce41ba848b174a01e45f380c30372197c33f867307a607a406a834b1211030e2128d370c86058c06140258c9a34dc44b865f0cfe009201bc69b006d0206030800b003602040d58170835f1efc5da41aba9621efc5c141718102063c24581ab02e206e433f81d3169906ae040818f091606bc5c281ab029a01e40dc867f0ce60f4c0d881e917462eac09589090b1e1bbc1a5827103921c9c669889b175e123c34688210e85072619a8e6f069d06e603c86fd0e021ac432481e9015224241a58341069a09c412488eb03721c9c44d80fd0a6e0b743be845c836301e40d583690cbe19fc33983d303d224241a580d516f106be2128b84835752c45c14081831e122c04081ab0f7e52c43d841ab8f7e34dc339867f0c861934a588b49013e2f7c0b18bcb0636052461685250a22051e0d9877f07c6309204fc64d29620cac17887870f02145429285270e2a30b4612849104862f2c4228727079d02062458d370ce619fc32f86430c9a063ca588081013e0da40128163028e05c4339867f00f2074c0f483d316aa2d4c9c3890905360d2c729827116bd051e5a581d31659027e61d81d316cd02062458d370ce619fc32f86430c9a063c0408369013e00940b18147176e2e8c5d0807903d20a6c18d83d31212394c1a582711759051e1b480c30942051a0b1c64d0662211465a85f4828f0e4c1b4878b029a05a4a5880c317c22f3414d8e530e3e06cc4988c2f0252051616484aa818719cc33f865f0f22165403c81e927520f4c1a5827101aa030c5e040d58ac61e2c0a684190b1e388c40c88fd10ce1e7424787150e25030e609871b09a900962b1842506560bc43c087870e2a145429285270f3a30bc61389330049))))) (q (q (q (ReplayFast.packedGroup 6 0x5bc1e7425d83020f9c0c380d10762167c12e8365055e065c4178881095220c49a28a1b0de50b4632082e717e5069e2b881a70f36112c24d816e8513156c2ab8b3c81973ef4065828905a107c650f83e503e236020cfc7eb01d9032606883b11a8e04dc098819f015a0322170c28304fe188416341a381d603940d194bc838320c49a281c105c1068e05880eb03450bde28b851b17f10b3610f828485472cbc5bb84b116d50a661b8855b02bd08761a982a30a79014e1a980528347011c22640c9843a116203ac199014e00c40648299040601d208bcc250f7a309a03ac59f00ea0764166839d065e0ddc0c685c90696045c0b8c51b11ad045e46d81290afe045c39b82dd020a05c43de9007169505c627081711875045e46d868d10361f8409481170f7a0904613411789c230ec612803f1a5901d63dc81170f723bfc03a8517034602aa03ac7b9059a0fe403a88cc85b72f743e08be080eb287c4a2839d00ea0b6c3fe863e859b167c3e78b6903b21c4214cc5e9019108de2e785cb0ed1045e25e82368193066405380310b3e0bdc06483910f961f141668b6718760d9c5ef868d0252206440681170e6e0a645ce83df16924a3c082835117050a6639b859f06ce2f7c346929510de206c3f081290afe088418c8b830c9a1e243c085150e8213c208bc4e11efa30942aa863f183611c460040c985ee066405380310b3e10d45f8864117e60d9c21983bb103203241ef8194819320f439b878b16ae0e740a6859f171a084c1b987d7053206541b9838109a6141408b8be501320b8433480c8886b314c6278a1f0b462f945c68b390e3a0eea219cbe90b3e2d5c1b38bcf077604a440d87e104810fee38a85290f050eee5ab868d179d0bde17b833986720eea1e5cb5716ca1f245b342f78062167c2a242db825206c45e98b8b08862f720ccc19905b60bdc1e5859f03b10f2e2f4833b879630b217bc0a70062066416d833b05ed0f2661587c718590cee1e483fb079217a419d43c996c20f24615817518290f261328c0885ef029c0cc82db05ee30ac5cb8443031a2d0a19dc7c707910bde01880a703320b6c5b082f707f61f1c19d8d5887f70ddc70d87bd0bc6387219dc1a90f8e385217bc3e718110b6e0cc833b031a029c1fd848d004e0bdc0138fff086624dc46b87bd05b510ce63c88d7085610c660e87bd183510ae2c28e2308e2183217bc57109320cbc39b85231b320bdc81187890833193424043fb804e12341fcc3e70f710dfe61b81a918350cee0cc8031004e0f9c24687ce84fb1bf437f825b8c8a05ba0ccc0a703320dfc5f5825b07f22d0c13e83830e62313c3d1833b172d0fe650f827c84b7066412d837f17d60fe43e58e0c87f323943e28e0e86ff009c12dc25b07ce0bce5f5827d8f9630b212dc25b0332029c1bf87cb18a60bcc629827d07f50dfe62983f90fe909f61bf949b016e1fec13e43fb99a61d5448d83470d361ac40548649124a2e7414584fb1a250fe6669891b068e05bc35880a90c921224380425b833200c4629825b19361f2c657425b98a6096c669875512360d1c35880a90c92249463f87cb1909013e669875512360d1c358804f015219243bf431d8d9218843804199814e00c40cc8c2b004e0f9c18e8bee83331f341fc819919360f9c21585e687f3009c3e387cd07ce2fc21f1c3e3194e11c465443e388ea11f465243e1993e11d464b43dd8a2e0f521edc39907ab04a431f436b8cbe34da183c6b1009d029e5d080310b3e0dac1bb832f16a2029c5d981d9176a1ef46988bb6814f1f1c3e08bb5176e360477f848d0f3e14d45d68307175e2e8c0538491073204a41f0436b86d62e921cac48907290d9e3b384a480f731341488c5a8063061c018807b17750d3e6da87bd1b650b163e08c5e840f081c43f865a836b2f343de8bca80630b1403d8187036a00c45f884bf06cd06d60c3834f17e21f1c5f781d3190241140da8b72879f03ac71643c7912a30321ddcbf106cf1f1c5f74365914e15dc1b243378a2e146c6e442c580f60b140c3818116710bee28b8b40858b01ec0a5855b05f622fc0c38d81060615dc32f802717ca0be419b8beb17e62fa462784910f1a2e340508be708da0b1217dc1870fe909ce0e3827283471f0461140ab8a2e309a03dc07b05f62e8203dc2fb07760f1c3e687cb17962efc5e48c8103022cd41b39045072202ac5c4828b0426110403d81d30632051c0d1864919750f1e1dd82fb078e1f340d28bc8878f0eec17d87cd0f960bfc6d943bb85f61f145e64395816e1a147ca86f686d71f145db836b0f9a2eca1b5c8e50f962ed21b2cd81114d0c1e5d68517175d0bee17d830700620c1c1a7c8e507061cc43d1882f1af21fb2183c30706731f3418ec7cb186d0c461458548860f41143e58c8103a606d45c142ff8912074c324867d0e010bee17983b90f8a0b3417c42f786fe1a14244949b06421c0410d86450d910bce3e282e78f9630ea172c7511cb50b6e28e8c24859b239450f8c4f07ce0c0c5db8b9f16960cec608429f89121a1469b429d891202dc34285eb0ded033e88a82bd058245dca7d9210819b075c1d5832b0eae1d841fd94f30dea3b2c25480cd019e03fc325887f0051089e0a683990f161a3440c880d0fae089c173425d990224b2060c5910f1a0e74109836b0962202c94a89071012) (ReplayFast.packedGroup 6 0x177c169851f26320c4c021832b0b7e032a08dcbe71c462074421816317de09bc5c640b399320f841804055829e35f407780750122533423f86050e2a0e242bd84e129fe1c8c08d87cd17922d9402a8ef50ba60b4c0598167020a1d1c108938317ba0c4418983530656212a02acd7d16ca01d45e494ff299a197c23f871527222f7409482110d1a041440d80550fc202641208e111c0e10bc6c4411b8122176c5f3814f1afa024423f87150af603bc2bf84e10b3e53fc7cc80a30b4e230494a83bb27223bd40b381050602377c64c8dcf02ea35d2048c18d029e1534077857f09c202440ce811b0f8a2edc60894ff06ca079460e411b829e03bc0ce854d01222fcc5d28be517ce155c08d8748833b02440c083828123053ca7f814f0a9a03bc2bf809100ea0e1410e83c307aa06745e18bc104fe2efa1eac45308de2e8c1ee8bac833b02442a6847f0e2a0f541088105081a067432286b50dfd0f562bf8bd317aa09fc5eb43c389c2114c2cf8be701462f3c08d83da870b053c2a68d7d08fe1c545af8b5b16ba11b40ce86450d6a17141c2830084ff145c0f2421187863904346414f829e063419c414f829e123a0f5c57f08e2084431f41c3976a306c27e8b9c829f053c0c084890af202d407784e10b3e07ac13f87cb029e03bc03a819f030206341e78bdf176a2f2c0e18b9c84ff053c0c084890af202d407784e10b3e0f540f5d3911aba1d5c225827f0a822774294844d045e05bca5d87870efe1c2c006802b065607ac18843d581de06040c68be7079e2f8c28d8471174a10ac063852d0ab2171c6df42198ea634ba0f2c5570b5d053e0c680ef03020f3c222814f0f962ed4600851b0856306a0a7c18d030203bc5d28445079e06345f1851b08562f9a08dc46d17c903be0f28219042a046ca66847f0c0a0e241d98791029e287c3b181070e4616b42ec8ef51ff64e44867805501b603ba08dc389023508660c6833907aa07940c0818d04321d043e594cb17be0f3c41480dd17950f560c6833903ca06040c683e52996375428783cf043a2f3c5f181290a3618fa0f2c18d05f20f7c3e28c1d091e15341ef87c503020634270838318220e4c0f294ff0aae11b45f0836507a9123e0c682d087bf06341ef82d08907124428b80c30f5a1f621efc3df071206040c684e10b3e37dc0f28383014605045e7812901ee14a48ac43df831a0be214ec14d16662cfc59883df166d09fe9c88d5d0eae112c35889dd0aa643640b7419f89121a1469b829c803b03441d88489003a085c05b86f7037a17dc35b819f04fd0dc6346837088fb03745e48bdd168e3cf461144798f9a3062237cba908da2eaa235cb3d08da2cfa233c07500622d4a1c3c387189e1a0c34985430ffe34dc3808ed11c7219144524465902e35ec1cb8dc0863b1224342831d064106f634286f7037a02dc9d242258ba20892231c027181111861d594ec830b400c0c2445f86724d021b3c42506cd0aae28a82aa837b0a740de40818b9e020222cc7fd0015114e47f800a8897175426b44498e9e127a222c8e30015110e2e5873e886f029c6b14075856201d206ec2b101b906661588198886b148c41644338bf21872217c4f729ce0b2a1fec69b09f90fe60538e4b1ae90fa664687c119210f9624486b904321d3413e43df873a388c14d8ee883831ae43b281c10bfa18f214cc2991a82392c699429989620a646e7810f1b250c5e40684b10f8a3822188c3af062d033e06791de86070fa42544225905e089432a8d448397052c0e5407b862201ea12ec38f1929070635c86fc8373161449740dd80ea06e40e881c1085e037416841c185f20ce41d984968373070415880750b3e09741818027037253c429f81d10d1e0d9c47183cf043a0bcc1ef83e50f96303c60d8bdf08da1a34094863f1032145440683fd07010f961ef8303004e0974158807503a206e434782f30b3e0d9c0e083cf043a238ca78853f17e22f945c68bcf17ce19a4094846d0b6e18fc59c851507f90f7e181802704ba0ac403a81d103721a3c179859f06ce07041e7821d04321d0421987cb1efa309422a8bde879f2d9c3e58b5683730974181802703820ac403a81d105a2287c2d18383074210d43e28c11173e2f840dc8b4a874330bc3e28bea87072da43e28b568703303c5ce84b116910dc65e98b3709622e2a163c2c728b50d960558c2e86a32d7c28b8b60860709741f382b100ea074416883b30d722204244827c84bb097419c82d9831a0b62173c3a107322f8216cc2b100ea07040e8893484bb0ac403a83830e6209741f387a308fe197c1578c0d17362d1c2db8c18855f1f345f28b8d167219445f3425d87061fda10ec39307322f3a0f8cb5b165a12c45a740cb81962dd20f1d28d0d7d07061588075038207440f183f30d5a0b420f1c2b100ea07040e883b105f2125c19c41c1856201d40e088bf030e078c1f982d083c7061c0e088bf067107061588075076203440c3825d004e08741f982d10706287c39885a30f4a0c0c29a867b02fe078c0e0833103e108760c380d10302009c1d8833905f20e0c1818c81032e20bc8228881095208743048831268a0b6212ec2b100ea167c12e8489055e0b9c1a883310b050d46158807504ba0f9c0c383f3065f167c01c42e78e6a1c9c1e6827c855f12240688cd3019209f405886b701da)) (q (ReplayFast.packedGroup 6 0x32a030c3431f9d008e0008338800f0de4244949b016e1a14161821b13ba1c041e2866d0639000601182d90046010c2bf80011ffe061c77f8f0d128a001c0ff83f50a86028438a846905ee01842d388c1252a08cc233815516bd01865a58b2d166e2ccc1a48b3e800f010c01180011ffe25147868eff030e15fc003809d04920c6406280e100c22f0c0758517017101860858be117162f4c5eb806117a9042e79e8149184d03862708b5b06a22d7423680b8818b2d2c5968b3702922cd204ec043004600040c38f0d1ffe251477f809d08d20bdc05cc57f0376169a04ec043004600040c38f0d000e3bfc0ce8b2f013a029c2338bb9179a2f0c1cb81290e8a15d204ecb4d16e2006e79e8b7a800f3ffc1be868f1d7e2d3410882328003008c02180e1003612f40c3819f18e602e404881b511b61f3c1b6839902523cf43468117103220340b080990002001c23481710c7d00060c387cf097a236c1cc832d0862000423688ee800f02e40da836d11b61f3c3468819101a058404e8f27021a206c42c88fd02520e640a588d50c9a34dc37f865f0d36027c61d8bb7000e1e7200dc0e1008615fc00d84890172024408588d70a36059a00dc023003603840628ea906520d140ae88d482172e7c3de8b9c818b008c07081b50036061c3e78043012206c446d82e70d1a04a479e829b1036045c42c88d50666193474b8d370dfe0d0c33e8207079a071c14b82708037008c0e083290746042c070804301221f3c0da801b018a19341648d37112e1bfc38a833d07fe18b442f8787022e14540aa40c581c22352060c39d0f16052c0b980c5200d006e0a580b900361ef45da897501822e7200dc14b18762e7c00d8bb68383038401188d5033b0ccc3268d370dfe081c316819c836302e404888db0f9e1a3440c880d070212c43de8b9e8217061c01140e18362156c070819f0046167c270803307ee07540c381c10afe2d3411992951182169c2378b7703ca2de2075cbc108da2efa070c1b10ab6167c270802300660ea4021857f01d6061c1f280e108d206ec2d3851b17ea2e3c5fb810b0b6d03ae0d8855b0b3e138401180330886010c2bf81f1066619346a58187033a34dc234848901d608340dd92e50b4e003428a8e7083e306c42cf84e1004600cc0c3855b029607c45a68233103209041cc8b6d16d62e0c1cf8b6e815705bc055424197aa11c45e841f18afe2d341199295118207c2119c68d17aa388c5d142119032203415141f18b4e070628d8b74837723044619295101a0dc40f841b18b3e13840118033008606c40dd81d5165d06c61d4818707ca0384639846916762cdc59681b10a3623ca0ddc59f09c2008c0198043030e2d243c580c281c3532c3b281c1043e1934070419d9a96081c41a81c5001a4b92061cb35053a2cb205ccc110f7a303a055c6fd0e021ac430a409196921ef45a5402381ba030c3e280910046010c055900310fa351432f8c1116960b3c5cf40ab81861f140488023008615fc5a580ab08d202e2055c0ab1696156c0ce85770d02099c3d087150376309c0aa8dad014e00c42158c90837738040aa8da2833b02ac050857f033a06ec23b8358837737ec2368dfe833b156c2d388c3101a4a3c430819d1b4e059c69f419d89fe0c5c6ab40c380860244061900316722f9443e8b8d1a8a197c2db8be682cf156c26840c38122030c2bb86810f42122402182671a6e311c38a8893066e33d424882431b22029c0188d9508561602061c04311260244011857f066e059c0ce86ad0a861c5428785a71182230c448880d1142223c44583f90376375c35580c28377124472584b507ae364a061cdd70186373a0cec3370afe0f6414c4167866e010c44980230afe318c6338c6b18c211dc2d388c1112222a42418c6480c31e3403040a18d5a0e1a048c2d10047008c02189c28047010c01181670afe239434783f5034a17444008467012202845aa9387169e2d6c5a8838f0465028647285d1023a20040d283f50d1e138482281d30e8219ec32482d5024a005c41880bd033a02845ea419d833a2ea45d681bb170d02865e98b8b17ae0284030810f1ce5067641b88790516215c7588b948123119c1b182890afe2ccc5a0846b167e2cdc59e8b2d0a2e0c6c14d9045105e1d0434d80910b4d059e0ce802300861f2c0b380751692156c02a86110afe303c1e78bb5208a20bc64087410d36306c5ef846d06360a6c04885a703d7146c600409187222304464889110aa1f9c3728f4504b20efa011c043167202442bf84e111ca1a3c1fa81a50ba22f9408e8be716ae2fa42338b8d0046043c7728060812302440cec2ff079d02460218b3902ce01d402a86110ab6052c5f28ba5079e2fc4640878b17ce2f3c14d839701222f8a0b3c3f3079d0156018805481ab124406a4023804641120a7c16f13b903be28d81ea816723044619295101a388c05940cb8afe169c46092950d1a36e46b281e51b7502ce1fc8c56812311b42bf851b05ae224440480c304c6227a02acc890f96323a021c18d01220be40a7838900aa10fc08280ef00ea024423f871509c202cc3e680cb02ce010c5ee416784222f22065cd7d16c902cea7f8389087e04141328d7d08fe1c54059811b1749010e6be8389087e53fc3a39383299a19d423f860503d21c8c132857b0f1e0ebc9c882a9045e) (q (ReplayFast.packedGroup 6 0xc643a082608037006c17c80550f9a00c4011801b000253e41a3863503321a6c02580a7191a36ac0578da504ca0312025c02300620a1c1a08df7068e1a6c31a876729f201543e6801b00ea09942bb87a50e2a012c5b2807b1c96200c40587331b8d01ee0598d888097006c01180550f9a00c431a8075068e0a1c1a084ad0c4218b431587a70aee09946fb869b000253e40cc87550b321d9c03d8bdd016a012c21f831b06f61d1c97185bf0a2606fc2a381a304160d746824075804e00c202ac01b05f20154018800129f206645dd405580aa006c17c4055856200c4011801b29f20d1c3b386350b321d5414383411bee009c13284ad0f4e18b4315862100aa224c59c82011e4e202c94a8b5702262e9202ac577016a012c21f837b0e8e4b8c2df85130a8e068c1058cc9023631fa018c001003600c43e68c2a806300045f540238672006e018801b04ce009c011404388e213fa00dc01b05a100c601887c50046009c244801b05a21a0469b8b848063008c01880010332009c0cf84890b3e010c02a89f104aa16940ca83430eba04e43ea82b70ef6079a02ac023006200040cc8027033e122400d805500360cba021c031000206640118027033e122400d804300ab19341958d370dfe081c31688e08087167c00d8023004e153401c4031974a00040cc8bbb0062006c23280010332008c013819f09120b4430789f10d020d8469b8bf30f1a33ac449829b1672052c1008f27101620241098b8c8063006c01180270a9a0b42011c0010742006e000801b29f21a3c179401b8002066401183f5034a200400d8beb0802118c60a8bd9172e2ebc018831b178900c61458221088221bc5a192951afa388c5b040238002066401880550046009c1a3819f0d362eec3e581c2806300040cc8031004e18d43b38347050e12240cf869b071a1ce402187cb03860f3a021cb57029a2f9c5c68bf10f162e94711881911fa3b8c14d8dbd19d60dac25b403180020bca011cd970f9636c200dc91b050e0d2c1a0844903363c8c45a40018046006c01883a50b9201d43e08bcd00ea006c0188187074a008c0008043013a1f045a587b906fa3c341e2831905b6042c5b44075803600c41d285c900022f2402180010062061c0118075013b3bfc3dc4075968e01d478687b880eb308c5b28f3d05b500c600082f90047008c00d83b30b9201d401880010086027410a8107166a2efc5c48165178101d6018800101ba2f22018c01b0002010c018855b0046061c03a80a11dfe08540838f0d01c2030479e8c13180e05945ca40a18086000400d8031004601d405080cd0145028600d8023030e010c000803100ea1f1c4698bdf0ab60e640948c1b08ea07ac31f4075830e01d477f8f0d01d501d60c382b109c201d419493911aba1d5c25e80cd1d5217cc29f8535068600ac34c80a10172115c138830309b902e6270859f10a2145c1fd81548143303460c8c3705262e6a03acb6517ba0e64094868d1832206c3f080ef17fd008e00d80010086008c19c8215020e0aba011c0310ab6006c00080430afe008c10a8107181a11645cd83c7183216dc406865f118635142d38517184500c600d804300621f343e38b39030e2d2477f8215020e3c34637846b05f602e2018c00100862d1a00dc01b00ea00040188bc90f822f32042c2c518b900c601880a11e1a010c018801b014202143e08b4b1dfe000416d8c27030e3cf45b4408580620284786803101423bfc021800100362d1c01882db1846061c04240cb869e1f1c3e08db6814300043dc801b803600c4786801b0062320425e800101421f1c4698b9d06fe2ed2050c0010062006c25e93910d3632044698bb317363064109839d1c46031c40e8813108609ca00dc07500362ee400d803100ea000402180a11dfe2cd42ad80a7072e01d45e48467178604a428b863f08ea2f02050c01b00ea000404ecbc90f8e2f2a00dc03107520004021809d003602846b787c71ae208d466340a181423bfc5998b511e7a2eb2050cbb30f8e2ed200dc09d00620ea4000804301423bfc11a801b188a03062ad857f17ba2f5c28b8e4b02aa203438a88c31d1e169c2bb847b17a5006e597801b16990286270809d028200c400080430196075475f80a106c20e5c14d80c10f8e2d240a58b67173a04a4346828d0426153a060c29b06c215fc5a38b9b186e2d94113812901823cda065cb8101471f1c5c140a197ba1f1c5ef409d830e00c601887cd0f822fcc021802300621f3459c8001014202749c8869b174a028c1328be517ce05d45ab40a3971a058c5f384fb16ad0276270859f174a032c39080a3013a2d5a065cbcf171a058c5f3823b16ad02860218023006201d400084e1031641143a9882f0f9a01d42cf82af044a4fb42bb80a3023a08043d0876d0ed644b436e912a8063008c000804301962d1c17c803119024e4434d8bb3014209945b28163173613ec60c40a196ca11e40578c0c806302843908935006224a42b78bb317ba058c5cd83ad1819028605080eb88fa2d92050c55b0afe00c4822882f0ea6308c28b8e4b0142203438a88c30b4e4fb43d0857708b1032e0008bee818b13f469d40b39c2213f46aa40a18a2e055203dc7cd18b631d462080af0be2099403d84fb18a902762ad857f013a0f9c05084750166169a050cdbb1bae3cf46ca409d8bb6) (ReplayFast.packedGroup 6 0x544335886b0d661adc1ad8217006e47542a9809b275e03b405e812f0c920b8424d8271088e1dc40d3412f82ce042426584c10875026e35b86b30aa6085c326821b041a026c09782070e01086e198824d0c9a1adc35985530d7220c4029808f1a6e196c1048ccb0202086c52b8775063e3d4a10dc271042305bc00540d3831214a406941998342505a01cc189037e00e407740d3831206fc07781990073034c2138187011e00e20ccc189037e03bc8ea80370302034441893450332019c045830504220fcc69b87d329760cc40ab8234842306240df864d01dd06668ea803702ce06240df80ef030e023c1f981988417042401b40dd89e214bc27740b38662451201bc03717c6064c06e4037841600dc0598211174e002c5ac8265171e06a45fb420b841600de1208c0301ba00dc293821a8487149410d403784862ffc10880dd0b2a02145d38c0100161e2c1ca8189171e2fdc01b8b58842303741218847042208540054249890e0782121c241180506d634281b484831f0c5ff80850f7e300211dc48b0c85089629b91a6810b1e5c0f5848b010a089437e42358476447a110c189011d0216042808e82af03ac089810f02ad06160a0802b00ce0cac0454085846a15b411081850b6602140054235846a1bbc3bb88f48477448c202911c846b088438082258d02002a110c48b011d086e005856b090e1172108cbff04171f2460040379c46207c063814d02da13f401b8bd083ff107c32c82cc83fb0fc441383ee833b1b5c0ce86e70dc248320fcd29d0c16048c261841b07e107c63e480ee819b0da41b980cc83d7023c07041d9910202aa0e7d0670d5e41520b3c16703b2073c84341e58326032c19381d703ca0c8c1d283c5065a0d0c1a2818708720d5406f820d040a180c0e2875d0055079619481e483cf00ac04541e587560f140c98343061e075c0654091812237e20f1c6870da507862c98525115d07660b381cf081e42220e7c413082249720b3d08524a21054929405d890e0172096cbf117761c6c5f44109825a0d5c0fe8108825b0d5c91a8407211103060b380c1073a04b20e3c491118907069cc89010c5604aa0dfc08f0d96061c22f41bb81c21eec083411b82ba0a340b140b38312023c05987c9030e046a09ac5cb026906e697581e2836b121438041b18f0a43640d2c64b03f1068e0ae80c702c9068630086070e01067636886d70db61bac942419b816e113c21e82ea82b34e6497481588333193401c418b8b9e02aa0bac0b70d0a12242274001800209ea047c001011d05ce00088ca82e3000415941678002201a0b2c00116c5058e0008b9882bb00045d84157800230820aac001195905260008c9282730004645412d8002327208fc00117d9046e0008dca822f000469c411380022f1a086c0011851042e0008bda820f000461a40ef800230c2075c001168903860008c3281bb00045fe40cd8002350a065c00116fd03160008cbe8187000468840c1800235da05cc001182d02d60008da881670004701400b8002002a057c56b1071029e6f287bb1bc5028e3c98795015102861d98908813b0d049a1409190c608b411890a680bb15ac02e40858d020954476815713b901ee15082ab00f60684203924280f7104c7d24075800233da02ac0011905012e17186e280871d443a54031829a0dbc3c5829b067e0162013c16f0152192437d4025816e1b3a011c39304b9006e5c48bc116a606a45e44013857a0022007c067027d000600d8023000200940258333004e061c0c680dd0062032c042837d1dfe004c132855b1d2e1e9c0218647014e081c0f08075041e196c096800f0372035c02a80ed08d2169c46092951c460fa203ac0010036012c013802501ba008c01880cb002609941be87a70666191c1038633046a0e343ac8eff00860634042855b0aee061c0d185470a820154289812500ea11c423a8da080eb18fc1f440318036012c06e818d030e00040138333004a008c03a837d1dfe004c1328f0d1d2e1e9c0218647040e0784018820f0cb604b400781b901ae01ec076855b08d2169c461880d1c962d7c5d68bf90856304a018c0010036012c01380750026099406e837d0f4e0ccc32382070c6608d41c687590046009477f80431d2e3c342bb818d030e068c2a385410372144c092807b0ab602441f1817310322034793863908e200c2048c55b0296169c31f88c305b62d445a7894716d101ee06e8b4b0f1a030a03ac02500461ee202acdad0f8236aa025c02500462332021c2e90f8224da018c10f1825009600080230036009c7ff80dd036a006c00080271ffe063424480250c9a225c69b867d066603740cf82070dfe18b421a8187004606e404888d70862010c08b4025803600040138fff00462352000c0230002009461787c118550096011801b0002167c0128fff030e3bfc65881d9183e30245e2818d168625245fd40258046000419d40238036000424683a9004a008c00d848d00020f22011c01b00460ea424680010b3e12241f285c90066067c0ce8b7c8047006c1d4848d0002008c01283c88047006c1d4848d000230240118025846a2df2011c01b091a167c1d485c9006600045ec8bc5182a06345a18c2d030e2d840118baf09760a4c5cb402387321e2c14d836d029630540128e23015e2e5c40c881b0d36047c3eb8859039e)))) (q (q (ReplayFast.packedGroup 6 0x31c02c4033884a002c0c9821d0ad6121c22e85150b2a13940008033182a2e4c5d58c13046604a41458213103a34b4421874104d61a6c0954033806601765d781c7175900ce0638e23103a210c019828b006b2e5c02c8b94806709b4134869b0d42084c11d8b9a8037002c0608029031e064c2438001084a05045ab8b4f16aa2d44596828b169a006c11d864d006647c48fa8cb5018641ba00dc14b16ba2d3c5b287c901a22d9c7f680b5047e006a019c48700f202ac8a391b30e9a0bd48fe40298b2a002c0c7848709ca064c0008425028209941ca80b7033619e434581e9025624241a58341069a091c21e805d0a8e107406093ed045e18b410580df00520f2c0198035012616f40748ba50f922ed201ac0a717b900a69578035005100ce5b680c716f1009609b810f0286058c0a2815d04260594000810d011e038403b83a90b92044c05c81a3004a042c019809080ef047c03b811302ba023c070821302ca000408680b90346009408583fd272101de0ae828b011e03841b9878b04260594000814d00ee03bc1b380b90282042c0b981a3059605ac05980ca828b002c1f280908287043c005826501c2050c1a0834d0752047ca4d81f08287002c13281430196075422f414382ea1bdc10c8489053e07647224137821e062400583b5037e03bc0e982190912062a087c07d16d20624083407d801601f45cf81070ad6121c05b810f18721a1419081b508a2188420d86c9053e06f2087c14317e601f45cf800b04ca186203ecb8502862fcc03e8c3b021e1f2461c410f8286043c5db813717e5043e0878107001612140b4870f0c9a149c3218d37185e225c35b867d22ce08f45f081410252455c8ac803122b5043e0a18bf3021e2edc09bc28b0426041c00584850c861a6c11c410f984e041c0058485183a163c38786431a6e30bc32a86b70cfa124411e8be102521a3440d87e1018a13aa03ec07d010a30e203ec00b020e063c2438c1d028a2edc0a18bf3052202d404181e1179a30bc2558be1026e0cac08e810f00fa034488f4145810a30e40d48c1c8287064c083413b861a0c4c1a1875b095903fe3e18be6801f076c32385d50bae17ec19583d101fe00ac00786cc82731f0c5d2410f984e043c5a541379d1a02d46a28df70a4e1cbc38682e50cea0d0c0f182f10611020e0478139063202d45b781371dfe020c786819116f61c545b88f03165d04de05a808517022dcc09b83348273002c05a8265010a2e045b58487032606240f08b73052204dc5be8b4d028e2dc40a08129228904de21287c31709027604e92bc8263402c7d68144815b083410792e9015904be8f880c920dd046e006941680b3163c0628491025222cc02c40a798563ce409490c880eb046c05387c300e9046e70f85031bcd045e0d092b88213120400140f98f121e1c07c86fe82030de42e4834d2936002a07cc70704bd039e02381fc806f102c01b40d3881200da068c473006d033e2038036819b101401b40c9882200da062c519006d030e20980368063103c01b4025873200c2003c025000d030600081c08103177404040bd8c024d6205ac0e7011d026e04a813a80eb140c70d405581163922000c2430001013e2018036800353e402780010122067c005404f891a047c0b1815d0c6a0d1c34d816509fa02e2000c599091a334c121809b06320cc419280b5123653c439c8635009e07ac1a382870efa1ac41a0834d0152015406680750182000202ad49b07a6093a000c001077e21bc94a805502ba388c06140018002031205ac243012102b621e820a81370a1c1a0834b068e090c669875501361e04048891b060d026e3108f8501521ac40484093979e1f245ef409180ee03ba044c22304ae0242014c089010e00a2033c06703cd022e00880190115007e00f801901ad01ee03d803680fb3ce40ac40778d96023c22f808f01c201dc1d480cb00fa0ddc668407d8d9606fc03b80cb011e123419981d500fa07949c888130be60afc0ee802b2706058c0df80930cc6046c0674093827202d408b81a9086d01f608981bf00ee032c246814102e63afc1b081d50666063407580b902ca04340b1810b0ace163c331839905361a3480382271032451447e82c11dc101de04781ba80e701f403990a9045a42f2039c22b0462464a00bc3b101a206240df80ef002e351c09b81310016122405680c9127e032a00bc189037e03bc00b80538912002a00bc0d1002e065c0c381890073023c070811f0f7e041a01ac11d020500760b38036802f00e404d807302860404974883101a605f40c08189037e03bc06883b102a2007496e828506b6087c00b803500a6193437d811125ad014e01b807303da4ebc2e5864501da04bc1f84035806e154c2648645060a4ebc0b34017843e00dc0398143020203e44188017006a154c3228305275e042201ac5ef017a03b40fd86fe803b00dc04d80730286040407c92e9031206fc07780d101a605f40a886b30d6e09dc6c185530c9a01dc07281f303ee0b7c00e85cd001500760c481bf01de0fcc0398143020203e441883b101a2014c00b801d0f0a0c7c11b83f0803b05f4263801d006a1e0200ec181030e06240df80ef011e03441d8815106be15441c5801d03fd01de076816700ee042426380930aa1026e41883b1031206fc07780d100a6005c069817d0302) (q (ReplayFast.packedGroup 6 0x32a02dc621004600c4300805301a203bc228841b0d7d001e03892fb007241cc0299093113a426c36d807101b6414c048800b084201bc0039099260a035c118909704a602ec02d829480df0304029803101b600e48399093113a426c36d800b00e2396472b80910222126421e94bb260a0a3c12980d2807301bc0008071113a4c1401c406f80a6007406d803124a247cc85c809724be0004377926100de088c1158419231d01be08691c700de3fc4290918f0d96193446f8253014a0a54931884928fa1de4985912109da487a068c0530c4219548d180a9014e0344057924c821b1b6c9af409781b6014c32f800b004601ee4ee8098806f014c097807b0006014c92a908524ae00dc8e2407b8192073c846905d03ea422a027c0b100465232018c031000100d603484cc8063013c005810d00a6039401a8ff50061013e029804f001500c6029803100f601ac04b408b81163522089c209041e0cac85f40d3a0a641840db9096819f0cac418405380a6000204bd4430dfd01fe92c9239019a499202cc049002e025a024ce2507da0c541f785cb00920072018c03100b1013e011844d0a82026201ac03500fe421c01a80cf246500c6027803101a5013e929804f2469043606080ca81a70164069923082170304011809880b348cc92880cd24b9001e02c8006815f02bc00340e781ce001a083c653000d0406090800681ff04c400340f9a5a2001a07bc23b000d03d6112800681df117400340eb908e001a074c115000d0386128800681bb0edc00340d1839a001a065c423000d031e45c80068183164c00340b98a4e001a059c525000d02c62b48006814f165400340a18b2e001a04cc5b3000d008e2b580068003003c01180070326001c00584870002043c04c80070d96012c3e181e117ce03dc06888328097178400d4001800e1b2c00086210326006c3d5800b090e15ac05086bf25d6196422880b127b635142f040178366001a000c0a7002e012c00091f88097001c0c980b30035005e312804a8003001c000800b090e02bc2c98ff50dda495a000c007014e002c2438001031e064ca75810f002e1b6400386cb0bc21f0c2928527016a08047fa811d2249005e00b920501671a7407f401781a203fa000c0070d96002c0538017090e001c310800b0ad6149c00080a10d7e4bac9ed86591f2102ae0c98006814f008c04c40a1800e15ac31081b88133001c08781930312026407f800b0d961f0c5ab81a90bc209945c64099800e064c09c40918312001a044c007084612140a74081831e001a02ec5b1000f024400380ca8073014c37f4007800e0ee401c4007800e00e60118038800f001c198808103d6022432f864d00a601740c6810104520ddc0e885c901d606ac41a86ff112e0d2c2b3869b01321c543ce8165017216ec0ae40998f020b743f8810519ae2034485881900ba05cc0838cb9029236740aa400783d6022432f864d023e0ccc0c680eb06ea159c04c87810f0e1c543ce89030fca335c0ab8523000d0266029864d0dfe022431482110e9e001a040c0990102047c19580890c9a014c0f284bd040e1bfc44b81df01ea1e043ab86c88103193402985d70102008c47040998142026402e837703290286754811e8133063408f4093825e47ca013c6490c8a096c1e682c7004d023e07282b88113014c69b407f8192013c83d4079912e03e202ec187023e017403bc0230f7e043a02ec22101c101662b5940a806f08b403f4035a462421401b9250806734743df8d1a80530e2c0a940258326001e04880330216001c0b180b9021a00a40ae8025069205941d381830b9203ac0e58112805300cc08583a50b92044c14d810d004a1d140038163005203841b980b90b0e063400b817102ca05cc01a869b02ee0e6c17e80bf1d3500d600584890dfe193406540338052038400380b900660244101800b031a12240c38165073a03ac2b3814b02c6084c08983730f16002c7118819101a23f43eb816102be026415a82bb0f3a032c32f8327011100ce0f2815c8053002c7ff809080471eac00d40078122001c005400f8046003c00d80290bc203bc124800a801f006c60c8c2b16ca00a45f7800b0bc23a341328083016a2e6c5e481ad17ba00cc3a087ad09fa2ecc1d581d7001e049c7654033805217840418bef016a2f240d68bdd0656002c746858f072616e45d983ab03ae04ec0928cb91036207c3f0891109e603743d784910a2a1a6c61187990e5e0bc40d84029832603ba011c18901dd006e0878137004a00060058487003602843a0800b108e08542ca84250ad6000422e84e50a2a00a40c9802317d62f3c5ab84f517d1008e3e4802280532f745b28c2b09ea308a011cbdf16ce008c61684551849006e014800b0ad6121c22e85150b2a13940c98001084a0504060801b006622645bc803517462ebc02c8129228500d62c78193043a388c40d87e1006a2f3c5c58bd917ae13f424884e8806b388c40e8843018e016401a821304d231f45b94033884a002c0c9821d0ad6121c22e85150b2a139400080770066016460a8b9317562f9c6098233025234b494a82ef0859016602e80c7006a01e45f5805917d101e6711881f018e053414581c902da0bb47824077979e2f545c58ba309fa06a434d823b17b900ce2ca800b090e13940c9800100662fac5d28be717d2) (ReplayFast.packedGroup 6 0x174003877d005202e4000800f00361dd400887ad24ae02cc012843d010a52ec006800b002a082408980270fbe07bc050817e802701440cc400f91ba1c02005c05d000e1df405980cf0055001e02e8007000202143268b8300ee0004003864d003d00263df803e800f02cc00380ab017200c400d80830029001e00d80b3015600840058f39000e2fac2c480b917d21244004851501ca03e40008417010a2fc427588ab0fd2052c0a680c6800f0084003803280130084011806b00660024003c3bd000d00260078021004601ac0058065006601a402b80ab0172006400b80e5010e011c00483950da9002605980130011006600c80b901023522009c2b1020a4e340ad926728624722007c021004601ac0198065001a002c05580b3017200b400780b51d1a09943a38bbb038a004c00b402381ca0084059800b25f600cc227801b024a02ac05c85150002021434280810122001c37f83bd0d362fa45f88beb1672008c24881ab01aa0ffc02180611776184c1224049a2ae01248a94047810201740198017000e0ef4100402180020214010805d017202ac0598199008e00c400a801a801f006c3e1800e8043006c0558001010a0082024c0cd22b5010e1ff83128073422431d88d126164d3401d90750ef6423a01bd12320ae030c88f40118022499a015c0b9006e02cc048802b0332000201bc037012202cc0334017802e447a01bcf41041500ce019921c806b459c37f4007800e479406691f48067485406692208063014c056402f81020472016c025009500a605980b925f64e642e5811a802f448c066911c80234244061925a800f014c8f8400580a600c400280470022001c280804907e221d405880e50e0202640538117002d001e0188053000a039405789dd0c0e004400080790022014c057800500021bfc34d80e501ba029c08780ab0122001c00a80278656008c3df8b67006630b2011cb5717d6027c5e7401d80d2213200bc005000e3ce40088053033a092c0398b9a802300140088621006245d400b8053004603bc97580bd2576023a00bc02300a61bbc04c80e513b900460008053006200148ba802301de024400880bd015603dc042808104fa01547d48741002e043c00e87bf17ce16e45ab401d96ce16e460d4017806200140299175008e00d406f8283010a02ac01180ef021e06bc5d240118062001405e917500a6004429f831f002e0004392825b0df9005e0088031000a45d400b86ef01ca1ea200bc621006200148ba8011014e1504011805325d64eb2008c031000a02bc8ba4007800a0304018800700a6005c0028031008e020400e9417027a172c008401d893203f2008d4490201001e05780e6800b00c4029800501da01340168007282e4f6c2e5801d27320304057400780a600140768031009a00b405b804f280a024401c80ef1a8a0044014802f1fea001c0008d370dfa1a6c0138c7b021e1efc0e1402780a600c400280ed280a1bf434d8d45009e03bc048802705ca043c3df8b670067027c5ef402f8062014c00280ed280a00e400e91670df60002016c059227a0072014c0010062014c00280ed280a34dc00fc0ab16e5004601c80ab17d600e4029800501da00c4a028d45009e03bc05580751a6e00ca003c053012500160188053000a016408586ae800b00c4029801d0c02001c06d8091015600140058011282e0a3c00080dd01d6043c00f80c5184a1efc5f4401f97d61efc6164011801600bc03780910052007c0408031001600441f580b1005a126c7d481190e4a1362016c0530062024400380050016004405580db003a04bc02d802d005e00dc02180290c0202a4313806d040a00047ab8b6d16d62de45b980e901c601f2036c0310c0202a412d86270d2202d46fb8647056e0cd2021c02f0086002a01bc03107d6116c7d48037008719c4000403780a600740d293f8805f014c00580db016201ea014c0ab0122020406d800700a6007400280310016016c008802d07d6180405f83c1054a010ca3e80fb21a200a48d7802f006e027422d402f8022024406d8053003a0014018800b00b600b41f583c1008603ec017947d21a201c403680dd000101c6005806f8d0a0002036c0530016007412d8134805f014c06d801d00620244002800b07d60f0402d8011005a010c07d947d21a200ba014c62704ea09e405182b91046078c0144043893a014c00e810306960d4c15682810c4e00be15c816f000100b605880310c0201b40a09383027e0a9c24e84d9005a189c0eb864f05ca0222016c77908c1004605880db00a600740188091000a002c02d8623002201b40a09383027e0a9c1d5830b093a0a0426c821f02450046029801d0122002c06d80ab0022007c00080dd01d6043c010c64d002b2e0c3df8b72802300c40298007000a002c1f580810022046415883c1098a51f400e84a301b6016c09780ab00021bf4311816f0d0a1c0c00a80c924b242dc01684330c9a042200ac0bf20b219340218773138a008483a82ed039d0046029800b003a1dac07a831e800b00c4029801d0c02036c04880c100de02c407081070932188c03680a3000a154404a802f002a00441f593a302f60c2c04d4015818202c424c8551012a01b409981f9002a03fa037c053003a030401880af1c4900e60298016800f001c01c908680b7014c02d86ef13ba))) (q (ReplayFast.packedGroup 3 0x2c02e807f0bda082c00086cb0eea02cc00680cd24b647c430b863b11a2233c98586c70006471403184cf009243b40bc818480070364309911f0076000a006c20b2476479430b85ed0c762344467930b0d8e003400e80df237e133c875400d8082011485a94772301002e02e80070eea02e43be8001001e00a4008800b087a1b2c3bd8013002a185c847905d0bda00e400640158002002c014805d000e004c3be80b9001e1dd400880850ef6427c004c007016602e4004401380ba001c3ba80b90efa003c00880850ef602cc06192650013009400d801506620cac004812c801b004c01b400b800e1df402e80010e02) (q (ReplayFast.packedGroup 2 0xd4005805d000e1df4105800f0092003400b80030ef601fc05c8009002200f425980f101be039487890bb00be023421480f310f6256c2cd4011800e1df400580032469003e00380b301220612004c0070efa002c02e80010ef601fc04287750012496a006c007017200bc19880810115000e003877d0ef6) (ReplayFast.packedGroup 0 0x5000e01743be80b30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37395 : (runProg 6 (evenMask 217) (s37395,get4 s37395 0) p37395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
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
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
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
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h35 h64 h72 h76 h80 h88 h100 h103 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37395 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R Z6588 u35 35),(R u1 Z3 1)⟩,⟨Z1031,Z4362,(R Z7661 u88 88),Z1031⟩,⟨(R Z1817 u103 103),(R (R (R Z5019 u12 12) u76 76) u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2551 113),(R Z5773 u100 100),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3637,Z6842,(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1196 u88 88),(R Z4523 u103 103),Z7825,(R Z1196 u88 88)⟩,⟨(R Z2053 u8 8),(R (R Z5198 u20 20) u100 100),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2774,Z6058,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z447 65),Z3876,Z7186,(R u65 Z447 65)⟩,⟨Z1395,Z4680,Z1395,Z1395⟩,⟨Z2230,(R (R (R Z5374 u20 20) u100 100) u103 103),Z2230,Z2230⟩,⟨(R (R Z2892 u88 88) u128 128),Z6244,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z4120 u12 12) u76 76),(R Z7522 u35 35),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1532 93),(R (R (R Z4948 u12 12) u20 20) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2384 45),(R Z5546 u100 100),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z6450 u88 88),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3467,Z6632,(R u65 Z29 65)⟩,⟨Z1091,Z4395,(R Z7699 u35 35),Z1091⟩,⟨Z1924,(R (R Z5037 u12 12) u76 76),Z1924,Z1924⟩,⟨(R u113 Z2602 113),Z5864,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z267,Z3708,Z6875,Z267⟩,⟨(R u29 Z1266 29),Z4552,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2122 109),Z5266,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2797,Z6102,Z2797,Z2797⟩⟩,⟨⟨Z510,(R (R Z4054 u12 12) u76 76),(R Z7258 u35 35),Z510⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z4718,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨Z2269,(R Z5410 u20 20),Z2269,Z2269⟩,⟨(R Z2972 u60 60),Z6276,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4212,Z7542,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1569 29),(R (R Z4966 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u64 Z2441 64),(R Z5613 u100 100),(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨(R Z3205 u128 128),(R Z6482 u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3538,Z6678,(R u65 Z62 65)⟩,⟨Z1128,Z4443,Z7744,Z1128⟩,⟨Z1963,Z5069,Z1963,Z1963⟩,⟨(R (R Z2653 u20 20) u60 60),Z5978,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z314,Z3758,Z7042,Z314⟩,⟨Z1323,Z4599,Z1323,Z1323⟩,⟨Z2164,(R Z5323 u20 20),Z2164,Z2164⟩,⟨Z2835,Z6146,Z2835,Z2835⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4076 u12 12) u76 76),Z7321,(R Z561 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z4914 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z5457,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2999,Z6370,Z2999,Z2999⟩⟩,⟨⟨Z932,(R Z4272 u20 20),Z7592,Z932⟩,⟨(R u80 Z1638 80),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2497 49),Z5662,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u64 Z3272 64),Z6522,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3585,Z6799,(R u1 Z100 1)⟩,⟨Z1161,Z4487,(R Z7778 u35 35),Z1161⟩,⟨(R Z1998 u35 35),(R Z5138 u100 100),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2748,Z6012,Z2748,Z2748⟩⟩,⟨⟨(R u72 Z386 72),Z3818,Z7100,(R u72 Z386 72)⟩,⟨Z1358,(R Z4636 u103 103),Z1358,Z1358⟩,⟨Z2189,(R Z5346 u20 20),Z2189,Z2189⟩,⟨(R u64 Z2854 64),Z6194,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4096 u12 12) u76 76),Z7389,(R Z695 u16 16)⟩,⟨Z1500,(R (R Z4931 u12 12) u76 76),Z1500,Z1500⟩,⟨(R u45 Z2336 45),Z5512,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3038,Z6412,Z3038,Z3038⟩⟩,⟨⟨Z972,Z4319,(R Z7639 u88 88),Z972⟩,⟨Z1734,(R (R Z5001 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u113 Z2517 113),Z5737,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3333,Z6556,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3430,(R Z6596 u35 35),(R u1 Z12 1)⟩,⟨(R Z1038 u88 88),Z4374,(R Z7669 u88 88),(R Z1038 u88 88)⟩,⟨Z1832,(R (R Z5023 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u113 Z2555 113),Z5801,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3672,(R Z6850 u35 35),(R u72 Z179 72)⟩,⟨Z1200,Z4531,Z7844,Z1200⟩,⟨(R u72 Z2072 72),Z5236,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2778,Z6070,Z2778,Z2778⟩⟩,⟨⟨Z466,Z3881,Z7216,Z466⟩,⟨Z1405,Z4694,Z1405,Z1405⟩,⟨Z2236,(R (R Z5381 u20 20) u100 100),Z2236,Z2236⟩,⟨(R u113 Z2927 113),Z6250,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4152 u100 100),Z7526,(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1536 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2394 45),Z5568,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z6458 u35 35) u88 88),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,Z6640,(R u65 Z34 65)⟩,⟨Z1102,Z4407,Z7714,Z1102⟩,⟨Z1937,(R (R Z5042 u12 12) u76 76),Z1937,Z1937⟩,⟨(R u113 Z2612 113),(R Z5907 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3716,(R Z6950 u35 35),(R Z273 u8 8)⟩,⟨(R u93 Z1292 93),(R Z4563 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2145,(R Z5288 u103 103),Z2145,Z2145⟩,⟨Z2805,Z6118,Z2805,Z2805⟩⟩,⟨⟨Z531,(R (R (R Z4060 u12 12) u20 20) u76 76),Z7268,Z531⟩,⟨(R u124 Z1446 124),Z4731,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5417 u20 20),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z2978,Z6288,Z2978,Z2978⟩⟩,⟨⟨(R Z906 u20 20),Z4227,Z7547,(R Z906 u20 20)⟩,⟨(R u93 Z1583 93),(R (R Z4970 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2468 80),(R Z5627 u103 103),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3209,Z6494,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3546,Z6683,(R u65 Z66 65)⟩,⟨(R Z1143 u88 88),Z4455,Z7755,(R Z1143 u88 88)⟩,⟨Z1969,(R Z5079 u20 20),Z1969,Z1969⟩,⟨(R u124 Z2665 124),Z5986,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z321 u8 8),Z3764,(R Z7059 u35 35),(R Z321 u8 8)⟩,⟨Z1329,Z4606,Z1329,Z1329⟩,⟨Z2176,(R Z5329 u20 20),Z2176,Z2176⟩,⟨(R Z2839 u103 103),Z6156,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z618,(R (R (R Z4082 u12 12) u76 76) u100 100),(R Z7335 u88 88),Z618⟩,⟨(R u93 Z1488 93),(R (R Z4919 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),(R (R Z5465 u100 100) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3021 u60 60),Z6382,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z953,(R Z4288 u20 20),(R Z7599 u35 35),Z953⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4987 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),(R Z5710 u100 100),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3279 64),(R Z6534 u35 35),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,Z6813,(R u65 Z117 65)⟩,⟨Z1169,Z4498,(R Z7788 u35 35),Z1169⟩,⟨Z2030,Z5146,Z2030,Z2030⟩,⟨Z2754,Z6020,Z2754,Z2754⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3843,(R Z7116 u88 88),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1363,Z4651,Z1363,Z1363⟩,⟨(R Z2210 u35 35),(R Z5351 u20 20),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u64 Z2858 64),Z6202,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z724,(R (R Z4102 u12 12) u76 76),Z7496,Z724⟩,⟨(R u29 Z1504 29),(R (R Z4936 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2356 109),(R Z5524 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3051,Z6420,Z3051,Z3051⟩⟩,⟨⟨Z984,(R Z4332 u100 100),(R Z7645 u88 88),Z984⟩,⟨Z1755,(R (R Z5005 u12 12) u76 76),Z1755,Z1755⟩,⟨Z2522,Z5743,Z2522,Z2522⟩,⟨Z3351,Z6564,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,Z6608,(R u65 Z21 65)⟩,⟨Z1042,Z4380,(R Z7679 u88 88),Z1042⟩,⟨Z1836,(R (R Z5028 u12 12) u76 76),Z1836,Z1836⟩,⟨Z2574,(R Z5819 u103 103),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z226 65),Z3680,(R Z6854 u35 35),(R u65 Z226 65)⟩,⟨Z1216,Z4538,Z1216,Z1216⟩,⟨(R u45 Z2084 45),Z5246,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2782,Z6080,Z2782,Z2782⟩⟩,⟨⟨(R Z483 u12 12),Z3885,(R Z7227 u88 88),(R Z483 u12 12)⟩,⟨Z1409,Z4703,Z1409,Z1409⟩,⟨Z2240,(R (R Z5392 u20 20) u103 103),Z2240,Z2240⟩,⟨(R u113 Z2939 113),(R Z6258 u35 35),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4190 u20 20),(R Z7533 u35 35),(R u80 Z819 80)⟩,⟨(R u29 Z1555 29),(R (R Z4957 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),(R Z5598 u100 100),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6466 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,Z6656,(R u1 Z38 1)⟩,⟨Z1111,Z4419,(R Z7733 u35 35),Z1111⟩,⟨Z1946,(R (R Z5047 u12 12) u76 76),Z1946,Z1946⟩,⟨(R u113 Z2616 113),Z5954,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3729,(R (R Z6973 u35 35) u88 88),(R u72 Z286 72)⟩,⟨Z1307,(R Z4576 u100 100),Z1307,Z1307⟩,⟨Z2154,Z5302,Z2154,Z2154⟩,⟨Z2815,Z6126,Z2815,Z2815⟩⟩,⟨⟨Z551,(R (R Z4066 u12 12) u76 76),Z7307,Z551⟩,⟨(R u124 Z1454 124),(R (R Z4906 u12 12) u76 76),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2307 45),Z5427,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z2985 124),(R Z6356 u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z922,Z4239,(R Z7567 u88 88),Z922⟩,⟨(R u93 Z1593 93),(R (R Z4974 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2479 80),Z5641,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3258 u128 128),Z6502,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,Z6696,(R u65 Z70 65)⟩,⟨(R Z1147 u88 88),Z4468,(R Z7769 u35 35),(R Z1147 u88 88)⟩,⟨Z1974,Z5093,Z1974,Z1974⟩,⟨(R u49 Z2682 49),(R Z5996 u35 35),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3794,Z7087,(R u72 Z334 72)⟩,⟨Z1348,Z4615,Z1348,Z1348⟩,⟨Z2180,(R Z5333 u20 20),Z2180,Z2180⟩,⟨Z2844,Z6178,Z2844,Z2844⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4087 u12 12) u76 76),Z7348,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1492 93),(R (R Z4923 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z5479,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3029 124),Z6392,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z959 u20 20),(R Z4306 u20 20),Z7614,(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z4992 u12 12) u76 76) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),Z5719,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3317,Z6540,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,(R Z6821 u88 88),(R u65 Z127 65)⟩,⟨Z1173,Z4507,Z7799,Z1173⟩,⟨Z2035,Z5161,Z2035,Z2035⟩,⟨Z2763,Z6034,Z2763,Z2763⟩⟩,⟨⟨(R u1 Z408 1),Z3855,(R Z7139 u35 35),(R u1 Z408 1)⟩,⟨Z1370,Z4659,Z1370,Z1370⟩,⟨(R Z2214 u35 35),(R Z5362 u20 20),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z2869,Z6212,Z2869,Z2869⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4107 u12 12) u76 76),(R Z7502 u88 88),(R Z746 u16 16)⟩,⟨(R u29 Z1508 29),(R (R (R Z4940 u12 12) u20 20) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),Z5530,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3086 124),Z6428,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z1017,(R Z4340 u103 103),(R (R Z7652 u35 35) u88 88),Z1017⟩,⟨(R Z1761 u100 100),(R (R Z5010 u12 12) u76 76),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2526 49),Z5749,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3357,(R Z6574 u35 35),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,Z6620,(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),(R Z4384 u100 100),Z7693,(R u93 Z1076 93)⟩,⟨(R u45 Z1873 45),(R (R (R Z5032 u12 12) u76 76) u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2579 49),(R Z5834 u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z247,Z3689,Z6864,Z247⟩,⟨Z1254,Z4547,Z1254,Z1254⟩,⟨(R u109 Z2110 109),Z5261,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2786,Z6088,Z2786,Z2786⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4049 u12 12) u76 76),(R Z7235 u88 88),(R Z506 u76 76)⟩,⟨Z1413,Z4708,Z1413,Z1413⟩,⟨Z2244,(R Z5404 u20 20),Z2244,Z2244⟩,⟨Z2964,Z6266,Z2964,Z2964⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4199,(R Z7537 u35 35),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),(R (R Z4961 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2420 109),Z5603,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3169 64),(R Z6474 u88 88),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,Z6664,(R u1 Z42 1)⟩,⟨Z1118,(R Z4432 u100 100),(R Z7738 u35 35),Z1118⟩,⟨Z1956,(R (R Z5053 u12 12) u76 76),Z1956,Z1956⟩,⟨(R Z2649 u60 60),Z5962,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z291,Z3738,(R Z7002 u35 35),Z291⟩,⟨Z1316,(R Z4588 u100 100),Z1316,Z1316⟩,⟨Z2159,(R (R Z5317 u20 20) u100 100),Z2159,Z2159⟩,⟨Z2822,(R Z6136 u35 35),Z2822,Z2822⟩⟩,⟨⟨Z557,(R (R Z4071 u12 12) u76 76),Z7315,Z557⟩,⟨(R u29 Z1474 29),(R (R Z4910 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),Z5438,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2989,(R Z6365 u35 35),Z2989,Z2989⟩⟩,⟨⟨Z926,(R Z4258 u20 20),(R Z7573 u88 88),Z926⟩,⟨Z1606,(R (R Z4979 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u49 Z2492 49),Z5654,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3263,Z6510,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R Z6770 u35 35),(R u1 Z89 1)⟩,⟨Z1154,Z4479,(R Z7773 u35 35),Z1154⟩,⟨Z1981,(R Z5105 u100 100),Z1981,Z1981⟩,⟨(R u113 Z2719 113),Z6004,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3800,Z7092,(R u72 Z380 72)⟩,⟨Z1354,(R Z4627 u103 103),Z1354,Z1354⟩,⟨Z2185,(R Z5338 u20 20),Z2185,Z2185⟩,⟨(R u64 Z2849 64),(R Z6186 u88 88),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z688,(R (R (R Z4092 u12 12) u76 76) u103 103),(R Z7363 u35 35),Z688⟩,⟨(R u93 Z1496 93),(R (R (R Z4927 u12 12) u76 76) u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),Z5497,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3033 124),(R Z6404 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z968,Z4313,(R (R Z7634 u35 35) u88 88),Z968⟩,⟨Z1725,(R (R Z4996 u12 12) u76 76),Z1725,Z1725⟩,⟨(R u113 Z2513 113),(R Z5726 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3324,Z6548,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,Z3620,Z6835,Z141⟩,⟨Z1191,(R Z4515 u100 100),Z7808,Z1191⟩,⟨Z2042,Z5176,Z2042,Z2042⟩,⟨Z2770,Z6048,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z434 65),Z3868,Z7174,(R u65 Z434 65)⟩,⟨Z1382,Z4672,Z1382,Z1382⟩,⟨Z2223,(R Z5369 u20 20),Z2223,Z2223⟩,⟨(R (R Z2888 u88 88) u128 128),Z6224,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4115 u12 12) u76 76),(R Z7508 u88 88),(R u80 Z755 80)⟩,⟨(R u93 Z1528 93),(R (R (R (R Z4944 u12 12) u20 20) u76 76) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2364 109),Z5538,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3093 124),Z6436,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z1024,Z4351,(R (R Z7656 u35 35) u88 88),Z1024⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R (R Z5014 u12 12) u76 76) u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2531 49),(R Z5757 u100 100),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3378,(R Z6580 u35 35),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R Z6590 u35 35),(R u1 Z5 1)⟩,⟨Z1035,Z4364,(R Z7662 u88 88),Z1035⟩,⟨Z1829,(R (R (R Z5020 u12 12) u76 76) u100 100),Z1829,Z1829⟩,⟨(R u113 Z2552 113),(R Z5781 u100 100),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3639,Z6843,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R Z1197 u88 88),(R Z4524 u103 103),Z7827,(R Z1197 u88 88)⟩,⟨(R Z2056 u8 8),(R Z5203 u20 20),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2775,Z6062,Z2775,Z2775⟩⟩,⟨⟨Z455,Z3878,Z7202,Z455⟩,⟨Z1396,Z4687,Z1396,Z1396⟩,⟨Z2232,(R (R Z5377 u20 20) u100 100),Z2232,Z2232⟩,⟨Z2893,(R Z6246 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u80 Z806 80),Z4123,Z7523,(R u80 Z806 80)⟩,⟨(R u93 Z1533 93),(R (R (R Z4950 u12 12) u20 20) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2385 45),(R Z5547 u100 100),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z6452 u88 88),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,Z6634,(R u65 Z30 65)⟩,⟨Z1095,Z4403,(R Z7700 u35 35),Z1095⟩,⟨Z1925,(R (R Z5038 u12 12) u76 76),Z1925,Z1925⟩,⟨(R u113 Z2603 113),Z5865,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3710,Z6876,(R Z268 u8 8)⟩,⟨(R u93 Z1281 93),(R Z4556 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,Z5267,Z2136,Z2136⟩,⟨Z2801,Z6106,Z2801,Z2801⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4055 u12 12) u76 76),(R Z7259 u35 35),(R Z511 u76 76)⟩,⟨Z1440,Z4719,Z1440,Z1440⟩,⟨(R u124 Z2271 124),(R Z5411 u20 20),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z2973 124),Z6278,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z883,(R Z4215 u100 100),Z7543,Z883⟩,⟨(R u93 Z1580 93),(R (R Z4967 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u64 Z2447 64),(R Z5616 u100 100),(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨(R Z3206 u128 128),(R Z6484 u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3540,Z6680,(R u65 Z63 65)⟩,⟨Z1139,Z4447,Z7748,Z1139⟩,⟨Z1966,(R Z5074 u20 20),Z1966,Z1966⟩,⟨(R (R Z2654 u20 20) u60 60),Z5980,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z315,Z3759,Z7045,Z315⟩,⟨Z1324,Z4600,Z1324,Z1324⟩,⟨Z2170,(R Z5325 u20 20),Z2170,Z2170⟩,⟨(R Z2836 u103 103),Z6148,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4078 u12 12) u76 76),(R Z7323 u35 35),(R Z562 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z4915 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),Z5459,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3011,Z6372,Z3011,Z3011⟩⟩,⟨⟨Z933,(R (R Z4273 u20 20) u100 100),Z7593,Z933⟩,⟨(R u80 Z1644 80),(R (R Z4984 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2500 49),(R (R Z5664 u100 100) u103 103),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u64 Z3273 64),Z6524,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3589,Z6801,(R u1 Z102 1)⟩,⟨Z1164,Z4491,(R Z7779 u35 35),Z1164⟩,⟨(R Z1999 u35 35),Z5139,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2749,Z6014,Z2749,Z2749⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3823,(R Z7107 u88 88),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1359,(R Z4643 u103 103),Z1359,Z1359⟩,⟨Z2193,(R Z5347 u20 20),Z2193,Z2193⟩,⟨(R u64 Z2855 64),(R Z6198 u35 35),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z696,(R (R Z4098 u12 12) u76 76),Z7390,Z696⟩,⟨(R u29 Z1501 29),(R (R Z4932 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),Z5516,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3042,(R Z6414 u35 35),Z3042,Z3042⟩⟩,⟨⟨Z979,Z4326,(R Z7641 u88 88),Z979⟩,⟨Z1735,(R (R (R Z5002 u12 12) u76 76) u100 100),Z1735,Z1735⟩,⟨(R u113 Z2518 113),Z5739,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3335,Z6558,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,Z6602,(R u1 Z18 1)⟩,⟨Z1039,Z4375,(R Z7670 u88 88),Z1039⟩,⟨Z1833,(R (R Z5024 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z5803,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3674,(R Z6851 u35 35),(R (R Z191 u76 76) u100 100)⟩,⟨Z1203,Z4532,Z7846,Z1203⟩,⟨(R u72 Z2076 72),Z5242,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2779,Z6072,Z2779,Z2779⟩⟩,⟨⟨Z469,Z3882,Z7219,Z469⟩,⟨Z1406,Z4695,Z1406,Z1406⟩,⟨Z2237,(R Z5385 u20 20),Z2237,Z2237⟩,⟨(R u113 Z2928 113),Z6252,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z813 80),Z4155,Z7527,(R u80 Z813 80)⟩,⟨Z1552,(R (R Z4954 u12 12) u76 76),Z1552,Z1552⟩,⟨(R u45 Z2395 45),Z5580,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6460 u35 35) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z35,Z3495,Z6641,Z35⟩,⟨Z1107,Z4415,Z7715,Z1107⟩,⟨Z1940,(R (R Z5043 u12 12) u76 76),Z1940,Z1940⟩,⟨(R u113 Z2613 113),Z5915,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3718,Z6951,(R u72 Z276 72)⟩,⟨(R u93 Z1293 93),(R Z4564 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,(R Z5291 u103 103),Z2150,Z2150⟩,⟨Z2807,Z6120,Z2807,Z2807⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4062 u12 12) u76 76),Z7272,(R Z533 u12 12)⟩,⟨(R u124 Z1448 124),Z4732,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2298 45),Z5418,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2979,Z6350,Z2979,Z2979⟩⟩,⟨⟨(R Z907 u20 20),Z4231,Z7548,(R Z907 u20 20)⟩,⟨(R u93 Z1590 93),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2470 80),(R Z5628 u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3211,Z6496,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3547,Z6684,(R u65 Z67 65)⟩,⟨(R Z1144 u88 88),Z4462,Z7760,(R Z1144 u88 88)⟩,⟨Z1971,(R Z5086 u20 20),Z1971,Z1971⟩,⟨(R u124 Z2669 124),Z5990,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z323 u8 8),Z3773,Z7082,(R Z323 u8 8)⟩,⟨Z1330,Z4607,Z1330,Z1330⟩,⟨Z2177,(R (R Z5330 u20 20) u100 100),Z2177,Z2177⟩,⟨Z2840,Z6158,Z2840,Z2840⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4083 u12 12) u76 76) u100 100),(R Z7338 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),(R (R Z4920 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),(R Z5466 u100 100),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3023 u60 60),Z6384,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z954,(R Z4292 u20 20),Z7605,Z954⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4989 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),(R Z5712 u100 100),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3280 64),(R Z6535 u35 35),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,(R Z6818 u88 88),(R u65 Z118 65)⟩,⟨Z1170,Z4499,(R Z7789 u35 35),Z1170⟩,⟨Z2031,Z5147,Z2031,Z2031⟩,⟨Z2757,Z6022,Z2757,Z2757⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3847,(R Z7128 u35 35),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1366,Z4652,Z1366,Z1366⟩,⟨(R Z2211 u35 35),(R Z5352 u20 20),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2859,Z6203,Z2859,Z2859⟩⟩,⟨⟨Z741,(R (R Z4103 u12 12) u76 76),Z7498,Z741⟩,⟨(R u29 Z1505 29),(R (R (R Z4937 u12 12) u20 20) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),Z5526,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3080 124),Z6422,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z985,Z4334,(R Z7647 u88 88),Z985⟩,⟨Z1756,(R (R Z5006 u12 12) u76 76),Z1756,Z1756⟩,⟨(R u49 Z2523 49),Z5745,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3352,(R Z6570 u35 35),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,Z6610,(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),(R Z4381 u100 100),(R Z7680 u88 88),(R u29 Z1044 29)⟩,⟨Z1837,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1837,Z1837⟩,⟨Z2575,(R Z5822 u103 103),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z227 65),Z3682,Z6856,(R u65 Z227 65)⟩,⟨(R (R Z1222 u8 8) u20 20),Z4539,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u45 Z2089 45),Z5253,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2783,Z6082,Z2783,Z2783⟩⟩,⟨⟨Z491,Z3886,(R Z7230 u88 88),Z491⟩,⟨Z1410,Z4704,Z1410,Z1410⟩,⟨Z2241,(R (R Z5395 u20 20) u103 103),Z2241,Z2241⟩,⟨Z2942,(R Z6260 u35 35),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4194,(R Z7534 u35 35),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1556 29),(R (R (R Z4958 u12 12) u76 76) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),Z5599,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6468 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,Z6658,(R u1 Z39 1)⟩,⟨Z1114,Z4422,(R Z7734 u35 35),Z1114⟩,⟨Z1948,(R (R Z5049 u12 12) u76 76),Z1948,Z1948⟩,⟨(R u113 Z2617 113),Z5956,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3733,Z6987,(R u72 Z287 72)⟩,⟨Z1309,(R Z4583 u100 100),Z1309,Z1309⟩,⟨Z2156,Z5312,Z2156,Z2156⟩,⟨Z2817,Z6130,Z2817,Z2817⟩⟩,⟨⟨Z554,(R (R Z4067 u12 12) u76 76),(R Z7308 u88 88),Z554⟩,⟨(R u124 Z1457 124),(R (R Z4907 u12 12) u76 76),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2312 45),Z5432,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z2986 124),Z6358,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z923,Z4247,(R (R Z7569 u35 35) u88 88),Z923⟩,⟨(R u93 Z1594 93),(R (R Z4975 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2482 u128 128),Z5648,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3259 u128 128),Z6504,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,Z6724,(R u65 Z71 65)⟩,⟨Z1148,Z4471,(R Z7770 u35 35),Z1148⟩,⟨Z1975,Z5097,Z1975,Z1975⟩,⟨(R u49 Z2687 49),Z5998,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z340,Z3795,Z7088,Z340⟩,⟨Z1349,Z4616,Z1349,Z1349⟩,⟨Z2182,(R Z5334 u20 20),Z2182,Z2182⟩,⟨(R u64 Z2845 64),Z6180,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4088 u12 12) u76 76),(R Z7353 u35 35),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z4924 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z5480,Z2329,Z2329⟩,⟨(R u124 Z3030 124),Z6394,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z960 u20 20),(R Z4308 u20 20),Z7624,(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4993 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),Z5721,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3319,Z6542,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,(R Z6822 u88 88),(R u65 Z128 65)⟩,⟨Z1174,Z4508,Z7800,Z1174⟩,⟨Z2036,Z5163,Z2036,Z2036⟩,⟨Z2764,Z6035,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z414 1),Z3857,Z7148,(R u1 Z414 1)⟩,⟨Z1376,Z4660,Z1376,Z1376⟩,⟨(R Z2215 u35 35),(R (R Z5363 u20 20) u100 100),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2872,Z6214,Z2872,Z2872⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4108 u12 12) u76 76),(R (R Z7503 u35 35) u88 88),(R Z747 u16 16)⟩,⟨(R u29 Z1509 29),(R (R (R Z4941 u12 12) u20 20) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2361 109),Z5531,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3087 124),Z6430,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z1018,Z4343,(R (R Z7653 u35 35) u88 88),Z1018⟩,⟨(R Z1762 u100 100),(R (R Z5011 u12 12) u76 76),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2528 49),Z5752,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3359,(R Z6576 u35 35),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,Z6622,(R u65 Z26 65)⟩,⟨(R u93 Z1077 93),Z4385,Z7694,(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),(R (R (R Z5034 u12 12) u76 76) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2586 49),Z5858,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z255,Z3691,Z6865,Z255⟩,⟨(R u29 Z1255 29),Z4548,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),Z5262,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2787,Z6090,Z2787,Z2787⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4050 u12 12) u76 76),Z7246,(R Z507 u76 76)⟩,⟨Z1414,Z4714,Z1414,Z1414⟩,⟨Z2247,(R Z5406 u20 20),Z2247,Z2247⟩,⟨Z2965,Z6270,Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4203,Z7539,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1566 29),(R (R Z4962 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2421 109),Z5604,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3173 64),(R Z6476 u88 88),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3527,Z6668,(R u1 Z43 1)⟩,⟨Z1119,Z4435,(R Z7739 u35 35),Z1119⟩,⟨Z1957,(R (R Z5056 u12 12) u76 76),Z1957,Z1957⟩,⟨(R (R Z2650 u20 20) u60 60),Z5966,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z292,Z3739,(R Z7003 u35 35),Z292⟩,⟨Z1317,(R Z4591 u103 103),Z1317,Z1317⟩,⟨Z2160,(R Z5318 u20 20),Z2160,Z2160⟩,⟨Z2828,Z6138,Z2828,Z2828⟩⟩,⟨⟨Z558,(R (R Z4072 u12 12) u76 76),Z7317,Z558⟩,⟨(R u29 Z1476 29),(R (R (R Z4911 u12 12) u76 76) u100 100),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2316 109),Z5439,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2990,(R Z6366 u35 35),Z2990,Z2990⟩⟩,⟨⟨Z927,(R Z4260 u20 20),(R Z7574 u88 88),Z927⟩,⟨Z1617,(R (R Z4980 u12 12) u76 76),Z1617,Z1617⟩,⟨(R u49 Z2493 49),(R Z5655 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u64 Z3266 64),Z6512,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3577,Z6774,(R u1 Z90 1)⟩,⟨Z1155,(R Z4482 u103 103),(R Z7774 u35 35),Z1155⟩,⟨Z1985,Z5111,Z1985,Z1985⟩,⟨(R u113 Z2720 113),Z6006,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3811,Z7093,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1355,(R Z4631 u103 103),Z1355,Z1355⟩,⟨Z2186,(R Z5339 u20 20),Z2186,Z2186⟩,⟨Z2850,(R Z6188 u88 88),Z2850,Z2850⟩⟩,⟨⟨Z689,(R (R Z4093 u12 12) u76 76),(R Z7364 u35 35),Z689⟩,⟨(R u93 Z1497 93),(R (R Z4928 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2333 45),Z5504,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3034 124),Z6406,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z969,Z4314,(R Z7635 u88 88),Z969⟩,⟨Z1727,(R (R Z4997 u12 12) u76 76),Z1727,Z1727⟩,⟨(R u113 Z2514 113),(R Z5727 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3325,Z6550,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3632,(R Z6839 u35 35),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1192,(R Z4516 u100 100),Z7810,Z1192⟩,⟨Z2044,(R Z5193 u20 20),Z2044,Z2044⟩,⟨Z2771,Z6050,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z440 65),Z3873,Z7175,(R u65 Z440 65)⟩,⟨Z1383,Z4675,Z1383,Z1383⟩,⟨Z2224,(R Z5371 u20 20),Z2224,Z2224⟩,⟨(R Z2889 u88 88),Z6228,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4116 u12 12) u76 76),(R Z7513 u35 35),(R u80 Z756 80)⟩,⟨(R u93 Z1529 93),(R (R (R Z4945 u12 12) u20 20) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2365 109),Z5541,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 Z3094 124),Z6440,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z1025,Z4354,(R (R Z7657 u35 35) u88 88),Z1025⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R (R Z5015 u12 12) u76 76) u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2532 49),(R Z5760 u100 100),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3382,(R Z6582 u35 35),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3422,(R Z6592 u35 35),(R u1 Z8 1)⟩,⟨(R Z1036 u88 88),Z4367,(R Z7663 u88 88),(R Z1036 u88 88)⟩,⟨Z1830,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1830,Z1830⟩,⟨(R u113 Z2553 113),(R Z5795 u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3641,(R Z6848 u35 35),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R Z1198 u88 88),Z4527,Z7833,(R Z1198 u88 88)⟩,⟨Z2070,(R Z5206 u20 20),Z2070,Z2070⟩,⟨Z2776,Z6064,Z2776,Z2776⟩⟩,⟨⟨Z459,Z3879,(R Z7206 u35 35),Z459⟩,⟨Z1400,Z4688,Z1400,Z1400⟩,⟨Z2233,(R (R Z5378 u20 20) u100 100),Z2233,Z2233⟩,⟨(R u49 Z2895 49),(R Z6247 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4126 u20 20),Z7524,(R u80 Z807 80)⟩,⟨(R u93 Z1534 93),(R (R (R Z4951 u12 12) u20 20) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2386 45),(R Z5550 u100 100),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 Z3102 124),(R Z6454 u88 88),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,Z6636,(R u65 Z31 65)⟩,⟨Z1096,Z4404,Z7705,Z1096⟩,⟨Z1935,(R (R Z5040 u12 12) u76 76),Z1935,Z1935⟩,⟨(R u113 Z2604 113),Z5868,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3712,Z6878,(R Z269 u8 8)⟩,⟨(R u93 Z1286 93),(R (R Z4559 u100 100) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2138,(R (R Z5269 u100 100) u103 103),Z2138,Z2138⟩,⟨Z2802,Z6108,Z2802,Z2802⟩⟩,⟨⟨Z512,(R (R Z4056 u12 12) u76 76),(R Z7261 u35 35),Z512⟩,⟨(R u124 Z1443 124),Z4720,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 Z2274 124),(R Z5413 u20 20),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z2975 124),Z6280,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z900,(R Z4223 u103 103),Z7544,Z900⟩,⟨(R u93 Z1581 93),(R (R Z4968 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u64 Z2452 64),Z5621,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R Z3207 u128 128),(R Z6486 u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3542,Z6681,(R u65 Z64 65)⟩,⟨Z1140,Z4450,Z7749,Z1140⟩,⟨Z1967,(R Z5076 u20 20),Z1967,Z1967⟩,⟨(R u124 Z2659 124),(R Z5982 u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z317,Z3761,Z7054,Z317⟩,⟨Z1327,Z4603,Z1327,Z1327⟩,⟨Z2171,(R Z5327 u20 20),Z2171,Z2171⟩,⟨(R Z2837 u103 103),Z6150,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4079 u12 12) u76 76),(R Z7332 u88 88),(R Z563 u76 76)⟩,⟨(R u93 Z1486 93),(R (R Z4916 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),Z5460,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3018,Z6374,Z3018,Z3018⟩⟩,⟨⟨Z934,(R (R Z4274 u20 20) u100 100),(R Z7597 u35 35),Z934⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z4985 u12 12) u76 76),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2502 49),(R Z5671 u100 100),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u64 Z3274 64),Z6526,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,Z6802,(R u65 Z115 65)⟩,⟨Z1165,Z4494,(R Z7784 u35 35),Z1165⟩,⟨Z2001,(R Z5140 u103 103),Z2001,Z2001⟩,⟨Z2750,Z6016,Z2750,Z2750⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3830,(R Z7110 u88 88),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1360,(R Z4644 u103 103),Z1360,Z1360⟩,⟨Z2199,(R Z5348 u20 20),Z2199,Z2199⟩,⟨Z2856,(R Z6199 u35 35),Z2856,Z2856⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4099 u12 12) u76 76),(R Z7492 u35 35),(R u80 Z708 80)⟩,⟨(R u29 Z1502 29),(R (R Z4933 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2338 45),Z5521,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3043,(R Z6416 u35 35),Z3043,Z3043⟩⟩,⟨⟨Z980,Z4327,(R (R Z7643 u35 35) u88 88),Z980⟩,⟨Z1736,(R (R Z5003 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u113 Z2519 113),Z5741,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3337,Z6560,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,Z6604,(R u65 Z19 65)⟩,⟨(R Z1040 u88 88),Z4378,(R Z7673 u88 88),(R Z1040 u88 88)⟩,⟨Z1834,(R (R Z5025 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u113 Z2557 113),Z5805,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3675,(R Z6852 u35 35),(R u1 Z195 1)⟩,⟨Z1205,Z4534,Z1205,Z1205⟩,⟨(R (R Z2077 u100 100) u103 103),Z5243,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2780,Z6074,Z2780,Z2780⟩⟩,⟨⟨Z476,Z3883,Z7224,Z476⟩,⟨Z1407,Z4696,Z1407,Z1407⟩,⟨Z2238,(R Z5386 u20 20),Z2238,Z2238⟩,⟨(R u113 Z2933 113),Z6254,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4156,(R Z7531 u35 35),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1553,(R (R Z4955 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u45 Z2396 45),Z5583,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6462 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,Z6648,(R u1 Z36 1)⟩,⟨Z1108,Z4416,Z7723,Z1108⟩,⟨Z1943,(R (R Z5045 u12 12) u76 76),Z1943,Z1943⟩,⟨(R u113 Z2614 113),Z5931,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3719,(R Z6971 u88 88),(R u72 Z277 72)⟩,⟨(R u93 Z1299 93),(R Z4567 u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2151,Z5298,Z2151,Z2151⟩,⟨Z2809,(R Z6122 u88 88),Z2809,Z2809⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4063 u12 12) u76 76),Z7273,(R Z536 u12 12)⟩,⟨Z1450,(R (R Z4904 u12 12) u76 76),Z1450,Z1450⟩,⟨(R u45 Z2299 45),Z5419,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2983 124),Z6352,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z920,Z4235,Z7549,Z920⟩,⟨(R u93 Z1591 93),(R (R Z4972 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2474 80),(R Z5631 u103 103),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u64 Z3216 64),(R Z6498 u35 35),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3550,Z6692,(R u65 Z68 65)⟩,⟨(R Z1145 u88 88),Z4466,Z7761,(R Z1145 u88 88)⟩,⟨Z1972,Z5088,Z1972,Z1972⟩,⟨(R u124 Z2672 124),Z5992,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u72 Z329 72),Z3774,Z7085,(R u72 Z329 72)⟩,⟨Z1335,Z4608,Z1335,Z1335⟩,⟨Z2178,(R Z5331 u20 20),Z2178,Z2178⟩,⟨Z2841,Z6162,Z2841,Z2841⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4084 u12 12) u76 76) u100 100),(R Z7340 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),(R (R (R Z4921 u12 12) u20 20) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),(R Z5473 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3026 124),Z6386,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4294 u20 20),Z7608,(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4990 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),(R Z5717 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3284 64),(R Z6536 u35 35),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,(R Z6819 u88 88),(R u65 Z125 65)⟩,⟨Z1171,Z4500,Z7797,Z1171⟩,⟨Z2032,(R Z5156 u100 100),Z2032,Z2032⟩,⟨Z2760,Z6024,Z2760,Z2760⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3850,(R Z7137 u35 35),(R (R u72 Z402 72) u88 88)⟩,⟨Z1368,Z4655,Z1368,Z1368⟩,⟨Z2212,(R Z5358 u20 20),Z2212,Z2212⟩,⟨(R u64 Z2860 64),Z6206,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z742,(R (R Z4104 u12 12) u76 76),Z7499,Z742⟩,⟨(R u29 Z1506 29),(R (R (R Z4938 u12 12) u20 20) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2358 109),Z5527,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3081 124),Z6424,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z986,Z4336,(R Z7648 u88 88),Z986⟩,⟨(R Z1759 u100 100),(R (R Z5007 u12 12) u76 76),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2524 49),Z5746,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,(R Z6571 u35 35),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,Z6614,(R u65 Z23 65)⟩,⟨(R u29 Z1057 29),(R Z4382 u100 100),(R Z7688 u35 35),(R u29 Z1057 29)⟩,⟨Z1838,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1838,Z1838⟩,⟨(R u49 Z2576 49),(R Z5826 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3684,Z6857,(R u65 Z233 65)⟩,⟨(R (R Z1224 u8 8) u20 20),Z4540,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u45 Z2090 45),Z5256,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2784,Z6084,Z2784,Z2784⟩⟩,⟨⟨Z495,Z3887,(R Z7233 u88 88),Z495⟩,⟨Z1411,Z4706,Z1411,Z1411⟩,⟨Z2242,(R Z5399 u20 20),Z2242,Z2242⟩,⟨Z2946,Z6262,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4195,(R Z7535 u35 35),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1557 29),(R (R Z4959 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2411 109),(R Z5600 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6470 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3503,Z6660,(R u1 Z40 1)⟩,⟨Z1116,Z4423,(R Z7735 u35 35),Z1116⟩,⟨Z1949,(R (R Z5050 u12 12) u76 76),Z1949,Z1949⟩,⟨Z2626,Z5958,Z2626,Z2626⟩⟩,⟨⟨(R u72 Z288 72),Z3735,(R Z6992 u35 35),(R u72 Z288 72)⟩,⟨Z1310,(R Z4584 u100 100),Z1310,Z1310⟩,⟨Z2157,(R Z5313 u20 20),Z2157,Z2157⟩,⟨Z2818,Z6132,Z2818,Z2818⟩⟩,⟨⟨Z555,(R (R Z4069 u12 12) u76 76),(R Z7311 u35 35),Z555⟩,⟨(R Z1460 u76 76),(R (R Z4908 u12 12) u76 76),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2313 109),Z5434,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z2987 124),Z6360,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z924,(R Z4254 u20 20),(R Z7570 u88 88),Z924⟩,⟨(R u93 Z1595 93),(R (R Z4977 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2490 49),Z5649,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3260 u128 128),Z6506,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3572,Z6735,Z87⟩,⟨Z1149,Z4472,(R Z7771 u35 35),Z1149⟩,⟨Z1976,Z5098,Z1976,Z1976⟩,⟨(R u113 Z2708 113),Z6000,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z343,Z3797,Z7089,Z343⟩,⟨Z1352,Z4619,Z1352,Z1352⟩,⟨Z2183,(R Z5335 u20 20),Z2183,Z2183⟩,⟨Z2846,Z6182,Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4090 u12 12) u76 76) u103 103),Z7357,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),(R (R Z4925 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),Z5490,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3031 124),Z6396,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z962,(R Z4310 u20 20),Z7625,Z962⟩,⟨Z1712,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2511 113),Z5723,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3320,Z6544,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,(R Z6830 u35 35),(R u65 Z129 65)⟩,⟨Z1186,Z4510,Z7803,Z1186⟩,⟨Z2038,(R Z5168 u103 103),Z2038,Z2038⟩,⟨Z2768,Z6038,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z415 1),Z3861,Z7154,(R u1 Z415 1)⟩,⟨Z1380,Z4667,Z1380,Z1380⟩,⟨Z2217,(R Z5366 u20 20),Z2217,Z2217⟩,⟨Z2878,Z6218,Z2878,Z2878⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4113 u12 12) u76 76),(R Z7504 u88 88),(R Z748 u16 16)⟩,⟨(R u29 Z1510 29),(R (R (R (R Z4942 u12 12) u20 20) u76 76) u100 100),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2362 109),Z5535,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3088 124),Z6432,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z1019,Z4347,(R (R Z7654 u35 35) u88 88),Z1019⟩,⟨Z1763,(R (R (R Z5012 u12 12) u76 76) u100 100),Z1763,Z1763⟩,⟨(R u49 Z2529 49),(R (R Z5753 u100 100) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3373,(R Z6578 u35 35),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3464,Z6624,(R u65 Z27 65)⟩,⟨(R u93 Z1082 93),Z4387,(R Z7697 u35 35),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2588 49),Z5859,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z256,Z3706,Z6870,Z256⟩,⟨(R u29 Z1260 29),Z4550,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2116 109),Z5263,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2795,Z6092,Z2795,Z2795⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4051 u12 12) u76 76),(R Z7248 u35 35),(R Z508 u76 76)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z4715,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2253,(R Z5407 u20 20),Z2253,Z2253⟩,⟨(R Z2969 u60 60),Z6272,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4207,Z7540,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),(R (R Z4964 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2424 109),Z5606,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3183,(R Z6478 u88 88),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,Z6674,(R u1 Z44 1)⟩,⟨Z1120,(R Z4439 u103 103),Z7741,Z1120⟩,⟨Z1961,Z5062,Z1961,Z1961⟩,⟨(R Z2651 u20 20),Z5968,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z298,Z3741,(R Z7004 u35 35),Z298⟩,⟨Z1321,(R Z4592 u103 103),Z1321,Z1321⟩,⟨Z2161,(R Z5320 u20 20),Z2161,Z2161⟩,⟨Z2831,Z6140,Z2831,Z2831⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4074 u12 12) u76 76),Z7318,(R Z559 u76 76)⟩,⟨(R u29 Z1477 29),(R (R Z4912 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z5441,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2991,(R Z6367 u35 35),Z2991,Z2991⟩⟩,⟨⟨Z930,(R Z4262 u20 20),(R Z7576 u88 88),Z930⟩,⟨(R u64 Z1624 64),(R (R (R Z4981 u12 12) u76 76) u100 100),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2494 49),Z5656,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u64 Z3267 64),Z6514,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3581,(R Z6797 u35 35),(R u1 Z91 1)⟩,⟨Z1158,(R Z4483 u103 103),(R Z7776 u35 35),Z1158⟩,⟨Z1986,Z5123,Z1986,Z1986⟩,⟨Z2731,Z6008,Z2731,Z2731⟩⟩,⟨⟨(R u72 Z383 72),Z3813,(R Z7095 u88 88),(R u72 Z383 72)⟩,⟨Z1356,(R Z4632 u103 103),Z1356,Z1356⟩,⟨Z2187,(R (R Z5342 u20 20) u100 100),Z2187,Z2187⟩,⟨(R u64 Z2851 64),Z6190,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4094 u12 12) u76 76),Z7378,(R Z693 u16 16)⟩,⟨(R u93 Z1498 93),(R (R (R Z4929 u12 12) u76 76) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2334 45),Z5505,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3035 124),Z6408,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z970,Z4315,(R Z7636 u88 88),Z970⟩,⟨Z1729,(R (R Z4998 u12 12) u76 76),Z1729,Z1729⟩,⟨(R u113 Z2515 113),(R Z5728 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3327,Z6552,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3633,Z6840,(R (R Z163 u8 8) u12 12)⟩,⟨Z1193,Z4519,Z7819,Z1193⟩,⟨Z2047,(R Z5194 u20 20),Z2047,Z2047⟩,⟨Z2772,(R Z6054 u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z441 65),Z3874,Z7177,(R u65 Z441 65)⟩,⟨Z1386,Z4676,Z1386,Z1386⟩,⟨Z2225,(R Z5372 u20 20),Z2225,Z2225⟩,⟨(R (R Z2890 u88 88) u128 128),Z6238,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4118 u12 12) u76 76),Z7514,(R u80 Z757 80)⟩,⟨(R u93 Z1530 93),(R (R (R Z4946 u12 12) u20 20) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2382,(R (R Z5543 u100 100) u103 103),Z2382,Z2382⟩,⟨(R u124 Z3098 124),Z6442,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z1029,Z4355,(R (R Z7658 u35 35) u88 88),Z1029⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R Z5016 u12 12) u76 76) u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2549 113),(R (R Z5764 u100 100) u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3384,(R Z6584 u35 35),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3427,(R Z6594 u35 35),(R u1 Z11 1)⟩,⟨(R Z1037 u88 88),Z4371,(R Z7668 u88 88),(R Z1037 u88 88)⟩,⟨Z1831,(R (R Z5022 u12 12) u76 76),Z1831,Z1831⟩,⟨(R u113 Z2554 113),Z5798,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z173 72),Z3671,(R Z6849 u35 35),(R u72 Z173 72)⟩,⟨(R Z1199 u88 88),Z4528,Z7835,(R Z1199 u88 88)⟩,⟨(R u72 Z2071 72),Z5234,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2777,(R Z6066 u35 35),Z2777,Z2777⟩⟩,⟨⟨Z465,Z3880,Z7207,Z465⟩,⟨Z1402,Z4691,Z1402,Z1402⟩,⟨Z2235,(R (R Z5380 u20 20) u100 100),Z2235,Z2235⟩,⟨(R u113 Z2921 113),(R Z6248 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4142,Z7525,(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1535 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2393 45),(R Z5562 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z6456 u88 88),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,Z6638,(R u65 Z32 65)⟩,⟨Z1098,Z4406,Z7713,Z1098⟩,⟨Z1936,(R (R Z5041 u12 12) u76 76),Z1936,Z1936⟩,⟨(R u113 Z2605 113),Z5871,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3715,Z6948,(R Z270 u8 8)⟩,⟨(R u93 Z1287 93),(R (R Z4560 u100 100) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2144,(R Z5273 u100 100),Z2144,Z2144⟩,⟨Z2804,Z6114,Z2804,Z2804⟩⟩,⟨⟨Z524,(R (R (R Z4058 u12 12) u20 20) u76 76),Z7266,Z524⟩,⟨Z1444,Z4730,Z1444,Z1444⟩,⟨(R u124 Z2280 124),(R Z5414 u20 20),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z2976 124),Z6286,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z904 u20 20),(R Z4224 u103 103),Z7546,(R Z904 u20 20)⟩,⟨(R u93 Z1582 93),(R (R (R Z4969 u12 12) u76 76) u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2457 u16 16),Z5624,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3208 u128 128),(R Z6488 u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3545,Z6682,(R u65 Z65 65)⟩,⟨(R Z1142 u88 88),Z4454,Z7751,(R Z1142 u88 88)⟩,⟨Z1968,(R Z5077 u20 20),Z1968,Z1968⟩,⟨(R u124 Z2663 124),(R Z5984 u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z320,Z3763,(R Z7056 u88 88),Z320⟩,⟨Z1328,Z4604,Z1328,Z1328⟩,⟨Z2173,(R Z5328 u20 20),Z2173,Z2173⟩,⟨(R Z2838 u103 103),Z6154,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z564,(R (R Z4080 u12 12) u76 76),(R (R Z7334 u35 35) u88 88),Z564⟩,⟨(R u93 Z1487 93),(R (R Z4917 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),(R Z5464 u100 100),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3020 u60 60),Z6378,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z936,(R (R Z4276 u20 20) u100 100),(R Z7598 u35 35),Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4986 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2503 49),(R Z5683 u103 103),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R u64 Z3278 64),Z6528,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3594,(R Z6809 u35 35),(R u65 Z116 65)⟩,⟨Z1167,Z4496,(R Z7785 u35 35),Z1167⟩,⟨(R Z2003 u35 35),Z5141,(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨Z2753,Z6018,Z2753,Z2753⟩⟩,⟨⟨(R u72 Z392 72),Z3842,(R Z7111 u88 88),(R u72 Z392 72)⟩,⟨Z1362,(R Z4648 u103 103),Z1362,Z1362⟩,⟨Z2205,(R Z5350 u20 20),Z2205,Z2205⟩,⟨(R u64 Z2857 64),(R Z6200 u35 35),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z722,(R (R Z4100 u12 12) u76 76),Z7493,Z722⟩,⟨(R u29 Z1503 29),(R (R Z4935 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2339 45),(R Z5522 u100 100),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3044,Z6418,Z3044,Z3044⟩⟩,⟨⟨Z983,(R Z4330 u100 100),(R Z7644 u88 88),Z983⟩,⟨Z1737,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1737,Z1737⟩,⟨(R u113 Z2521 113),Z5742,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3339,Z6562,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,Z6606,(R u65 Z20 65)⟩,⟨(R Z1041 u88 88),Z4379,(R Z7674 u88 88),(R Z1041 u88 88)⟩,⟨Z1835,(R (R Z5027 u12 12) u76 76),Z1835,Z1835⟩,⟨(R u113 Z2558 113),Z5806,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3679,(R Z6853 u35 35),(R u1 Z206 1)⟩,⟨Z1210,Z4535,Z1210,Z1210⟩,⟨Z2083,Z5245,Z2083,Z2083⟩,⟨Z2781,Z6078,Z2781,Z2781⟩⟩,⟨⟨Z478,Z3884,Z7225,Z478⟩,⟨Z1408,Z4702,Z1408,Z1408⟩,⟨Z2239,(R Z5388 u20 20),Z2239,Z2239⟩,⟨(R u113 Z2934 113),Z6256,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4188,(R Z7532 u35 35),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 Z1554 29),(R (R (R Z4956 u12 12) u76 76) u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2397 45),Z5594,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6464 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,Z6654,(R u1 Z37 1)⟩,⟨Z1109,Z4417,Z7725,Z1109⟩,⟨Z1945,(R (R Z5046 u12 12) u76 76),Z1945,Z1945⟩,⟨(R u113 Z2615 113),Z5935,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3724,(R Z6972 u88 88),(R u72 Z285 72)⟩,⟨Z1304,(R Z4568 u100 100),Z1304,Z1304⟩,⟨Z2152,Z5301,Z2152,Z2152⟩,⟨Z2810,(R Z6124 u88 88),Z2810,Z2810⟩⟩,⟨⟨Z550,(R (R Z4064 u12 12) u76 76),Z7285,Z550⟩,⟨(R u124 Z1452 124),(R (R (R Z4905 u12 12) u20 20) u76 76),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2302 45),Z5422,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z2984 124),(R Z6354 u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z921,Z4236,Z7559,Z921⟩,⟨(R u93 Z1592 93),(R (R Z4973 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2476 80),Z5637,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3237,(R Z6500 u35 35),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,Z6694,(R u65 Z69 65)⟩,⟨Z1146,Z4467,Z7763,Z1146⟩,⟨Z1973,(R Z5092 u100 100),Z1973,Z1973⟩,⟨(R Z2677 u100 100),(R Z5994 u35 35),(R Z2677 u100 100),(R Z2677 u100 100)⟩⟩,⟨⟨(R u72 Z332 72),Z3793,(R Z7086 u35 35),(R u72 Z332 72)⟩,⟨Z1347,Z4614,Z1347,Z1347⟩,⟨Z2179,(R (R Z5332 u20 20) u103 103),Z2179,Z2179⟩,⟨(R u64 Z2842 64),Z6170,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4086 u12 12) u76 76),(R Z7341 u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z5474,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3028 124),Z6390,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z958 u20 20),(R Z4296 u20 20),Z7613,(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4991 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),Z5718,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 (R Z3286 u60 60) 64),Z6538,(R u64 (R Z3286 u60 60) 64),(R u64 (R Z3286 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R (R Z6820 u35 35) u88 88),(R u65 Z126 65)⟩,⟨Z1172,Z4506,Z7798,Z1172⟩,⟨Z2033,Z5158,Z2033,Z2033⟩,⟨Z2762,Z6030,Z2762,Z2762⟩⟩,⟨⟨Z406,Z3854,(R Z7138 u35 35),Z406⟩,⟨Z1369,Z4656,Z1369,Z1369⟩,⟨(R Z2213 u35 35),(R Z5359 u20 20),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z2867,Z6210,Z2867,Z2867⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4106 u12 12) u76 76),(R Z7501 u88 88),(R Z745 u16 16)⟩,⟨(R u29 Z1507 29),(R (R (R Z4939 u12 12) u20 20) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2359 109),Z5528,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3082 124),Z6426,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z988,(R Z4338 u103 103),(R Z7649 u88 88),Z988⟩,⟨(R Z1760 u100 100),(R (R Z5008 u12 12) u76 76),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2525 49),Z5748,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3355,(R Z6572 u35 35),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,Z6616,(R u65 Z24 65)⟩,⟨(R u93 Z1070 93),(R Z4383 u100 100),Z7692,(R u93 Z1070 93)⟩,⟨Z1871,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1871,Z1871⟩,⟨(R u49 Z2577 49),(R Z5831 u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z244,Z3688,Z6863,Z244⟩,⟨(R (R Z1226 u8 8) u20 20),Z4546,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2107,(R Z5260 u103 103),Z2107,Z2107⟩,⟨Z2785,Z6086,Z2785,Z2785⟩⟩,⟨⟨Z504,Z3889,(R Z7234 u88 88),Z504⟩,⟨Z1412,Z4707,Z1412,Z1412⟩,⟨Z2243,(R Z5401 u20 20),Z2243,Z2243⟩,⟨Z2953,Z6264,Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4196,(R Z7536 u35 35),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),(R (R Z4960 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2412 109),Z5602,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3158,(R Z6472 u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,Z6662,(R u1 Z41 1)⟩,⟨Z1117,Z4426,(R Z7736 u35 35),Z1117⟩,⟨Z1951,(R (R Z5052 u12 12) u76 76),Z1951,Z1951⟩,⟨Z2628,Z5960,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z289 72),Z3737,(R Z7001 u35 35),(R u72 Z289 72)⟩,⟨Z1315,(R Z4587 u100 100),Z1315,Z1315⟩,⟨Z2158,(R Z5316 u20 20),Z2158,Z2158⟩,⟨Z2820,(R Z6134 u35 35),Z2820,Z2820⟩⟩,⟨⟨Z556,(R (R Z4070 u12 12) u76 76),Z7312,Z556⟩,⟨(R u29 Z1470 29),(R (R Z4909 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),Z5436,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z2988 124),Z6362,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z925,(R Z4256 u20 20),(R Z7571 u88 88),Z925⟩,⟨Z1604,(R (R Z4978 u12 12) u76 76),Z1604,Z1604⟩,⟨(R u49 Z2491 49),Z5652,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3261 u128 128),Z6508,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3574,(R Z6755 u35 35),Z88⟩,⟨Z1152,(R Z4474 u100 100),(R Z7772 u35 35),Z1152⟩,⟨Z1980,Z5104,Z1980,Z1980⟩,⟨(R u113 Z2714 113),Z6002,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3799,Z7091,(R Z352 u103 103)⟩,⟨Z1353,(R Z4623 u103 103),Z1353,Z1353⟩,⟨Z2184,(R Z5336 u20 20),Z2184,Z2184⟩,⟨Z2847,Z6184,Z2847,Z2847⟩⟩,⟨⟨Z671,(R (R (R Z4091 u12 12) u76 76) u103 103),(R Z7362 u35 35),Z671⟩,⟨(R u93 Z1495 93),(R (R Z4926 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z5493,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3032 124),(R Z6402 u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z967,(R Z4312 u20 20),(R Z7633 u88 88),Z967⟩,⟨Z1723,(R (R Z4995 u12 12) u76 76),Z1723,Z1723⟩,⟨(R u113 Z2512 113),(R Z5725 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3323,Z6546,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,Z6834,(R u65 Z130 65)⟩,⟨Z1187,Z4512,Z7804,Z1187⟩,⟨Z2041,(R Z5171 u103 103),Z2041,Z2041⟩,⟨Z2769,Z6046,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z421 1),Z3866,Z7165,(R u1 Z421 1)⟩,⟨Z1381,Z4671,Z1381,Z1381⟩,⟨Z2220,(R Z5368 u20 20),Z2220,Z2220⟩,⟨(R Z2887 u128 128),Z6222,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z750,(R (R Z4114 u12 12) u76 76),(R Z7507 u88 88),Z750⟩,⟨(R u93 Z1527 93),(R (R (R Z4943 u12 12) u20 20) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),Z5537,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3092 124),Z6434,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z1023,Z4350,(R (R Z7655 u35 35) u88 88),Z1023⟩,⟨Z1811,(R (R (R (R Z5013 u12 12) u76 76) u100 100) u103 103),Z1811,Z1811⟩,⟨(R u49 Z2530 49),(R Z5754 u100 100),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3375,(R Z6579 u35 35),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3465,Z6630,(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),Z4388,(R Z7698 u35 35),(R u93 Z1083 93)⟩,⟨(R Z1920 u103 103),(R (R Z5036 u12 12) u76 76),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2590 49),Z5862,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z266,Z3707,Z6871,Z266⟩,⟨(R u29 Z1261 29),Z4551,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2121 109),Z5264,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2796,Z6094,Z2796,Z2796⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4052 u12 12) u76 76),(R Z7257 u35 35),(R Z509 u76 76)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z4716,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z5408 u20 20),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z2970 u60 60),Z6274,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4211,Z7541,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),(R (R Z4965 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2435,Z5607,Z2435,Z2435⟩,⟨Z3202,(R Z6480 u88 88),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,Z6676,(R u1 Z45 1)⟩,⟨Z1121,Z4442,Z7742,Z1121⟩,⟨Z1962,Z5068,Z1962,Z1962⟩,⟨(R (R Z2652 u20 20) u60 60),Z5974,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z300,Z3756,Z7029,Z300⟩,⟨Z1322,Z4595,Z1322,Z1322⟩,⟨Z2162,(R Z5322 u20 20),Z2162,Z2162⟩,⟨(R Z2834 u103 103),Z6142,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4075 u12 12) u76 76),(R Z7320 u88 88),(R Z560 u76 76)⟩,⟨(R u29 Z1483 29),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),Z5442,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2997,(R Z6368 u35 35),Z2997,Z2997⟩⟩,⟨⟨Z931,(R Z4266 u20 20),(R Z7588 u35 35),Z931⟩,⟨(R Z1627 u16 16),(R (R Z4982 u12 12) u76 76),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2495 49),Z5661,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u64 Z3268 64),Z6520,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3582,Z6798,(R u1 Z99 1)⟩,⟨Z1160,Z4486,(R Z7777 u35 35),Z1160⟩,⟨Z1987,Z5126,Z1987,Z1987⟩,⟨Z2734,Z6010,Z2734,Z2734⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3816,Z7099,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1357,(R Z4635 u103 103),Z1357,Z1357⟩,⟨Z2188,(R Z5345 u20 20),Z2188,Z2188⟩,⟨Z2853,Z6192,Z2853,Z2853⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4095 u12 12) u76 76),Z7379,(R Z694 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z4930 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2335 45),Z5510,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3037,Z6410,Z3037,Z3037⟩⟩,⟨⟨Z971,Z4316,(R Z7638 u88 88),Z971⟩,⟨Z1730,(R (R Z5000 u12 12) u76 76),Z1730,Z1730⟩,⟨(R u113 Z2516 113),Z5734,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3328,Z6554,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3635,Z6841,(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1195 u88 88),Z4520,Z7824,(R Z1195 u88 88)⟩,⟨(R Z2052 u8 8),(R Z5197 u20 20),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2773,(R Z6056 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z446 65),Z3875,Z7185,(R u65 Z446 65)⟩,⟨Z1394,Z4679,Z1394,Z1394⟩,⟨Z2229,(R (R Z5373 u20 20) u100 100),Z2229,Z2229⟩,⟨(R (R Z2891 u88 88) u128 128),Z6242,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z776,(R (R Z4119 u12 12) u76 76),Z7517,Z776⟩,⟨(R u93 Z1531 93),(R (R (R Z4947 u12 12) u20 20) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),(R Z5544 u100 100),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6444,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z1030,Z4356,(R Z7660 u88 88),Z1030⟩,⟨(R Z1815 u100 100),(R (R (R Z5017 u12 12) u76 76) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2550 113),(R (R Z5767 u100 100) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3385,(R Z6586 u35 35),Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37395 ok37395)
