import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s23707 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342711) (lf 57349) (lf 57349)) (node (lf 1324087980348203014) (lf 10403086356) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 57730333810761) (lf 140747421515796) (lf 57730333810761) (lf 57730333810761)) (lf 16040943819)) (node (node (lf 1006739467) (lf 123156980039726) (lf 1006739467) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 1130522265537675312) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 8560081973902582349860) (lf 5839167571) (lf 5839167571)) (lf 141303419117745)) (node (node (lf 99516071190661) (lf 7084333437505344225310) (lf 99516071190661) (lf 99516071190661)) (node (lf 6936804533563976614036) (lf 1153052356893474926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622493337) (lf 8781713125362212110384) (lf 123709622493337) (lf 123709622493337)) (lf 2089211)) (node (node (lf 119307280507029) (lf 1130494775062216712) (lf 119307280507029) (lf 119307280507029)) (node (lf 9224227824150015983770) (lf 7674638245168773726220) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 8707836094666878156880) (lf 843877) (lf 843877)) (lf 3260711))) (node (node (node (lf 1409359877) (lf 98966247473176) (lf 1409359877) (lf 1409359877)) (node (lf 15637815463) (lf 972862741730230294) (lf 15637815463) (lf 15637815463)) (node (lf 1044953874296258696) (lf 9445471638550141501462) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1080994217999302828)) (node (node (lf 774704907278172292) (lf 116561118134336) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403384938639) (lf 13288824902) (lf 131403384938639) (lf 131403384938639)) (node (lf 990910679573217428) (lf 7969885242734605287460) (lf 990910679573217428) (lf 990910679573217428)) (lf 13724904574675183108148)) (node (node (lf 47830836371475) (lf 105564659515436) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925158) (lf 7674521149379438624776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827019) (lf 8560226100085774745656) (lf 1827019) (lf 1827019)) (lf 70927023743073)) (node (node (lf 1302683) (lf 698139315498287116) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 6493992582353198022670) (lf 4362592287) (lf 4362592287)) (lf 7047258149) (lf 3359035))) (node (node (node (lf 1543626759) (lf 116558702215196) (lf 1543626759) (lf 1543626759)) (node (lf 1044931881714614408) (lf 1130512369127571492) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 990906280989769868) (lf 9445561710542689075222) (lf 990906280989769868) (lf 990906280989769868)) (lf 9372026984762366017710)) (node (node (lf 96217938911367) (lf 1753174) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751783085) (lf 16846340214) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804250415255) (lf 118758396592166) (lf 135804250415255) (lf 135804250415255)) (lf 16577781943)) (node (node (lf 100615985488007) (lf 100067638165556) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526455) (lf 7305739390291907379208) (lf 12953526455) (lf 12953526455)) (node (lf 14832738461) (lf 140750776959046) (lf 14832738461) (lf 14832738461)) (lf 3195139)) (node (node (lf 105014031999119) (lf 1062934733606715404) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325151) (lf 8707908115977032499214) (lf 17114325151) (lf 17114325151)) (lf 7449927751) (lf 3293521))) (node (node (node (lf 7305658333200028598407) (lf 139648580960286) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 936839992360697894) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978771065159822) (lf 8781623039076013375510) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 70926084153393)) (node (node (lf 29139004497941) (lf 9371810764144247308312) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308920467) (lf 1130534362313244752) (lf 16308920467) (lf 16308920467)) (node (lf 53332287348761) (lf 114361021104176) (lf 53332287348761) (lf 53332287348761)) (lf 17248985305)) (node (node (lf 5972893719) (lf 139650191573046) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558540946620442) (lf 7969885227341442498568) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843297) (lf 135255500439656) (lf 1843297) (lf 1843297)) (lf 3244303)) (node (node (lf 1351717) (lf 1130512367651176462) (lf 1351717) (lf 1351717)) (node (lf 47833655336967) (lf 7969786154746709934100) (lf 47833655336967) (lf 47833655336967)) (lf 13282160193960349040712) (lf 3309929)))) (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (node (lf 12282355879) (lf 1044920335634071572) (lf 12282355879) (lf 12282355879)) (node (lf 12101532530700077023240) (lf 8560262109091584475156) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 62129722466349)) (node (node (lf 11476787339) (lf 105565196386356) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 1130538758212337712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309215443) (lf 7969822192339821985828) (lf 16309215443) (lf 16309215443)) (lf 9445818464106941382832)) (node (node (lf 117108525670533) (lf 7896071241543333707806) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857884217955877012) (lf 6789068426640514777096) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272217) (lf 108863999754296) (lf 15101272217) (lf 15101272217)) (lf 70927023792239)) (node (node (lf 119307280490633) (lf 16845438984) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575901) (lf 118756651761676) (lf 4362575901) (lf 4362575901)) (node (lf 942187) (lf 9445795929609149972560) (lf 942187) (lf 942187)) (lf 3391789))) (node (node (node (lf 9463472261) (lf 116558433779736) (lf 9463472261) (lf 9463472261)) (node (lf 12416589989) (lf 1130533258909286422) (lf 12416589989) (lf 12416589989)) (node (lf 1925323) (lf 6789194535126662774806) (lf 1925323) (lf 1925323)) (lf 13503521126143666995246)) (node (node (lf 7527046286980775231620) (lf 139650862661696) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959783715651726) (lf 14496235547) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761367) (lf 8560262117887677497380) (lf 1761367) (lf 1761367)) (lf 1103514964915290292)) (node (node (lf 84023517546404981246148614) (lf 131952938975276) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 90169080578056) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 9076770962947600744504) (lf 2056403) (lf 2056403)) (lf 17249067249)) (node (node (lf 1946329101) (lf 747682759690207244) (lf 1946329101) (lf 1946329101)) (node (lf 4228243487) (lf 7969732108252646506510) (lf 4228243487) (lf 4228243487)) (lf 16443580645) (lf 3350935))) (node (node (node (lf 4764917767) (lf 139648446742556) (lf 4764917767) (lf 4764917767)) (node (lf 3154485291) (lf 1062939682415673380) (lf 3154485291) (lf 3154485291)) (node (lf 14027415695) (lf 127553416003606) (lf 14027415695) (lf 14027415695)) (lf 62129856946225)) (node (node (lf 783713206178758790) (lf 85772107743256) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 132504104607919) (lf 1130517868967493702) (lf 132504104607919) (lf 132504104607919)) (node (lf 135804653068487) (lf 135251071254566) (lf 135804653068487) (lf 135804653068487)) (lf 9372058511608756486326)) (node (node (lf 7895918115861830975622) (lf 109963242962996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515703) (lf 9076626821371245559816) (lf 1515703) (lf 1515703)) (node (lf 8523604055) (lf 130855843250256) (lf 8523604055) (lf 8523604055)) (lf 3350935)) (node (node (lf 999903581552459918) (lf 1107970729880502284) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 70922862534705) (lf 7305586274501646270484) (lf 70922862534705) (lf 70922862534705)) (lf 6912794663) (lf 3490135))) (node (node (node (lf 9740205143286557491204) (lf 109962706092076) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390292621) (lf 1044926383417786406) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395977) (lf 8781713111068560949270) (lf 53331750395977) (lf 53331750395977)) (lf 111225898279995991730552880)) (node (node (lf 46732801187861) (lf 6715326497336932417564) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 1071975468972752984) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972287513) (lf 130853695766576) (lf 48933972287513) (lf 48933972287513)) (lf 16443449529)) (node (node (lf 1677893641) (lf 117660629778496) (lf 1677893641) (lf 1677893641)) (node (lf 1548443) (lf 9445705818034183798792) (lf 1548443) (lf 1548443)) (node (lf 123710025179345) (lf 140753327095916) (lf 123710025179345) (lf 123710025179345)) (lf 3473693)) (node (node (lf 1315106070263537668) (lf 1044920335231418382) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 14430052551) (lf 7674674278363839266836) (lf 14430052551) (lf 14430052551)) (lf 1621357445551800392) (lf 3244399)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 1130494776001740822) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912455614601) (lf 6493992586751244533782) (lf 114912455614601) (lf 114912455614601)) (lf 130307900154029)) (node (node (lf 42334217805837) (lf 105565330604086) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026184060967) (lf 1130512370469748792) (lf 61026184060967) (lf 61026184060967)) (node (lf 1744981) (lf 114360215797796) (lf 1744981) (lf 1744981)) (lf 16443662547)) (node (node (lf 7822230220957885309074) (lf 116558836432926) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424767508519) (lf 7969660047360073564168) (lf 65424767508519) (lf 65424767508519)) (node (lf 778315) (lf 129754720993336) (lf 778315) (lf 778315)) (lf 115457138711704186097745982)) (node (node (lf 972861642219094152) (lf 1130531058946473992) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559213) (lf 135249326424076) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 9445795942803289505896) (lf 1990885) (lf 1990885)) (lf 3211569))) (node (node (node (lf 11074117765) (lf 139648178307096) (lf 11074117765) (lf 11074117765)) (node (lf 15637880997) (lf 1130538756467507222) (lf 15637880997) (lf 15637880997)) (node (lf 59928820162573) (lf 9076590800270807924758) (lf 59928820162573) (lf 59928820162573)) (lf 132507192058031)) (node (node (lf 9961448981879698046982) (lf 131954818023496) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 35737416622125) (lf 16846225512) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426780905495) (lf 9445705833427346587684) (lf 65426780905495) (lf 65426780905495)) (lf 13798700558169410289718)) (node (node (lf 87421443301511) (lf 8855256906177794457646) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953542169) (lf 6789194527430081380360) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956932425629850) (lf 9445840952411284226104) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304358772929)) (node (node (lf 846763051944411276) (lf 828747552983023628) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575599) (lf 96766553096206) (lf 12953575599) (lf 12953575599)) (lf 16443547813) (lf 3227975))) (node (node (node (lf 11208302727) (lf 105563719991326) (lf 11208302727) (lf 11208302727)) (node (lf 11745452171) (lf 1130538757407031332) (lf 11745452171) (lf 11745452171)) (node (lf 16040730767) (lf 140747555733526) (lf 16040730767) (lf 16040730767)) (lf 70926084202545)) (node (node (lf 12013707411) (lf 7822230218754297856024) (lf 12013707411) (lf 12013707411)) (node (lf 16174817457) (lf 1071965573368102982) (lf 16174817457) (lf 16174817457)) (node (lf 9076798002144061571222) (lf 8707908129171172032550) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577896633)) (node (node (lf 7896026205551422750854) (lf 8855301946572114755638) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526453) (lf 118756383326216) (lf 12953526453) (lf 12953526453)) (node (lf 17114603743) (lf 127557845188696) (lf 17114603743) (lf 17114603743)) (lf 3178761)) (node (node (lf 6509813789) (lf 738675560569667598) (lf 6509813789) (lf 6509813789)) (node (lf 869299194305118384) (lf 6493992585651732906004) (lf 869299194305118384) (lf 869299194305118384)) (lf 16577847527) (lf 3375457))) (node (node (node (lf 110511187370119) (lf 1409068) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390243469) (lf 1130537658029604902) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513271052884082760) (lf 7305658340891777351716) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 132507192107217)) (node (node (lf 86321931657363) (lf 8855211860285916020764) (lf 86321931657363) (lf 86321931657363)) (node (lf 99517816152213) (lf 1153040262265569368) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441764505) (lf 7969885249331675054128) (lf 119311441764505) (lf 119311441764505)) (lf 15638143161)) (node (node (lf 48929945329673) (lf 131955086458956) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564827) (lf 78074720927756) (lf 1564827) (lf 1564827)) (node (lf 141302345474257) (lf 140753998184566) (lf 141302345474257) (lf 141302345474257)) (lf 3195173)) (node (node (lf 12148056197) (lf 1107970730014720014) (lf 12148056197) (lf 12148056197)) (node (lf 1035945575462789254) (lf 9076626827968315326484) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16175145161) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 85772107743256) (lf 1204363) (lf 1204363)) (node (lf 12416508069) (lf 16845553686) (lf 12416508069) (lf 12416508069)) (node (lf 119311039013001) (lf 7969732112650693017622) (lf 119311039013001) (lf 119311039013001)) (lf 1080994218402152620)) (node (node (lf 95118293049477) (lf 117659958689846) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026049777679) (lf 1130534360702631992) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704470319253) (lf 130852890460196) (lf 134704470319253) (lf 134704470319253)) (lf 16309182643)) (node (node (lf 1237015) (lf 7084360466799689891884) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 6493929528659879837704) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810635) (lf 7969885253729721565240) (lf 1810635) (lf 1810635)) (lf 9445881521099733975230)) (node (node (lf 1269787) (lf 1098963530357309448) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 6051207674188580175886) (lf 12684992669) (lf 12684992669)) (lf 133056612319460) (lf 3506487))) (node (node (node (lf 1006706695) (lf 98966515908636) (lf 1006706695) (lf 1006706695)) (node (lf 15637815433) (lf 1130504672546062372) (lf 15637815433) (lf 15637815433)) (node (lf 12249124504285802504204) (lf 7969822184643240591382) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 16040943791)) (node (node (lf 9961448981879698046982) (lf 139651667968076) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1369155862660497452) (lf 16846274670) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 119311441748119) (lf 8707655927592038826022) (lf 119311441748119) (lf 119311441748119)) (lf 17114783975)) (node (node (lf 118207768879239) (lf 8855337970971087274030) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719541) (lf 8781442887394336833544) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305045) (lf 129755660517446) (lf 15101305045) (lf 15101305045)) (lf 141303419248833)) (node (node (lf 8117414155484147122316) (lf 1130512367516958732) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292319) (lf 129751902421006) (lf 12819292319) (lf 12819292319)) (lf 7986815079) (lf 3408201))) (node (node (node (lf 13355835527) (lf 117658348077086) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 11141341222) (lf 1417261) (lf 1417261)) (node (lf 16040648847) (lf 7969930271034297679894) (lf 16040648847) (lf 16040648847)) (lf 62129722695729)) (node (node (lf 14161436819) (lf 8855256894083166552088) (lf 14161436819) (lf 14161436819)) (node (lf 12148170899) (lf 1130522267685158992) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 8560118009296671146032) (lf 53332287348821) (lf 53332287348821)) (lf 16577798361)) (node (node (lf 31337759301653) (lf 8265042165009354391606) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526425) (lf 134149546344456) (lf 12953526425) (lf 12953526425)) (node (lf 14967038111) (lf 135254426697816) (lf 14967038111) (lf 14967038111)) (lf 3326217)) (node (node (lf 4362313753) (lf 1130504671069667342) (lf 4362313753) (lf 4362313753)) (node (lf 1153027620231119024) (lf 7969732111551181389844) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16577781927) (lf 3178857))) (node (node (node (lf 13490004101) (lf 105564793733166) (lf 13490004101) (lf 13490004101)) (node (lf 130304007577741) (lf 891809493645049904) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101206729) (lf 6789194542823244169252) (lf 15101206729) (lf 15101206729)) (lf 132507191877809)) (node (node (lf 117108525670547) (lf 112160655638556) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973625493) (lf 1108013062084804712) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384969) (lf 9076770958549554233392) (lf 14564384969) (lf 14564384969)) (lf 1108019664322756792)) (node (node (lf 5973155865) (lf 698140414741495816) (lf 5973155865) (lf 5973155865)) (node (lf 2056371) (lf 8707529812508821061644) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942040) (lf 9076770970644182138950) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3326245)) (node (node (lf 125906229502117) (lf 1130493676355878932) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 118757188632596) (lf 44535120453641) (lf 44535120453641)) (lf 7449976939) (lf 3162487))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 1324114369164197927) (lf 16845537300) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 48933703852041) (lf 9445624759837960749076) (lf 48933703852041) (lf 48933703852041)) (lf 16040943787)) (node (node (lf 9597722763) (lf 131953073193006) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 1044931880975925296) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430150867) (lf 8707655926492527198244) (lf 14430150867) (lf 14430150867)) (lf 9445818464107210014928)) (node (node (lf 117108257235077) (lf 7084369466302363254814) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759972) (lf 6493893499862860808200) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564368537) (lf 9003074054247129382960) (lf 14564368537) (lf 14564368537)) (lf 2056435)) (node (node (lf 101715094462601) (lf 792718755695558664) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548349) (lf 7969786150348663422988) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 8781623070961850581072) (lf 876645) (lf 876645)) (lf 3309863))) (node (node (node (lf 2483101701) (lf 100065759117336) (lf 2483101701) (lf 2483101701)) (node (lf 12416508041) (lf 1130522263792844822) (lf 12416508041) (lf 12416508041)) (node (lf 1044953874766045320) (lf 91269531746326) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 1957999)) (node (node (lf 918820095354028164) (lf 123158187999296) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7010555477762724118670) (lf 16845946950) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9003002018649834406036) (lf 8560181053094384680996) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443662517)) (node (node (lf 47832446984211) (lf 7527172396562072010796) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651925142) (lf 7969669054559328321544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056415) (lf 8781587028970692018232) (lf 2056415) (lf 2056415)) (lf 70927023743041)) (node (node (lf 1269907) (lf 698140415009931276) (lf 1269907) (lf 1269907)) (node (lf 8523358271) (lf 6789140487533087719438) (lf 8523358271) (lf 8523358271)) (lf 7315693605) (lf 3391803))) (node (node (node (lf 2617368583) (lf 123155772080156) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279761125512) (lf 972867689868099620) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8707854109071898132620) (lf 108861718052886) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1974385)) (node (node (lf 10671480967) (lf 1835104) (lf 10671480967) (lf 10671480967)) (node (lf 132503030849709) (lf 17181139072) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804116164807) (lf 127554489745446) (lf 135804116164807) (lf 135804116164807)) (lf 16577650871)) (node (node (lf 118208171532423) (lf 9371765743541136310324) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719513) (lf 7674674271766769500168) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338135) (lf 118761215164496) (lf 6510338135) (lf 6510338135)) (lf 3219847)) (node (node (lf 855771350710796430) (lf 1130533258238197772) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9371810785588483047582) (lf 8781713106670514438158) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 7449927719) (lf 3424597))) (node (node (node (lf 1122313) (lf 95669054717996) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651620) (lf 1130517866820010022) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071978771065127054) (lf 9445705825730765193238) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 62129454063665)) (node (node (lf 46731190542357) (lf 7896107267041817853976) (lf 46731190542357) (lf 46731190542357)) (node (lf 1089971177462849682) (lf 1130538760359821392) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 48934106505241) (lf 118759067680816) (lf 48934106505241) (lf 48934106505241)) (lf 17248985273)) (node (node (lf 31337759301641) (lf 109964048269376) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564861) (lf 9445624753240890982408) (lf 1564861) (lf 1564861)) (node (lf 70925010280529) (lf 140753058660456) (lf 70925010280529) (lf 70925010280529)) (lf 3277077)) (node (node (lf 1315079681447600132) (lf 936833944174329870) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1468229559387750471) (lf 8707655917696434176020) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 1621357445551800420) (lf 3342697)))) (node (node (node (node (lf 155659) (lf 3359103) (lf 155659) (lf 155659)) (node (lf 11745419399) (lf 1071941933398343700) (lf 11745419399) (lf 11745419399)) (node (lf 12101532535098123534344) (lf 8781623037976501747732) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 13429734148749317144620)) (node (node (lf 13624270987) (lf 112162266251316) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 12349300792) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 8560118002699601379364) (lf 14430134419) (lf 14430134419)) (lf 9445818463007429755056)) (node (node (lf 117110136348821) (lf 105563719991326) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 81372987424776) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564270233) (lf 114361557975096) (lf 14564270233) (lf 14564270233)) (lf 115457138711704186634747998)) (node (node (lf 119309428007061) (lf 1130512367248523272) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094074925) (lf 127552744914956) (lf 4094074925) (lf 4094074925)) (node (lf 1594336947366314084) (lf 9076843038133824847960) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3457325))) (node (node (node (lf 10000343173) (lf 123155503644696) (lf 10000343173) (lf 10000343173)) (node (lf 11879620745) (lf 1071941933532561430) (lf 11879620745) (lf 11879620745)) (node (lf 1663115) (lf 96767089967126) (lf 1663115) (lf 1663115)) (lf 16175194347)) (node (node (lf 918828892453707908) (lf 112163608428616) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8781505959783715618958) (lf 14496784472) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65426915254343) (lf 8707836070477622345764) (lf 65426915254343) (lf 65426915254343)) (lf 2023543)) (node (node (lf 87421443301523) (lf 8855247898978539700270) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558581) (lf 7969732104954111623176) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 9445705844422462865464) (lf 1728667) (lf 1728667)) (lf 17249067233)) (node (node (lf 85837127663780156267462668) (lf 1130494775330652172) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341871) (lf 8560027918612425900046) (lf 8523341871) (lf 8523341871)) (lf 15638241445) (lf 3522881))) (node (node (node (lf 4765048839) (lf 94568603549726) (lf 4765048839) (lf 4765048839)) (node (lf 11745468587) (lf 1130533259848810532) (lf 11745468587) (lf 11745468587)) (node (lf 14966988999) (lf 129752439291926) (lf 14966988999) (lf 14966988999)) (lf 70926084202601)) (node (node (lf 1204243) (lf 7379409281792660979736) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 1130522267014070342) (lf 12953460909) (lf 12953460909)) (node (lf 135804116066455) (lf 140748629475366) (lf 135804116066455) (lf 135804116066455)) (lf 17249001717)) (node (node (lf 7896026205551489900690) (lf 116560312827956) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416639129) (lf 9445561702846107680776) (lf 12416639129) (lf 12416639129)) (node (lf 8523603999) (lf 134154378182736) (lf 8523603999) (lf 8523603999)) (lf 3449251)) (node (node (lf 8191210140077751713934) (lf 1130538755796418572) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8657575993) (lf 7674521155976508391444) (lf 8657575993) (lf 8657575993)) (lf 16040927463) (lf 3277145))) (node (node (node (lf 1188989885655097350) (lf 112161729380396) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 95119232770189) (lf 1130533259983028262) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 6494001601647080685604) (lf 62127843418185) (lf 62127843418185)) (lf 111225898279994892218925104)) (node (node (lf 83418980840616371656237074) (lf 7895918118056491204636) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 64325255864357) (lf 1130534362850115672) (lf 64325255864357) (lf 64325255864357)) (node (lf 12691792317210438467608) (lf 134152230699056) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 17248887001)) (node (node (lf 3825410069) (lf 131954281152576) (lf 3825410069) (lf 3825410069)) (node (lf 2056381) (lf 8781713103371979554824) (lf 2056381) (lf 2056381)) (node (lf 141302345490641) (lf 134156391448686) (lf 141302345490641) (lf 141302345490641)) (lf 3359007)) (node (node (lf 12148121765) (lf 1071941932995690510) (lf 12148121765) (lf 12148121765)) (node (lf 118210990497927) (lf 8560117993903508357140) (lf 118210990497927) (lf 118210990497927)) (lf 1621357445551784008) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 792718756635082774) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906183) (lf 6789140491931134230550) (lf 128107668906183) (lf 128107668906183)) (lf 132507057823917)) (node (node (lf 9887797121270128132100) (lf 109963377180726) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61026184060943) (lf 1130517868027969592) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327403610133) (lf 118758262374436) (lf 64327403610133) (lf 64327403610133)) (lf 16443662515)) (node (node (lf 7822230218758660702340) (lf 131951999451166) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424767508503) (lf 8781316786604770230280) (lf 65424767508503) (lf 65424767508503)) (node (lf 104576584825608356753915930) (lf 134152767569976) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 115457101795695841518534718)) (node (node (lf 972878684850667668) (lf 1130533257969762312) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559197) (lf 140746884644876) (lf 12953559197) (lf 12953559197)) (node (lf 1925351) (lf 9445804950002544263272) (lf 1925351) (lf 1925351)) (lf 3244337))) (node (node (node (lf 11074183301) (lf 86871887822876) (lf 11074183301) (lf 11074183301)) (node (lf 15637717129) (lf 1153059503383511062) (lf 15637717129) (lf 15637717129)) (node (lf 12249124504285802504266) (lf 101165136543766) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 17114734831)) (node (node (lf 1215988393071165446) (lf 1638472) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 62125695688749) (lf 15838961772) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151126) (lf 8781695104366632828964) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17114783987)) (node (node (lf 100615985504407) (lf 100067235512366) (lf 100615985504407) (lf 100615985504407)) (node (lf 1405154423445291032) (lf 96766150443016) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510321749) (lf 114362497499206) (lf 6510321749) (lf 6510321749)) (lf 17248952545)) (node (node (lf 990878240020267148) (lf 10403020812) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575583) (lf 108861181181966) (lf 12953575583) (lf 12953575583)) (lf 1099008067021611172) (lf 3293511))) (node (node (node (lf 13355786375) (lf 109961766567966) (lf 13355786375) (lf 13355786375)) (node (lf 15772016811) (lf 1153011674963247140) (lf 15772016811) (lf 15772016811)) (node (lf 13624729743) (lf 7674737329858134196246) (lf 13624729743) (lf 13624729743)) (lf 62129856716849)) (node (node (lf 14161191059) (lf 7379517368183718068248) (lf 14161191059) (lf 14161191059)) (node (lf 1080969475564880044) (lf 1130534361642156102) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9076770979996205891734) (lf 101166881374256) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17249001705)) (node (node (lf 1253401) (lf 105565330604086) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 127552476479496) (lf 12416622745) (lf 12416622745)) (node (lf 15101321375) (lf 129756868477016) (lf 15101321375) (lf 15101321375)) (lf 3211529)) (node (node (lf 4362330137) (lf 1130493675953225742) (lf 4362330137) (lf 4362330137)) (node (lf 9445602264933595545776) (lf 6789140490831622602772) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16040911047) (lf 3490145))) (node (node (node (lf 13490004103) (lf 139649520484396) (lf 13490004103) (lf 13490004103)) (node (lf 130304007577765) (lf 1130538757541249062) (lf 130304007577765) (lf 130304007577765)) (node (lf 1513271053890756680) (lf 7969741127546529169444) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 132507192107185)) (node (node (lf 99516071190675) (lf 94568469331996) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573477) (lf 1130533264412213352) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709622509769) (lf 9076689893756261417008) (lf 123709622509769) (lf 123709622509769)) (lf 1153056760913527000)) (node (node (lf 48932092846101) (lf 96767426125872) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056383) (lf 6493920523659648335884) (lf 2056383) (lf 2056383)) (node (lf 141302345441489) (lf 7969930297422576746566) (lf 141302345441489) (lf 141302345441489)) (lf 3227941)) (node (node (lf 15369412773) (lf 1130538755930636302) (lf 15369412773) (lf 15369412773)) (node (lf 1646665) (lf 9445561709443177447444) (lf 1646665) (lf 1646665)) (lf 1974505) (lf 3482023)))) (node (node (node (node (lf 80273610948740) (lf 86871619387416) (lf 80273610948740) (lf 80273610948740)) (node (lf 11208532105) (lf 891797948437413910) (lf 11208532105) (lf 11208532105)) (node (lf 1044953874766045382) (lf 8560027923010472411158) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 8855504637150434525356)) (node (node (lf 112710479093893) (lf 1490998) (lf 112710479093893) (lf 112710479093893)) (node (lf 91277957943850287122169870) (lf 1130537659237564472) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510599237781) (lf 134151425392676) (lf 121510599237781) (lf 121510599237781)) (lf 9224480056519836713138)) (node (node (lf 47830836387863) (lf 8264952087519248678956) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669463) (lf 6789077433839769534472) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056413) (lf 9076689898154307928120) (lf 2056413) (lf 2056413)) (lf 9445881521099197104318)) (node (node (lf 237595) (lf 1130538755527983112) (lf 237595) (lf 237595)) (node (lf 1564735) (lf 6789077437138304417806) (lf 1564735) (lf 1564735)) (lf 1876069) (lf 3178809))) (node (node (node (lf 1543577607) (lf 100066027552796) (lf 1543577607) (lf 1543577607)) (node (lf 15637880969) (lf 11007123492) (lf 15637880969) (lf 15637880969)) (node (lf 114912724082829) (lf 8560117995003019984918) (lf 114912724082829) (lf 114912724082829)) (lf 17114718439)) (node (node (lf 96217938911371) (lf 123159530176596) (lf 96217938911371) (lf 96217938911371)) (node (lf 1369155863667154990) (lf 16375832692) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 122610110881943) (lf 101166210285606) (lf 122610110881943) (lf 122610110881943)) (lf 17114783959)) (node (node (lf 118209782161559) (lf 9371900848231422787630) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 9076590792574226530312) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 130855172161606) (lf 15101305037) (lf 15101305037)) (lf 1157564758318907584)) (node (node (lf 1302559) (lf 936833944040112140) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 135249460641806) (lf 17114325175) (lf 17114325175)) (lf 7047274567) (lf 3457353))) (node (node (node (lf 11208417415) (lf 123155906297886) (lf 11208417415) (lf 11208417415)) (node (lf 26941055082509) (lf 16845684774) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978771065159878) (lf 8707800033984021921814) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 70926084186161)) (node (node (lf 7748434236364146507923) (lf 7379562404179991855128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308936883) (lf 1044949473161969744) (lf 16308936883) (lf 16308936883)) (node (lf 48934106603593) (lf 8707691961886615994416) (lf 48934106603593) (lf 48934106603593)) (lf 16577798329)) (node (node (lf 48929945346069) (lf 8855337975369133785142) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581241) (lf 135249057988616) (lf 1581241) (lf 1581241)) (node (lf 2089183) (lf 140751984918616) (lf 2089183) (lf 2089183)) (lf 3195149)) (node (node (lf 6509797401) (lf 10403037198) (lf 6509797401) (lf 6509797401)) (node (lf 1153027620096901296) (lf 91269397528596) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 15503777959) (lf 3211625))) (node (node (node (lf 13490135177) (lf 109962840309806) (lf 13490135177) (lf 13490135177)) (node (lf 103915460010125) (lf 1130512369932877872) (lf 103915460010125) (lf 103915460010125)) (node (lf 16175079633) (lf 96768029491236) (lf 16175079633) (lf 16175079633)) (lf 132507057856721)) (node (node (lf 86321931657349) (lf 116558702215196) (lf 86321931657349) (lf 86321931657349)) (node (lf 103915996881045) (lf 1130538761970434152) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441666201) (lf 8707908134668730171440) (lf 119311441666201) (lf 119311441666201)) (lf 1153056760108089528)) (node (node (lf 48932092846089) (lf 1130485978969063432) (lf 48932092846089) (lf 48932092846089)) (node (lf 1400987) (lf 6493929530858903093260) (lf 1400987) (lf 1400987)) (node (lf 1153045214564942032) (lf 9076843028238220197958) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162407)) (node (node (lf 1026919682631049348) (lf 747682760227078164) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57730333745223) (lf 127553281785876) (lf 57730333745223) (lf 57730333745223)) (lf 16040960235) (lf 3228023))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 1324114368627269638) (lf 1130512368053829652) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 57729796874249) (lf 7969930269934786052116) (lf 57729796874249) (lf 57729796874249)) (lf 9224444023324234301610)) (node (node (lf 11476770955) (lf 1425454) (lf 11476770955) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 1130531061630828592) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16309199059) (lf 101166076067876) (lf 16309199059) (lf 16309199059)) (lf 9445818464107210014896)) (node (node (lf 117110136316053) (lf 100066161770526) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759956) (lf 5534689829625983565832) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101272265) (lf 9445795912016963928112) (lf 15101272265) (lf 15101272265)) (lf 2056427)) (node (node (lf 119307280507017) (lf 828747552714588168) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575925) (lf 108861046964236) (lf 4362575925) (lf 4362575925)) (node (lf 942181) (lf 9002983999846767853648) (lf 942181) (lf 942181)) (lf 3326247))) (node (node (node (lf 2483134469) (lf 105563317338136) (lf 2483134469) (lf 2483134469)) (node (lf 15637880999) (lf 1044920335768289302) (lf 15637880999) (lf 15637880999)) (node (lf 1663051) (lf 7305658333195195957270) (lf 1663051) (lf 1663051)) (lf 69826572574767)) (node (node (lf 918828891447050372) (lf 131954281152576) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715651750) (lf 13959913552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098997070630109332) (lf 8781541981979301953572) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16443547829)) (node (node (lf 47832447049751) (lf 8855337969871575646252) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 8781325793804024987656) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826971) (lf 9002947957855609290808) (lf 1826971) (lf 1826971)) (lf 70927023611969)) (node (node (lf 1269899) (lf 738675560435449868) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 90169483231246) (lf 4228309039) (lf 4228309039)) (lf 7852564517) (lf 3473723))) (node (node (node (lf 4764852231) (lf 131951865233436) (lf 4764852231) (lf 4764852231)) (node (lf 1044936280432230536) (lf 1044925283906158628) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14027415751) (lf 114359276273686) (lf 14027415751) (lf 14027415751)) (lf 62129856946281)) (node (node (lf 11745222791) (lf 1966192) (lf 11745222791) (lf 11745222791)) (node (lf 12953460911) (lf 17181925504) (lf 12953460911) (lf 12953460911)) (node (lf 118211661586583) (lf 129753513033766) (lf 118211661586583) (lf 118211661586583)) (lf 140204310421719)) (node (node (lf 118209782210711) (lf 7822284277342989189172) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526455) (lf 7969822176946659196936) (lf 12953526455) (lf 12953526455)) (node (lf 8523620447) (lf 127557308317776) (lf 8523620447) (lf 8523620447)) (lf 3227907)) (node (node (lf 999886538786652302) (lf 1071941932861472780) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1581121) (lf 6789077440436839301140) (lf 1581121) (lf 1581121)) (lf 7986798663) (lf 3473749))) (node (node (node (lf 1188963496369373188) (lf 98967589650476) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 90673421238059478307651596) (lf 972868789379727398) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1071978770662473870) (lf 9076843001849941131286) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 70926083956785)) (node (node (lf 46732801155093) (lf 8265042148516679974936) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 1044953871208480856) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 127555160834096) (lf 53332287332425) (lf 53332287332425)) (lf 16443580633)) (node (node (lf 48929945346057) (lf 112163071557696) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548467) (lf 8781623031379431981064) (lf 1548467) (lf 1548467)) (node (lf 6510288977) (lf 130857722298476) (lf 6510288977) (lf 6510288977)) (lf 3162391)) (node (node (lf 1315106070263595045) (lf 1130517865209397262) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 1468229558448218118) (lf 101165002326036) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 13282160193960349040712) (lf 3244397)))) (node (node (node (node (lf 1161938600137375748) (lf 3383707) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15503581351) (lf 1130537656821645332) (lf 15503581351) (lf 15503581351)) (node (lf 119311039013063) (lf 9445705824631253565460) (lf 119311039013063) (lf 119311039013063)) (lf 110016382146554406048989228)) (node (node (lf 7453250302387237781643) (lf 116560312827956) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 16845832248) (lf 1433647) (lf 1433647)) (node (lf 16309182611) (lf 9076626836764408348708) (lf 16309182611) (lf 16309182611)) (lf 7986913395)) (node (node (lf 6641530511650192507012) (lf 8265042151815214858270) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1499191) (lf 7305577260705321746440) (lf 1499191) (lf 1499191)) (node (lf 778333) (lf 118759604551736) (lf 778333) (lf 778333)) (lf 115457138711704186634747966)) (node (node (lf 119309428007049) (lf 1130517864806744072) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094009373) (lf 129751768203276) (lf 4094009373) (lf 4094009373)) (node (lf 1892581) (lf 9445804941206451241048) (lf 1892581) (lf 1892581)) (lf 3457327))) (node (node (node (lf 11074084997) (lf 131951596797976) (lf 11074084997) (lf 11074084997)) (node (lf 15637815461) (lf 1130534358420930582) (lf 15637815461) (lf 15637815461)) (node (lf 15772246155) (lf 7305703369191469744150) (lf 15772246155) (lf 15772246155)) (lf 132507192090799)) (node (node (lf 1171471) (lf 117661166649416) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 16846094424) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106488855) (lf 8781623046772594769956) (lf 48934106488855) (lf 48934106488855)) (lf 69826975031351)) (node (node (lf 100615582834835) (lf 7084369475098456277038) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772813337) (lf 6494001586253917896712) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056395) (lf 8781695115361749106744) (lf 2056395) (lf 2056395)) (lf 17249067201)) (node (node (lf 103914386137229) (lf 792718755963994124) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341855) (lf 8781388847497343172622) (lf 8523341855) (lf 8523341855)) (lf 16443613413) (lf 3547567))) (node (node (node (lf 9597689991) (lf 95668115193886) (lf 9597689991) (lf 9597689991)) (node (lf 11611234443) (lf 1071946881670430756) (lf 11611234443) (lf 11611234443)) (node (lf 16040730823) (lf 130851950936086) (lf 16040730823) (lf 16040730823)) (lf 62129856913489)) (node (node (lf 1543675923) (lf 86871619387416) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 1044943975603830854) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061571270) (lf 8781541983078813581350) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16577896681)) (node (node (lf 7896026202252887867526) (lf 131953475846196) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526453) (lf 108860778528776) (lf 12953526453) (lf 12953526453)) (node (lf 15101321431) (lf 135253889826896) (lf 15101321431) (lf 15101321431)) (lf 3482023)) (node (node (lf 2080612377) (lf 698140415144149006) (lf 2080612377) (lf 2080612377)) (node (lf 8657575985) (lf 7969669061156398088212) (lf 8657575985) (lf 8657575985)) (lf 16577798375) (lf 3440987))) (node (node (node (lf 1188989885655097348) (lf 123156845821996) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 130303739125925) (lf 1071947981182058534) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192781) (lf 6789149506826970382372) (lf 62128917192781) (lf 62128917192781)) (lf 132507192107241)) (node (node (lf 83418980840614172431630340) (lf 86871887822876) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864341) (lf 1130537661385048152) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709622509781) (lf 135251742343216) (lf 123709622509781) (lf 123709622509781)) (lf 17248886969)) (node (node (lf 5972893717) (lf 8265105225299742343240) (lf 5972893717) (lf 5972893717)) (node (lf 1564851) (lf 9445795890026731372552) (lf 1564851) (lf 1564851)) (node (lf 123709890961617) (lf 140753461313646) (lf 123709890961617) (lf 123709890961617)) (lf 3490079)) (node (node (lf 11611185285) (lf 1130534357884059662) (lf 11611185285) (lf 11611185285)) (node (lf 15503909063) (lf 8707691946493453205524) (lf 15503909063) (lf 15503909063)) (lf 1908967) (lf 3375473)))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 1035927981531652230) (lf 1130504671606538262) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125705) (lf 90170020102166) (lf 119310502125705) (lf 119310502125705)) (lf 130307497500845)) (node (node (lf 95118293049483) (lf 112162400469046) (lf 95118293049483) (lf 95118293049483)) (node (lf 25841409253391) (lf 972878684984377400) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544200349672429731860) (lf 127554355527716) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 16577880275)) (node (node (lf 7822230220957683957892) (lf 139648580960286) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 9445399573259522048008) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827037) (lf 135252279214136) (lf 1827037) (lf 1827037)) (lf 141304358953199)) (node (node (lf 972878684850667656) (lf 1071941932593037320) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12685058221) (lf 8707800028486463782924) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 9445840978799563292776) (lf 1990887) (lf 1990887)) (lf 3309873))) (node (node (node (lf 738671712145571973) (lf 94568469331996) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 12416589961) (lf 1130494776941264932) (lf 12416589961) (lf 12416589961)) (node (lf 12249052440094493458444) (lf 7305739397988488773654) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 16175194287)) (node (node (lf 1215997189164187654) (lf 131955086458956) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 62126769446959) (lf 16846258284) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038389123694614) (lf 9076843009546522525732) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16577880279)) (node (node (lf 118208171548823) (lf 9371765740242601426990) (lf 118208171548823) (lf 118208171548823)) (node (lf 1405158271937331224) (lf 7969786148149640167432) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6510321741) (lf 118760544075846) (lf 6510321741) (lf 6510321741)) (lf 17248952513)) (node (node (lf 990895282651873428) (lf 16845471756) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114341567) (lf 118756785979406) (lf 17114341567) (lf 17114341567)) (lf 1892455) (lf 3342663))) (node (node (node (lf 10134610055) (lf 112160789856286) (lf 10134610055) (lf 10134610055)) (node (lf 15771984011) (lf 792724804284579878) (lf 15771984011) (lf 15771984011)) (node (lf 16040681615) (lf 8560181045397803286550) (lf 16040681615) (lf 16040681615)) (lf 70926084186217)) (node (node (lf 12013723795) (lf 7896026202248525037592) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 1130537660177088582) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061472918) (lf 7674674293757002055728) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17249001689)) (node (node (lf 1677910037) (lf 9371810780636921724982) (lf 1677910037) (lf 1677910037)) (node (lf 1515701) (lf 129751499767816) (lf 1515701) (lf 1515701)) (node (lf 1827031) (lf 130856380121176) (lf 1827031) (lf 1827031)) (lf 3260681)) (node (node (lf 6509813785) (lf 747682759824424974) (lf 6509813785) (lf 6509813785)) (node (lf 1153027620231151800) (lf 90169885884436) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040911015) (lf 3514795))) (node (node (node (lf 10268778629) (lf 98967723868206) (lf 10268778629) (lf 10268778629)) (node (lf 103915728511117) (lf 11812429872) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027432137) (lf 8560036937906308562980) (lf 14027432137) (lf 14027432137)) (lf 132507192074449)) (node (node (lf 117108257235091) (lf 7896071240443822080028) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322573461) (lf 1071984265065775208) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101272279) (lf 8707800048277673082928) (lf 15101272279) (lf 15101272279)) (lf 1153056760913526968)) (node (node (lf 3825410057) (lf 698134917183275016) (lf 3825410057) (lf 3825410057)) (node (lf 1466539) (lf 81373255860236) (lf 1466539) (lf 1466539)) (node (lf 9445746397716005191888) (lf 9076734941847163109446) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3260709)) (node (node (lf 15369281669) (lf 698140415546802196) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852103) (lf 108861583835156) (lf 48933703852103) (lf 48933703852103)) (lf 1908937) (lf 3195253)))) (node (node (node (node (lf 1089541) (lf 94568200896536) (lf 1089541) (lf 1089541)) (node (lf 15637733541) (lf 1130512368188047382) (lf 15637733541) (lf 15637733541)) (node (lf 972891882211819656) (lf 8781388851895389683734) (lf 972891882211819656) (lf 972891882211819656)) (lf 1080994218401956012)) (node (node (lf 112711552835717) (lf 109964048269376) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384971407) (lf 1130538758749208632) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704738771093) (lf 135250937036836) (lf 134704738771093) (lf 134704738771093)) (lf 2007157)) (node (node (lf 47832447000599) (lf 98967589650476) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 82472499068936) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810587) (lf 9445624779629170049080) (lf 1810587) (lf 1810587)) (lf 9408965512754617893054)) (node (node (lf 253979) (lf 1153006725885853704) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 7674521152677973508110) (lf 4362592311) (lf 4362592311)) (lf 7315726437) (lf 3211577))) (node (node (node (lf 2617319431) (lf 105563585773596) (lf 2617319431) (lf 2617319431)) (node (lf 828759099600830600) (lf 16845668388) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 130306155323533) (lf 8781478923887937257494) (lf 130306155323533) (lf 130306155323533)) (lf 16040911023)) (node (node (lf 10671480971) (lf 1736788) (lf 10671480971) (lf 10671480971)) (node (lf 1369155863667154988) (lf 16846323828) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 135804250415303) (lf 108862791794726) (lf 135804250415303) (lf 135804250415303)) (lf 17114783927)) (node (node (lf 100615985488019) (lf 7896026217641687826484) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107974297) (lf 9445525674049088651272) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101304989) (lf 134153707094086) (lf 15101304989) (lf 15101304989)) (lf 3162371)) (node (node (lf 2080563215) (lf 972862741059141644) (lf 2080563215) (lf 2080563215)) (node (lf 12819226783) (lf 140747018862606) (lf 12819226783) (lf 12819226783)) (lf 7047274535) (lf 3391821))) (node (node (node (lf 13355901063) (lf 131951999451166) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416805) (lf 891803996086911014) (lf 59926672416805) (lf 59926672416805)) (node (lf 999913480043151502) (lf 9076734915458884042774) (lf 999913480043151502) (lf 999913480043151502)) (lf 62129722499121)) (node (node (lf 1220629) (lf 7896071238244798824472) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 1130531063778312272) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603545) (lf 8781478938181588418608) (lf 48934106603545) (lf 48934106603545)) (lf 16577667257)) (node (node (lf 1677910025) (lf 109963377180726) (lf 1677910025) (lf 1677910025)) (node (lf 12953526425) (lf 140746616209416) (lf 12953526425) (lf 12953526425)) (node (lf 1826975) (lf 129757942218856) (lf 1826975) (lf 1826975)) (lf 3244301)) (node (node (lf 6510092317) (lf 16845488142) (lf 6510092317) (lf 6510092317)) (node (lf 1630279) (lf 6789194534027151147028) (lf 1630279) (lf 1630279)) (lf 9076870068535266164902) (lf 3228009))) (node (node (node (lf 900803497552822404) (lf 116559910174766) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130304812884133) (lf 1130517867491098672) (lf 130304812884133) (lf 130304812884133)) (node (lf 1080987069898653896) (lf 7305703376888051138596) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 141303419347153)) (node (node (lf 99516339658901) (lf 131951865233436) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702859460757) (lf 1130537662727225452) (lf 134702859460757) (lf 134702859460757)) (node (lf 14564384921) (lf 8781695110963702595632) (lf 14564384921) (lf 14564384921)) (lf 1153055660596461752)) (node (node (lf 84122774184073) (lf 738675560167014408) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056363) (lf 90169349013516) (lf 2056363) (lf 2056363)) (node (lf 1153045214564909264) (lf 9445777909713082318918) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3211559)) (node (node (lf 1368103) (lf 1130494775867523092) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 129752305074196) (lf 48933166964745) (lf 48933166964745)) (lf 15906726091) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3219847) (lf 90119) (lf 90119)) (node (lf 1324114369164140550) (lf 1130522263658627092) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 57730333745161) (lf 9002947938064399990804) (lf 57730333745161) (lf 57730333745161)) (lf 1941613)) (node (node (lf 13624254603) (lf 100067638165556) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 1130533260654116912) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916691) (lf 7305739405685070168100) (lf 14295916691) (lf 14295916691)) (lf 8892402629997261095088)) (node (node (lf 99516339626117) (lf 9371765731446508404766) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 6493920521460625080328) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622395033) (lf 9445804919216218685488) (lf 123709622395033) (lf 123709622395033)) (lf 2089087)) (node (node (lf 101715094446217) (lf 10402988040) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575917) (lf 114358605185036) (lf 4362575917) (lf 4362575917)) (node (lf 942183) (lf 9076770976141740277840) (lf 942183) (lf 942183)) (lf 3375405))) (node (node (node (lf 2483200005) (lf 109961363914776) (lf 2483200005) (lf 2483200005)) (node (lf 15637733513) (lf 1130531059885998102) (lf 15637733513) (lf 15637733513)) (node (lf 1679563) (lf 7674593214670058078230) (lf 1679563) (lf 1679563)) (lf 13503584177088541573222)) (node (node (lf 918828892453707914) (lf 1572928) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8781442908838841073806) (lf 16846028880) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098999269854716052) (lf 9076689887159191650340) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 16443416757)) (node (node (lf 84022336846697872777953286) (lf 116559775957036) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 9445408580458776805384) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 8781623057767711047736) (lf 1728715) (lf 1728715)) (lf 70926084087873)) (node (node (lf 1286173) (lf 1130493675819008012) (lf 1286173) (lf 1286173)) (node (lf 8523341879) (lf 7305649321597894688782) (lf 8523341879) (lf 8523341879)) (lf 15906709733) (lf 3522875))) (node (node (node (lf 2617434119) (lf 1277980) (lf 2617434119) (lf 2617434119)) (node (lf 1044936280432214152) (lf 1130531060825522212) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 16040730827) (lf 118757322850326) (lf 16040730827) (lf 16040730827)) (lf 70926084202605)) (node (node (lf 11745353871) (lf 2080894) (lf 11745353871) (lf 11745353871)) (node (lf 16174686383) (lf 936857584546742342) (lf 16174686383) (lf 16174686383)) (node (lf 135804116164759) (lf 134151559610406) (lf 135804116164759) (lf 135804116164759)) (lf 140204310421687)) (node (node (lf 6715326495144419672198) (lf 105565196386356) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639129) (lf 8781478916191355863048) (lf 12416639129) (lf 12416639129)) (node (lf 6510338079) (lf 129756331606096) (lf 6510338079) (lf 6510338079)) (lf 3260675)) (node (node (lf 999903581552459926) (lf 1098963530625744908) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362543153) (lf 82473304375316) (lf 4362543153) (lf 4362543153)) (lf 7986798631) (lf 3424599))) (node (node (node (lf 1188989884648439812) (lf 105564659515436) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 97318390292645) (lf 1130522264866586662) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 9445777883324803252246) (lf 1712209) (lf 1712209)) (lf 111225898279995991998988336)) (node (node (lf 29139004465157) (lf 8855337958876459368472) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339638579237) (lf 1130531064315183192) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287332377) (lf 129754184122416) (lf 53332287332377) (lf 53332287332377)) (lf 16443580601)) (node (node (lf 48932092846103) (lf 116561118134336) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548459) (lf 9076770936559321677832) (lf 1548459) (lf 1548459)) (node (lf 106390194929471084095537232) (lf 135255768875116) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3277079)) (node (node (lf 1315106069726666756) (lf 972862741193359374) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12027736550504451858438) (lf 7305739396888977145876) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1621353597059760200) (lf 3162479)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 12282290311) (lf 747682760361295894) (lf 12282290311) (lf 12282290311)) (node (lf 128107132035271) (lf 6125057705276382412822) (lf 128107132035271) (lf 128107132035271)) (lf 132507057873069)) (node (node (lf 1155085) (lf 1474612) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 891813891691561016) (lf 26941189316623) (lf 26941189316623)) (node (lf 1089988771796639890) (lf 108862657576996) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16577896691)) (node (node (lf 7822122132367603810436) (lf 112160789856286) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772698647) (lf 7674512142180183867400) (lf 31339772698647) (lf 31339772698647)) (node (lf 761931) (lf 127555697705016) (lf 761931) (lf 761931)) (lf 115457138711704186634616894)) (node (node (lf 828746454143238280) (lf 1130522262853320712) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559221) (lf 130851279847436) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 8781713156148537688168) (lf 1925349) (lf 1925349)) (lf 3178801))) (node (node (node (lf 10000375941) (lf 1245208) (lf 10000375941) (lf 10000375941)) (node (lf 12416491657) (lf 1130537656955863062) (lf 12416491657) (lf 12416491657)) (node (lf 1679437) (lf 7969786155846221561878) (lf 1679437) (lf 1679437)) (lf 16175194343)) (node (node (lf 25840603750407) (lf 123158724870216) (lf 25840603750407) (lf 25840603750407)) (node (lf 1450033) (lf 15570526312) (lf 1450033) (lf 1450033)) (node (lf 65426915254295) (lf 9076770951952484466724) (lf 65426915254295) (lf 65426915254295)) (lf 13798732086116386390070)) (node (node (lf 118207768879251) (lf 7379517380278345973806) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558553) (lf 7305658325498614562824) (lf 35737953558553) (lf 35737953558553)) (node (lf 1663131) (lf 9445804923614265196600) (lf 1663131) (lf 1663131)) (lf 141304358904001)) (node (node (lf 121506572181645) (lf 1130500272888872972) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575607) (lf 9076536752677232869390) (lf 12953575607) (lf 12953575607)) (lf 15906676901) (lf 3162439))) (node (node (node (lf 10134560903) (lf 100066161770526) (lf 10134560903) (lf 10134560903)) (node (lf 15772000427) (lf 1130537657895387172) (lf 15772000427) (lf 15772000427)) (node (lf 14027382927) (lf 135249997512726) (lf 14027382927) (lf 14027382927)) (lf 62129856913457)) (node (node (lf 10134659219) (lf 7379481339386699038744) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607917) (lf 1130531063107223622) (lf 132504104607917) (lf 132504104607917)) (node (lf 8191327264458147414166) (lf 7969930279830390702118) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16577896665)) (node (node (lf 7896026205551489900678) (lf 7379562420672666271798) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288703129) (lf 114358336749576) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843423) (lf 140751448047696) (lf 1843423) (lf 1843423)) (lf 3547567)) (node (node (lf 4362330141) (lf 1130485979371716622) (lf 4362330141) (lf 4362330141)) (node (lf 96718788228421268288241712) (lf 6125057704176870785044) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 15638257863) (lf 3318163))) (node (node (node (lf 10268778631) (lf 131952938975276) (lf 10268778631) (lf 10268778631)) (node (lf 103915728511141) (lf 1130534359494672422) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192777) (lf 91270471270436) (lf 62128917192777) (lf 62128917192777)) (lf 141303419363565)) (node (node (lf 83418980840616371656237060) (lf 6641602571436743295004) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64324987297813) (lf 1130538760896692312) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384981) (lf 140749300564016) (lf 14564384981) (lf 14564384981)) (lf 17248755897)) (node (node (lf 31337759285257) (lf 116561923440716) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564843) (lf 9445804897225986129928) (lf 1564843) (lf 1564843)) (node (lf 141302345474265) (lf 140753863966836) (lf 141302345474265) (lf 141302345474265)) (lf 3178789)) (node (node (lf 15369347237) (lf 1098963530759962638) (lf 15369347237) (lf 15369347237)) (node (lf 14430036103) (lf 8781478922788425629716) (lf 14430036103) (lf 14430036103)) (lf 1908965) (lf 3408241)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 11879637157) (lf 10403102742) (lf 11879637157) (lf 11879637157)) (node (lf 128106595147913) (lf 7305649325995941199894) (lf 128106595147913) (lf 128106595147913)) (lf 1080994218402152652)) (node (node (lf 112710479093899) (lf 116560447045686) (lf 112710479093899) (lf 112710479093899)) (node (lf 34637770711055) (lf 1130522266074546232) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311307530389) (lf 129753378816036) (lf 119311307530389) (lf 119311307530389)) (lf 16577880243)) (node (node (lf 7822230220957885309060) (lf 7379481350381815316524) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407855638) (lf 6124994647185017716744) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810643) (lf 140749837434936) (lf 1810643) (lf 1810643)) (lf 9445881521099734106334)) (node (node (lf 972878684850651272) (lf 1130534357481406472) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12685058205) (lf 6051198666989325418510) (lf 12685058205) (lf 12685058205)) (node (lf 1990891) (lf 9445804952201567518828) (lf 1990891) (lf 1990891)) (lf 3424567))) (node (node (node (lf 1105927) (lf 95667980976156) (lf 1105927) (lf 1105927)) (node (lf 15637881009) (lf 1130500274499485732) (lf 15637881009) (lf 15637881009)) (node (lf 12249124497688531386380) (lf 7674674279463350894614) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 17114718443)) (node (node (lf 1215997190170861574) (lf 1671244) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 62126769446957) (lf 15973179502) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804250415315) (lf 96768163708966) (lf 135804250415315) (lf 135804250415315)) (lf 16577880247)) (node (node (lf 100615582834823) (lf 9371810776238875213870) (lf 100615582834823) (lf 100615582834823)) (node (lf 1405158271937314840) (lf 8707655911099364409352) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 6241820749) (lf 127556637229126) (lf 6241820749) (lf 6241820749)) (lf 17248821441)) (node (node (lf 990895282651873420) (lf 891797947766325260) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292335) (lf 127552879132686) (lf 12819292335) (lf 12819292335)) (lf 7449944167) (lf 3375433))) (node (node (node (lf 11208351879) (lf 116558836432926) (lf 11208351879) (lf 11208351879)) (node (lf 1053937981860438154) (lf 1130504672680280102) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14966907023) (lf 9445624760937472376854) (lf 14966907023) (lf 14966907023)) (lf 62129722695761)) (node (node (lf 14161207443) (lf 8264961083723387158552) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 1130538759688732742) (lf 12282405043) (lf 12282405043)) (node (lf 1777753) (lf 7969822198936891752496) (lf 1777753) (lf 1777753)) (lf 17249001657)) (node (node (lf 13745439023113) (lf 7896107283534492270646) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 130851011411976) (lf 12416622745) (lf 12416622745)) (node (lf 17114587351) (lf 134154915053656) (lf 17114587351) (lf 17114587351)) (lf 3293449)) (node (node (lf 6510092319) (lf 828747553117241358) (lf 6510092319) (lf 6510092319)) (node (lf 1153027620231151792) (lf 7305649324896429572116) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16577781959) (lf 3342691))) (node (node (node (lf 110511187370117) (lf 100067235512366) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304812916909) (lf 16845766704) (lf 130304812916909) (lf 130304812916909)) (node (lf 15101206733) (lf 9076545771971115532324) (lf 15101206733) (lf 15101206733)) (lf 141303419363505)) (node (node (lf 99516339626131) (lf 8855355975473992138780) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702859493557) (lf 1130534363923857512) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709622509721) (lf 8707836077074692112432) (lf 123709622509721) (lf 123709622509721)) (lf 1153056760913395896)) (node (node (lf 5972893705) (lf 698139315229851656) (lf 5972893705) (lf 5972893705)) (node (lf 1466523) (lf 7674512144379207122956) (lf 1466523) (lf 1466523)) (node (lf 1013431976714764496) (lf 8560262136579375169606) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309861)) (node (node (lf 99517413499013) (lf 738675560972320788) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 114359142055956) (lf 57729796874311) (lf 57729796874311)) (lf 1925227) (lf 3277173)))) (node (node (node (node (lf 872488965) (lf 95667712540696) (lf 872488965) (lf 872488965)) (node (lf 11879637129) (lf 936833944711200790) (lf 11879637129) (lf 11879637129)) (node (lf 1044949476249747592) (lf 9076536757075279380502) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1067481769849749676)) (node (node (lf 112711552966797) (lf 112163071557696) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015105872015) (lf 1153022670079524920) (lf 105015105872015) (lf 105015105872015)) (node (lf 1098999269854716114) (lf 140748495257636) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 13724904574675183108148)) (node (node (lf 30238650327059) (lf 8855301941074556616748) (lf 30238650327059) (lf 30238650327059)) (node (lf 7010591510958326464662) (lf 7305586267904576503816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827027) (lf 7969930289725995352120) (lf 1827027) (lf 1827027)) (lf 2105473)) (node (node (lf 1286299) (lf 698136016963354636) (lf 1286299) (lf 1286299)) (node (lf 4362592303) (lf 6125057700878335901710) (lf 4362592303) (lf 4362592303)) (lf 7852597349) (lf 3277113))) (node (node (node (lf 4764803079) (lf 109961632350236) (lf 4764803079) (lf 4764803079)) (node (lf 1044936280432230564) (lf 891802896575283236) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1062970472298815690) (lf 9076626829067826954262) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 17114718383)) (node (node (lf 11745222795) (lf 123159664394326) (lf 11745222795) (lf 11745222795)) (node (lf 11879702701) (lf 16510050422) (lf 11879702701) (lf 11879702701)) (node (lf 119311441649815) (lf 114360350015526) (lf 119311441649815) (lf 119311441649815)) (lf 16577781975)) (node (node (lf 118208171532435) (lf 8855256909476329340980) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639157) (lf 101164197019656) (lf 12416639157) (lf 12416639157)) (node (lf 14832803997) (lf 135253218738246) (lf 14832803997) (lf 14832803997)) (lf 3187075)) (node (node (lf 86441664369572064459407374) (lf 1044920335097200652) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325167) (lf 8707800029585975410702) (lf 17114325167) (lf 17114325167)) (lf 7986864231) (lf 3244369))) (node (node (node (lf 13356032135) (lf 1294366) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416781) (lf 1130512369261789222) (lf 59926672416781) (lf 59926672416781)) (node (lf 1071971074081079438) (lf 8560262110191096102934) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 70926084153425)) (node (node (lf 29139004465171) (lf 105563317338136) (lf 29139004465171) (lf 29139004465171)) (node (lf 16308953267) (lf 1071971070926241872) (lf 16308953267) (lf 16308953267)) (node (lf 53332287348809) (lf 108863462883376) (lf 53332287348809) (lf 53332287348809)) (lf 17248985321)) (node (node (lf 3825410071) (lf 131953610063926) (lf 3825410071) (lf 3825410071)) (node (lf 1515673) (lf 7674737322161552801800) (lf 1515673) (lf 1515673)) (node (lf 17114587295) (lf 134155988795496) (lf 17114587295) (lf 17114587295)) (lf 3162383)) (node (node (lf 6510092313) (lf 891797947900542990) (lf 6510092313) (lf 6510092313)) (node (lf 56630687899719) (lf 96766955749396) (lf 56630687899719) (lf 56630687899719)) (lf 1908841) (lf 3260777))) (node (node (node (lf 1138699) (lf 117659421818926) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 972874286937866288) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 7969786163542802956324) (lf 1728595) (lf 1728595)) (lf 132507057660081)) (node (node (lf 117108525703317) (lf 94568603549726) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702322458773) (lf 1130538762373087342) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272277) (lf 9445777897618454413360) (lf 15101272277) (lf 15101272277)) (lf 1040507)) (node (node (lf 101715094462613) (lf 1130493675550572552) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056347) (lf 8707610877302113878028) (lf 2056347) (lf 2056347)) (node (lf 1153045214430691536) (lf 8560262142076933308496) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3227943)) (node (node (lf 30239724199943) (lf 1130504671472320532) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259986953) (lf 135249863294996) (lf 57729259986953) (lf 57729259986953)) (lf 15906726059) (lf 3277175))))))
set_option maxRecDepth 524288 in
private def p23707 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fac3c08eb488c705bc1768edc88bf117c29084629dbb0c4470b8eb48ebf20143af47e98ffa1fa2758c78f05711dee3bd88050f363ac2406c5510af50aee1e382ba8f4320343d083609db717bc2cc48cf9196233c1de81c29db30c3c7554ed783123b56015807c9d4b012c7528eaa9da73a1c05a48018d6220043c244a78d860c92252c4a50a2e129a752cea50f093b4605a87610f613b3e29f81b29d9b149c29084cc9d97081415d878f8f1e1dea764c36705451d9640287649d8f1604762c30f040d3b0e29384cc8c4f1c243134e838b9e104c7414ea3862a3a4c7558ea30f653b0626185309c1317342098e089d7f17041f24ebd8d66166275dc03f0ecd20063d488008ff320143fc4eb9800a04a275bc03d1d6b171c71f406d8bf6186a035c06b000201b2759c17f1bf53ac61e383349d5f172454d4ead8b8e0c541034eab8b92081a71bc163061e38dc0354ea9851e0812753c7b31d460812752c7a90f6a38f23b3c5c509560f9a13ac3c10abe071a134c27504d20e0226ac4d50f09049e0af830f024e1d9c1034ea38f9e1e0a74ec7b31d3a1782750c5970c813a7e2ce85e6897712ec25cc4b90a613a763e787e09d370a4410244d58f521ed41f244d389a6147c26a4e9989e23a5e24184d09d2b00ec094800500d139ee18a8e7a9d27171425883e68eaf1f3c3ab4e918bae0c9e02983f0864b0c941b683269d1f00a47284e8d829a004c03e4e8b8622081c71685e89d130a3c10280b11d0f1dfc3b0c7fd0ec13a162ca8e83897e0fc2740c013001e051a73fc00f029139f61028e3500d139ee2de8047040d1d9e3c0830b8fd61d9a183c30b06ca0c1a73cc5391cef15342bb4e75826a15642684e7388f6376e2a7857a829f0efc6ed414b829e005c0a54e71884e1172310c5051b05187600c80971b75163e310858f0c391e2e3f9878a9cdf06cc0678dba9cdb16ec2f34e6b863a0c6c11f4e698bf61902733c083014107261b483630aa60722732c0bd0035398e1dc83bd042939861db831e9cbf033c0a44e5d8b1a163c3204d838e6e15f26bfcd831afe19146c04e4f82f205b45f447e38f521f8a3c4ce4f0f111cfe39f87d89cb7009413081e69cb3033c0894e5781a6366a72ac0830191394e2aa85309ca3020c0524e4f9012203a6e0c1a11b8214c2724c0f91c9139362ec82148f5b14543d64e4b8a9e15dc3d6c51908b515fe1ad83d88afb15fc28a857c8f4f205c1b087ad0f4d200e18b88110f2f200c3cb4e498a7e366a6eec3bd1bb9234624988d0836f067c0db4e4786b60f42722c0830145390e0d2819f01451fd640387f49c83093400d4a9b807e2a6a71fc311040d1ebe3a8873f8e7e1ebc1f24e3d8b920f923fbc04b07cd1a8635087750fd61fda71dc2d7070138e62ea85989c6f081c71acdb10ea138ce06b84b9091d38c603387718ee2201c3a947938ffa1e4a717c5e5040a38b66d887d88f831f3c3e0478f900a1e3a54dc3e500ce1ebc4028750941b2a6c1748a0c9c57013422e47c390061f0a714c5990e061a542984b75804a2dd2713c8050f5d389628e852f0881388e027807c978b05a40ae8175178927d640d81cf104925e6026805308b925de4fa897902aa25da4fac16902ba27d2348c7030d2138863ae87729c3f109c2204e1d8a9e15da348c6910a61386e17485a1004e07a270cc047061e081470bc3331c2b1dec402879a9b6b092c04480c88a1f033c08740ab8abe0f0438d40a7814e00440554439877236d20e3c1a1038d045e2a88116886f10dc287843887b714cc2728566822f1c0439883b50e3504460888013022d0f661ed836307b11d0e245844f099d1d0600687430e81384e043843b014938466d387d09c1f193c2db85e89c1b16840f34e0b8646134416b84830229382625e83f09c0f16dc32585e89c0b0b7c1c04e03881e38062e783f09bff0b5c1904dfd9bee1e726f9c19f1be537ee067814c8e3b1c0438e479f8fd61e7a3f3c7d9098b20143f3444b888a112c262853093db27b44f585309bf31f6c6fbc8070ee137d625f840d07e11de6067803305fe044a3a4c7490ef102360d2808c8f971fac3e54df38a620dac0dc4df18a76109c23b84409bdf07b400d4ded889e11341544deb8e0208542ea85d90e3937a606781469b3b14f46ce4de7873206d26f2c10901f2006a6f1c0f50206006a6f0c0c71bbf092c15441b58a7e06d26eec55d0342031c0e44dd5833e37526edc7010ab618fc38d4dd98bb608523aec7fd0eb936662858d989ba7067c6e947638fd61d8a3f2c7fd0fc9375e29d84408f9320243c447c78faa1f223a5c74b0f8d1e663e487d50f3137562a08dd3872606da6cfc5411b3d37462fd86189b9f0b146e54dcd8fe2199a405c24b05491fc6405880d0fd91d363a687f09b970d641e842ad86ea0ab26e4c09b036d371e12582869b8b04ec0c84db9873a36e26e1c1eb072a0a026e0c0d7038d36fe24084b29b7b0e5c07e8d9a9b7706dc0d98397022536e616a83169b6f0d1c0ca4db5834204cc0e34db38ede36c6402877a8f57205c1e7874f8e9e1eaa6d7c06f026e06523c6c7f30f1936b6067801a9b5706840e44da983e2090a3b5c80d0ed51db63ea876c9b4f20344054da586ca0c826d1c34d071e0f426d0c3950505367e0cf809f1b3b0e640db41b5833e03fc0da4d9b833e06d26ccc07b032d) (q (ReplayFast.packedGroup 6 0x2ebc5d58b9f175a011c6554c1990a60c946098f411e7e224a4acc893024a22b24abc2d901b52436251885912ae014c6408ed91c023a446488f0918ee0d7c1928ea312b2243460c8c7292af255c5d448599922128c45d8189031a3aa465682271922128c45d8189031a3aa46488cad18ee30545d281bd1ea21b6442c4f5188be156c3198e7110ba11ac42a4ea980a6380476c8ea917493d3e0298e011db23aa66378ea918291d163b087449d53010c5ea8c95190a03340de8126983f14842bb4c19861e224a4accc19183e303c2b2831112b124360de8565121922ee75480531c0222ec649496d99221594746896c92af2e640298e911db22ebc5cf8315095e255c7a6c34b064917ae3ec85e98bd616042f44f4b8aa607127a3c8af1e8e3d2663b88529e8f06f42b28c189e8b014c7004f43947e29042984c8d98360fdc60b4c778aba071242cc32510b2213c43086ad191a3cfc63b4f41837a303a609c1bd18253cfe1878311183d3cf60098f3b809e2392777c5c91d0d128e02784a3002601d447248bb88023252251c8bb094608ec64248bb809e22ec0c2807c9dc7010c7774ca18b7a08123e0c7c10fc132062e983f098ff322c1fb8c8697af31f41fb8c80972f08d464248bb89463cec79f8e8d19223b8c0278f3d11ca033c6488bd7172e088c64488bb17a52f5e6488ca111762f5a5cbcc911dc631fc5cb88bb8aca05b445d4f3d83063cf279fcf3b09463a346488ee3046a3cf66448565115d3cee251804f19220fc42e98f091d463ce60c1807c9d0f010c14782051d0e02da751cc89191615947514f379d0e0802797c6fd0d1e1bea63fcf2f175231fc7868c729d4f3a9c71e4f358b3e17aa799c0451de316ec3318ef09dd7033c4724bd18bde1b64372869b0b31239e77588e6979f1cdc1ec4b979e5e2f445cb8f0d179d3cc639c83d89e5b154c6d54f218e5615f2789c53d03653b8e7718ca107ee32a2786ce3d0b920a3c7534f099c3a153c7914ea99d52324a251c04f094601f277ec0450cc616ec1fb8ef187ca389c3ec85e89dd7236c763c73507b13a2e6568c909963153c7384caf8aba0f046d54cad992a0fdc6474cab8c9a39ba472c149029a0ee445fc55d1b5522ee26b8c911d1a3b8c47244a3809e06140be8cab195a324c64883290aca128c778823e894732442b283291c023a3445f88af0036136c1fa842b117631f422e83c70a3e145445184a30dbe0f62656ccab030a013c6488239043e32c45d48ca918e6010c2de8cad040e3ad41868caf02a23a442ae845d0856006a656c5bd00861e0c3d98cad19420fdc1f24cad9b621f643bf87e90b7a0fc42e98e8b195932c6648856519623baa751c401115d32c61f885b50ba6006c03f8f2c99570614194804f1922035406b812d1d463b1c63f83c71956089c76c8ca908be328433185d507ee22c431a8214995731fc5d48c91047e31cc700828f0086117c65085cb0b923b2c332865d196232ac2d385fb0b321b7c369869a9d8f32442b28ec7044e3bc676c8eeb9d1a22bc771c40107ea328a76cc5db07e13b1e6488565065208fc7008e8d115e3aa61fa8c8e9d4704b40c28239043e324c64885651d460f741fa8e8d115d3a8e64a8c910802323c4498ee1193a0c446374e8d9c3a153c7894e8b8c9a0a6479041278b7a049a744c0431d1139f602a8e8c9cdf16f47454dc9807a39f26ddc19f1cdd36e60cf8dba901316f478648078b3a3b8a402c5bd1de11ffe2de8f088ffb170477e47f387f63baa3f5c0391ddd118e01e84628faf00f475447d5808e3b1a3e9c04b1d451f3e0258ed88f9b15046e441ab833606aa3dfc32b1b7106fe0ce81be8e1b1bfc38647138dfe1c4a387c6ff0e1d1c2e37f870a8e231bfc38847a98faa1f4a3acc7a90eb11ece3e787b28f771fcc3dd474790121d1a3dec8090f791e963f587fe8f471ff43df475b900e1d6a39ec8050e79162e3eb858a8a271f3428943618f4a0d823a3c7a306c100363a3800c8e8b1d14006473d8e7a0032767c19f1d9d3afe0228ebe9cf313b473c4e8580ba3a12755c04b1d553aee1fe8eba9cb7168c72d4e3d809638f25bac02716e937d602e8df49b3b067c6ce40db8346036a34dc7030d351c5e38087168e331c0438c471b8e021c6a0d8c19f036106ce0cf81b28373067c0dc46058e0a18120e2c1a10389072e0d081ca838706840e14ee18bae3b82055c7010155376602f8dd89e5f01140258b9e9e5b2e946378c9900860a64795ced304093ca6095801a9e4f0d240a54e2d8b7a38b41034f2585ea0e02145c42b0a610a16142836705153c8e28c84609e4318a42c1c5830bc53c7e32785e29e3b1b0c2684f1b810202d278cc01901413c5e20a84bd1d213c5628a8f138a3211723c2c7a90f093c461aa81129e1f145c2664f0d8522193c71744d58b761352785c5bb0e7d3c2675a8e2d9c5a179a783c42708b518762a0861c9e0b1a442988f0381ae123a780c0d30a613bfe2de8ec49dfb3afc14c8ea69df7016c18e8e4c9df3160c2f24ef7804205c40344ef5817e006a779c4ad07cd3bc633085e89ddf16f47544eed810e14c2775c59f1cd93ba62fe85309dcf17ec30b47e38eb21f8c2f24ee58fc61d62771c6590bc93b0671a8064899313247604e8380ba3a0a24bc4970a61115e22b85309dc3017426583f09c2b385419a4edf8ffe) (ReplayFast.packedGroup 6 0x6be0178115033e06bc2984c7980aa36b263ac5c9040931ce7188b9698e303441714c6f804638c46074c6d8ab2071a1b0c5bd007a328410382d5074a0a6c3c6836098d716f42d086630bc930762a8871898371f842f247a18f9e0c3c70b47878b7a179a14bc1bd109d0a562d080230b7a00e43a987511bee36c470681e90fd6328410382d507160a5414b87a10f0e099260bc5a505de01943b881e8982b15646d546938d260b8a609c3c9066d30463aa879f0665303e2d08b9697b3019c4b6c75712d92f5e2dd83ff00462f4e2d087448c07007c54d42578c06095a5d7c6430bd12eae2988ba981a6123a2f0c5a10b6e193c2f08b96974f007c01c80668e8b1f8c03344578b6e1d12229c45308ad2e962e18e9a9747170c3eb4ba185d616940f44b9f85ae0c8a3d1cdfd066511c63d18470973306147114b97804a096c0f347c3808e3b12289c7c30a252df61e38336948f37e42f44a458a2a13422f0cdf70bc125b63f085e8921b120c72948e78a3e15da471c2e91c3637f419b48db80860a3c2de8eca90a700b41424827915a209c08d885291ab207c41282b11039234e1b78286919f15740e348cb81fa0e5c2a08d9a91270a842ea821490b30824063814a89370ee419144978936125a414c0491de5208e1a183d0831306245d24045808a3afc1498ed08ffb0b5c18045e18fb617823e0ce9d07c911ce292852f08b9070e2d38ee6831311cc0228c91038606241f98227043e32547788c7a8cbf164c30b44738312197c0e184730f8232442b287fd044e328a3fec1c30312105c111807b191605e41e3882b0c422092239cc910f82062433183f308e51f060e1821f18f51ece1d983d68f0b0ecc45f4601808e3bfa0e1c1890bea070c64a45eb8a7212820e1c1c3031232441f986010bd62e7c5d08ba70cc6158c2f445eb8bd631ac7998c708c030fcc20a8ba50bd631ac639866308e717a43ee87a30aca11ca2f5cc7b1dc6198c6d885ea838732545d281c3031232443008c6e8e8b0f943268e9c8c0308d45cb85bd008201ec1f98eff061e1e0c6d887b30fb238f4300865f9926105464746018232059c3008325193a12bc46a46018bce17a42cf865f19361b2c64f41c383862e922b1c7d90947389c71e41c3982a08d40c4807300f601e41f981c30946106c2b18a47148a328c63a8c8b008a38f43fe8c7f1d4a1ed4659830d06221e140a6814b196a081400c80d501ae1744300456398de31fc64280430ac605341868745040d158e02180190346035406b8745040e081475a830d0ac6052a3d8c55f1b55158e14c85631c7a389c3ec85e70b3e326c3678c9c8ac70a345208ca7194a17442b147458f061ecc71e8c8e8c030a342b1cf150aba39c429880a50c020b3413483c10c81128e0e18235031201cc03d83f3082a321464884a30ac605e465445638ac605e463945639926010c0b9874517aa0c346fd44a3992232546378c930086128c64d859f1c5a0c340a680cf0ac62f52251c7450622327436584a3193d1d162de8e2d040e166c2ce8db1192e1f6413c85e90c8619346e88c988387062403d83f303862df46378c8f0086020471e8ea50f620c343b0814b037602ca0e1c235031201cc03d8c91082a070a2b1c4a51936124c41444a38cbe158c23987c10bd1070e0e18eeb09462f640bc8bd2894705ac0b68c88838723940678b7d19262f540d4856510323c4c4154189838632440c487451046128c5cc82270446087c5d58ba10cc62e845d1815f078e239a0e1c823044e324425181890e8a208c44980511db2088c10f8859038522be2cf85e690b3324402088af10b2057c7788c8a90b306f442c48af98f206f448641c398fa321c0de815f078e232c0e188da9127014476c8c17008a087c60848238946224c4118f450e8a06245cc88af119e05843788ba8919f2e9c47184b10db62eba457cba7173e2e645d1830f02be234c4718325095a1b645d448939046224c25181890e8a08ec4578cad119e08ec6368f41121b057c42c48cf808a3c345d68c78915f08ec7a28c7118fa321c1478a3f182e06f40af88ce912708e4411c8231749216663b88ca9047208c3a28189094632447518c171836303c71e87b10f463d2441381d303aa227445784730e6e197c61048239922128c0c4874500a632041f885b51046209c456811d0236224a411cc1b181e307402182990c9a08143bf8db10fd21f6477c86288e8b2e9441182271046014476c8e8a816b1d1405a482398de208c11c823b10b2128c4868c8718f2304c777490d8946208c11c8c15061e01040de80b7051e31ea05bcf37016d208e42c8c9112da128c6468823046a2f5c4868c7f8b7a1724651496d98e20fdc63a48239922216463f84a3191a06241878c7f191a057c0de88231832206a45dc28f1e55216625188591176014c1f885b5182a31bc11a8c7b121b06f474348bb80a63b5c7a74859917632420c4c96d121a216425181889127214c60c88929d4706f47a4418983123c5463b88531d4614244574ea383a2075c41f889d19570e4c6cd41c38766070a4b6c90d19562e9c2518b99175212b442c896c995b01146568c0e9823306c7788c109957243442c84a3195532b67868c10995732447468f4698330ee40e14bad861e3a92486c859094632440298e911c023b64640890d031a31dc60c8b991746))) (q (ReplayFast.packedGroup 6 0x1fcc555491d98de178401c8ae908b2279a3f9ca75130e26cc3bb8a3b14ea261c4d987f310d7068c0d2801b00662adc5008e0f003e1f843ab806b03c2054c404c675142d1fce321896d003e01ac5d3806702a600ec33a87f28eef303c63785e10eee00e401d875700d6054c33a8a2b0fe711644e647e5803e3eaa3f1c03f17ad1e56227840d14ea0dec1b4837106ee0aa443d89ed0bb6085476c8df5097a0c8c10c83410502227415888688ee714bc292845a8ebb012c404404581020112305c98714ea26cc3ae85e91c1e198c3308ab7154a2b0c30587511c4e131475d87f3157e1b2c55d475d803e1f6c3f08df70eae303c0358067147605ec01e8a8b043229623a2c5fb1c7119d60d181a1097e0522314c66d1dcd18362c9861e8c1705dc03545f986ee14ac2fd8bd0800f001c53a42058c8a178a003c0071565078601d815700c9001e1b4837b050e3e9c00389871366097c0cf802b140206a441a4007936608147d3801d000e078426285f90c1611444f4460b807e19642ce83ff0b761d122fccaaf0cb216741ff85bb0fc62e9a262c44d1541110e20284591599001e00381e085730fe455241e18a5e1474221825f06d20dec1438fad10d5001e15c85a3172e1ddc3ab82051f4e0074226800718e62e9c01f845113bd001e1b4800704be0dec1438aa107fa2aac55d86750c161bc41b481e106ee0c0c26282eb123913163758a9e800f168c5cb87770eae1dcc3ae825f003a0da41bd828706e217e40498007010231cc032860d0cea1b7c37386e507a613141fe817b151e11644eb44c5952a1314578460d84be0da41bd82870a5e1474221886a8bf30da41bd82870bf1182e32d89288bf3097c1b483711f5a19d436f86e707a62b0c54584c58cb60f2448f42b984be3e9c00e836906f60a1c15c8a3b006607c411884c515162964500816f007a01943a88db11d6a1b3455f44c595162aec50082ed12390ae610e8a3a840b08147d3801d0572182c12e85a303ce1dbc3b984c50fca2adc30585a304ba0a341bd83710bf21924314860d0b823eb46f68aa08f2337dc3c8460b930e00b451d42b986f60dc410282a9051a3e9c00e860b138228ec2d181e70ee61e4c15c86590c92196c32e8af5138a2c0456f844f15a200fc63983fd0dd62ba2305c37b06e2081415282a91f4e00cc146801d0342182c55b86491366097c15c87950eae0194500815302ae05bc50b8a8b0eb70c64740460b807e001c4d98ab70c92097c15c87910eb6024c550844f1f5908161028a3b1366081455b85f9138219242d18e5b0ee61f94305478f85260ae2102cab71f4e1924019802d1366097c4c38a011f4a296414885c3007a0ae43c782049f4b086410e8a8b155e05bc2db8a49100e3b940354a4986e20ddc1f983ff080a101c5508aa51556376476c85db1bea12f419149c194923e944e04a4984b6097c52449ed93da0a4c1478a6c93db14bc292851d0a56275414889ec9f6306940d080c89f5f296414789da9f5b2a9421889b29f5716ec54d4fa99bee1f6c2f14fa78346069400d4fa584ba26927d1c5ad093d022e29f808b010614c41b581b69f4307740ef8818828704fc0a1801a9f3f0bfc7c54f9d877215640a281c69f37156409a81c49f33156409a81c69f2f149c29084d09f2b20f40e8885080db19c403644b7896e14c27c9c54d09ea15da7c8c6e11a093e3e2d686191f1b165c3544f8b8b6207ea155c6bb0aae1c62153c2ab06de0a9a7c4c555025e13f42684f8781fe3b3a7b2c3971ec93e1610483249f0704e40ca4f818a7a36f2798c2d11e613dfe1ac8f7a9efb122c06d4f7b85a23b1a6e7c3b11b9d3de639b8ca49eef0ec41c98f7386ba3dca7bac35d1ead3dce39b83d49ee30e3c1a783d484cb0acc1248609012209927b7cee11db20c827b6c6251ed70eb42a587109ed315442bc4f67885602327b2c0fd036136b62368dac9d4316547504f6381a63d8634a848e9ebf0acc7434f5d871e0f52406c73110193d6e1a883d49eb31cd46594c8d8a7232327abc39307a93d5616283d685930ec416483d69ea7092415982649ea3154439585789e8f14f47a34f4f884e10fa7a4c54d0af539861088e608c1f184c30785989e8f1ccc7394f458e6611ec2be4823875e208a7a0c35d179d3cfe0f582d906013cde0f583009e6718943884f0985ae0c12107c20f063d3bfe29e8d9d1b3600bc04a80f100353be629e8d9a9de7153c778c47b0aed3bbe24380da9bfb14f46fe4ed180de0652765c0fd06093b160f583029d53120c2674ea387da166274ec2cf0e6a0d741ec4e9b8a9a13dc2bc4e8b89ee3872743c6251b5906be24781ae990f16446434e538a7a1cdc6fec5091bf7153c2bc47398a7a1ce26fcc73507ad374e39b835107b1373602e8de89b5b373438847398e7239ca65ac55308711e9e37f86ad05aa1e9a659c3af068a0f52656c375050532a60858d9a994f1f1c3894ca58a9a13d42bc47a78f4e1c4a651c53d1955326e356870e99331cdc64b4c8d8a9a32320d5c38b0a6e024407481aa992f13fc29c8578991b13b42bc47c78f8e2052645c2811913093c30b4c878b2e185a612c20905452cbe29e8dd2963f14f40db4343875e0d0c1ea4b17984a2c7c0258049162d2c7e6128b2f008e2c7a612c03b007a00fc6124c85882e3d1263fcba105d61e8a63ec03900c9) (q (ReplayFast.packedGroup 6 0x91402c805d006e29d44dd80b113d210144f140b180c617844df8a2514d2158c56d801f0102100c0588ae50ea2062c0f08a089377016402e805f006e26ec4df8a2513d229a42b18a9e937700dc02f805d00b226ec297852513aa11824ddc9e3143e26ec5308b01003e02041478a9493ab2acc2fd85af0ba6166402c805d00be00dc3318ba713aa27344cf85bd003e019c3a887571b621f8473d85e513e2167c34789ee974f017402f8b010ea236c47718a58960301ac5d38b0094ab185c23a845c927324e452a4bd384f210f40534b0182ba268a578c13b03252ba621e8e4293eb27d440c49798a5e14944bc4adf8b26186254fc01f174e020454ac0b10ea12a3e1878c7e94a70a3c0b1830f18fa38d4100488b90ca02444454a4386f60da40cf81a50146029c01882829443068c0d2805f003527de71881e69383058c035473d807a019a08fc2990b863caa058c75f1b620804058811f0e79269620285bd17a5110e1fc84428fcb067c0d087e5033e068454f49a190b6073442148d582ba25d2436c407155520d6271811b14411f963f2883303ae210a3f2c1dd039e216a305c52f0a4a118218cc67b08b501e61488eb11749001e1bd83690c160c640d181a51486001c53a8079033e06843f28477109620d40e8886c80db0f441584007800e0c6403c8a7506f60da40cf81a11f4e00b401580750502235403689a11f6226944e2899f0526207c41b81cd109926960cf81a1134a096c4258a8f103926960cf8a4d13a227dc14981a9106d268603c800706d20dec18c8fa7005a0a0446a806d14ea0dc4152822307a21f940cf81a110ce212c0e7883491ab01e400389c10ce219f41bb836906323e9c016802b0b5a0c241bd828100ea29d41b88a9507ae2b7c2278ded11aa26944d089c7138a267c177829310e9235646a825b14a629344e883cd052621e256fc36906e2067c0d083d70a5e0dec29284651f620a94111891d153f3e544514a9588f601e246ac19f034223544258a8f839a20d24e0c00706d20dec18c8fa7005a2702524caa1155e0fec5554079863201e453a837b03460da40cf8377034a088c10d8281003600ac03a83010fca280441a881d01c221924dec3f715411f9654789b2888304ec4de407986f60dc40d281a1088201e415280c880f3110403c87e490d314bc292851d0a5626dc12d8f428fcb1164550444194ea3ebc220456393d20a3c534444194ea26cc1b8837b05460da45248281151e218a03cc3dd06d20dec5248281154a0c6453a80070a5e14742b187730fca110403c83f7155d01e60cf8fa700f222ac41f809110d11f9600385fb06d20dec52482810b4e1f922b1c3dd0a5e14944d489a50ac626fc4f5845a8ac70fdc2b18c6a951f096c51d4a498632068c0d28a43805a006a515c37b06e206940d080c914171164152479587ba1dca206ceaf14b10c6600383190f2a103455785a70a5e147422086290ee527ae2d385fb0fcb19b430c440d86322abc3f2800706f60da42d3840d0bf619b410e82810c3110363f282250f2a10344f586eb13ce261a4f5c40d0f2a29d41b4837107a6261c1b885250e362adc4f38e0915162b0c55f83c90e1222a24f3caab08062a924e0c2810b1d26f63618322932b169c1bb852b0bf6166437386db0d3525b60338e3517491f963f287950a5e0dec29283710a3a06940d0844112da0a94064846092eb00f47608ba492db001c2d3837b03460da40d285fb0cda186c6f782808f2b0c643ca8aae8317068c0cf803305f2062c086479586f60da43058794927326a45368a5d008a275245dc2a51f6121be00f89b28f2b1e5453a837b06e221bc45d82a4923b0f1c1e68a9e917708744d98a3b04b621c2437c86f06d20dc472348838a5e1494232486f800e19ec53a82b191060ac443382b311490ac615882b510dd220e4318883056e21e2049ce2101251e5600385fb0ce21e543f285a70c31224e55083fd15551fce011801f13491f9618c8aae8f8300cc7cf479586d20dec305c281034a068c6f7440d8bea22ca18cc319081a182c3c7c98707fe1312305c5e10631103618c840d0bc3261c2028aa4881b0c6453a840d0c160ffc4d985e1156e113c3278a3b13b6096c60787910f1d178629785250a3a14ac7a185e115a1182e2068a7512ea26544be85e18c9e16dc2d08fa9181d103618c898714ea0dec1b883ff13662adc55085b7089e0aa44ed8081007222ec52c821914910c664c389b3003e24a43ca898714ea182c3f98319136606940d185e1003600cc1bd8371089e37b43e087511b621d94555840d112627ac01c87eb14da176c76c8df509521f92449c64f12720a4c4ed47e593d6282c51587eb019a055c5368129061a08523e0c01f00d62e9c033815313ce00ec33a89cc8f2b1fcc26289870eef1f944d943198fe629d44c383190c9e1ddc4d289c5004611347d589b686331fcc53a89870c161f044e083190f2a247452147c1937a26942d08795136e16ec01f87c08f2b11343ca47f39366177c3f9886b883e22ca3f9c52f0a3a1ddc22080070b5e1784773860b155629d44c3886b0eef29d44c3860b0fca0c6451d8777123917864c389b30fe625b218cc5df0a5e149428e852b1e8631bc2f0803d007200ec5688a5d13be286c4498319048d275e55089c18fc628ea4b6c01f12533eac55047f38c16) (ReplayFast.packedGroup 6 0xa8652989da83fb17ec336864103fa16620c5c18b10de062c0118a3b156601140cf81a504fe0282058c023033e06944378a3b087a02c20c5c0451566062c574879503160f7455980390b4e14942fd866d0c2e10f4738840d034a068415080570191062e559803907ba22cc0c582b90b4e17ec336861708a2389215cc5a70bf619b4297852514a9062e01f80670ea2389c6d88a7500720ae42098a9b0b0217044e28c73043a062a15cc00700ae0ae2209c3dd127227b463a42b99d5e2a6c2e08a6c813b169c1bd83710bf619b42e5859903fa190404e845113a907f6292837106ee14ac35987190dbe1a6a04ec52f0a4a1904062845c80cb1bc413f823c808b29d4022809d156600e403281fd0a5e149422d836906e222cc23c87e507ae1bb41e841fd801e001c01780630a5e0da42928371034a06841f98893025219ec21e86f10dd60f4c23e846509ea1424064891d10b225dc412409d9566027401c406580ca296204ec00f013a001a032c00f000e0114032889315660ae401c406583fa019401c42b9813a0ae2207c5c91d4d0ae600e803d00ce1d446d88e27174a38f45684065801e001c018806300c90a56030846482530ae4550406186f60dc445d4045801e001c01c8063156614bc29285cf008a07f409480610bf228ac23040618b9e00c4017801d001e2acc2d38060813b169c2fd866d0c2e027430c406193ce00f45598a0114762aac0308ef712ea305c3a88ab7157636c42fd85990d1e2afc2e387d708b2276a0f0c40f1165011601c804514b2078414a8225155605c403587530eaa37dc3cf8a8b001e001c018801d14760ba45d08abb0dbe304c56142a9855220841b0c0e310710aa607480e510310a560078007005e28020f0c413116504a600780070062068c292852b0342380c11e835f0db60d24378814709a10196378823c808b003c003802f14022964022806182e20a545554045801e001c0188a3b005e280401c801d06f60dc402289e7044a113c6f68a8b13b637641748c7d061a3042022ce83142e00ec60b86e5157500e6031837b033e0dc4022806107e629d455783ff0bc221b455081e1001e007401780310f1e280451d8ab7089e0aa42d089db00720a4c41b829500ca25d43a9875114b237dc3b285db1db237640f48df509520c3406f8129142d0a560a98157101107865748ab2833300c400d4061955e01140318ab300c2110c0cc806103c20f742628aa483c301140308295144200bc0188a75156e193c0f04295808a01840cc836114b228ac01e806714ea27b414a4361956611d40078e42852b1d446d88ca114b1066603080450ac6180c0178031033229d4331829508b207860d08a3b1402168455b85b70bca1f6c3f08df70eae386c03581e11516054c3ad8a16852b198c018802f156628ec50089db0b4200e403387530eae37dc3f081e90bca0bbc2dc85b715762afc55b85fb0d1e16b471c4199808a180c017800f0ac601840cc806700d600f401d815313f6283c33a817114c9066602286030062158c0478a3b14b200f42d087531bee07a4706838b0eae1f843a88db1033231ac4d28ca112e61934124829506c1180e2b1806103460694510860300ce1d446d88a7514b21fac00d805913b5180e0d181a5006e006a2b1c061008a018c5598443803a008c0108a21147628042d7827f03f60be41224061808a018c2218a7500c20074011856308ce21aa2b1cab3033e069423a80a904fe28ea030cab3033e06942b1806108ea028a030c46700c1158e55980310c06158c55084751476198c3f146038062003c29785250a3a14ac12c86031bee38347d58f428c07180c3a980668c0706940d0803f007a00e452e89df054203222b1c19f014d110e0228a75088624a223ac43d1549110e559819f034a000400e8021156e193c55089d7140209fc7cf80a9157610f42cf8457154902c613f80a880c3018c4354045800e011402b8a59000e011402b8061016226ec2218055006e16f42b1801f135a26dc4d18475138a1d7471b859f13621b444e345638b7a001c01b80670ea236c4650856305222a6c53c45638b7a2a6c5684443800e00dc54189bf14d22bd400f896c80c301142288007008a015c058844300c22b344df8a69003e3aba030c0b1008a110c3bb80b1000e00dc53c8ac70cc60182221c44315b60ffc5634475937e268c4d489c907fe1f4a030cacd136e2b1c00f840517b101160588aa1000e00dc02283ff0b76018402d86030b760ffc4cf87af160101861ff8007006e018400f89ad133e3c344d440618b760ffc54d4045800e00dc54189bf13d2007c2b180670ea236c40228a2500b629a42e487d6808b2acc54189e9137e001c2b1804515ea17ec01b801f00ce1d443af8e2701021fcc2d780b100c614bc29281191d26018457c85d51c7221a414684750ce2117223ac5fb0a5e1494320861708ba11d436386c512b202ca434c563006e007c03387510ebe3c6a3f9c0b1000e00dc3f989bb00ce1d4c6fb89d110d1275610582a290d32b3453c88691c1a28fa4e8c7f3016226ec7d58aae93772a842b1c3ff155d062e4e88ebf149902c6003806300be0904003805900be017403182450162113453a818b13b62c043a88db114b21fac5d18af4831721bc4ed8aaf10da296450b818b0fd628043c1875703c102c6031800700be)))) (q (q (ReplayFast.packedGroup 6 0x41c18380310361083e1dc820e8d270b5c34949e3847e091c028821493bf00ac0874869820221a2319c3b50c65276e3968f7093af142c2f886fc85370eac312829a93ab0ecc6d5472f8aba10e2319c72f0c651e2e04a82790f16006a4e8c48b099d273612582bf050504c60988c769393013402882a2938f04dc73049c587660f524dfc095011926f64048c769377122435a86a30f1d26de30787770b3126ce05586d70d7126c627e84d2935b0b5c18f49a98aba26960e380551b55268e1ca8107013206c24cfc5150a3211920a3c04f028d26761ba8280933300a403e475b8aaa1d6a4cac80f08e5261600880c88e37123c29843198ab60c64150871a90df3a8443742f185e20e024c1c55d038e21b46d541f7872a07dc083830092fb34ac631816316d125e627e819492eb013c0a6497380520a024b6c1f907912566009814c928f0b2c6d1493985960f62494c247047e24760288e4c91ab00ac183420f8282083a45dc5490c5122b604c828089bb13746df48939126053202bc55f0782015a449c2d9019e0c02441c36d05b221fe4048daa90f713f409a819290df1744364486d82562022129c2530eed1d6e3ad84ce8c6f10a431b8604883b0fa420e486b83e20c02434c1f1060d1fce1b782888c6718cc3f940ef809a01540c840eb81de00140754859826a0bd241ac705049e0e02413c1311e5120860fc86a5060d207e0958eee9013030c73247f38ab61c6a3f5c0c51de91ebe06087ae8fcb07dc08083068fc707ac121478b847e014412347698f161da23ebce55001e39423e9c55f08711ec607b81070035015e6f580570f611f361ba836706051ebe05d801a8f2b071c6e0814c8f1f0b6c34d4777885218123b9c2d900351d7607b801a8eb7149c22d47559b3606dc01780a48ea706dc6cd802f1ca11ca6394840c8ea30efc6ef471d8702093c2cc46c780b637aa362c01902991b062ad87168d73157c1e0871c88eb14fc23a469387720e022e0c3970b81041608284a48d1f16643178213064118be35b86c10b3118ae315862f0b31126e16b849a8cf70e5c6cd46318aaa1182316c62d0c62166233ac3ab1ebd02de02180b680e70fdc0394671807a294a045c19f0115049e02381268c3b004430e462987563cca21ec5430879182e2458f888c070e5c7654473874e11ca238c54f08e1110e2a784428633156c18c45f9809631d22f0c05d0ce9170629f8ca880930124749458187663cb22b1c19f0f9914be1c981b485eb157422e418d85ea0632292c05f1db113161d98f9888eb366c0db80831bc911ce2a48c9a877715441dd871888e3109c23b846088bb0ef406381ca88af0e6477f413387720b5c099833d0d7a0c8a0a2c1451831110e29d84770ae910f626c8dbe88270edc612440f8abe0f0438c440d8c6602aa1e4c395195a3b1218cc63b0d721c5a15cc0571c990a5614a8460854318dc2cc42959caa016422d41fd8d723af20f0ce63038d063606886928317013c067817d029902c60d181a5033102760e681d5108501ce025845680cf0c3c716404580aa054201cc039130e047c7d38073008a149429580b1000e014c02784cf00ce027453c8a1314fe292425688ac813b0114058800706e201441bd804d0546027403380530a4a14ac02784cf034229240c5806f104d062e507828f1399027602985250a56013c26781a110f621fc426806f106a207a033c0b1000e014c559809d00a6019a058c11f1f4e047c5598ae912f1011602280b1023e014c7d3412980fa063411f40a986463762022c039130e01140548129116626f45524129823e01145598ae9000e078453a804f00a2062c52e89b7143616f409441e1809a276a0c5c04f00a216ec4d98a59142e04a604081bd1d1101160228aae815302c420c80a9023f003c0148006815314bc2928e2b1f4d0196025840e808b00e41b4837106ee011410e86e5044e08943758303130626644be899d130a0f4c17583c9128d01160228ab30b4e0da41b880650bf6027400386eb0de2185c1e9843d0a3a14942bd87e480cb011401c837b06e20a940548065016201344f6811f02520dec1b4886304660a02094c36906e2096411d806c823f2acc032800f15d21dca058c039130d019601c8064815314bc2928983052a019e2978525009a1192032c007034606944c380618052006a022cab30cda14bc292831880732acc0228067015200e403080650a5e14947d3805708c901962d385fb0cda02740038617087a04a2030cab30072019c054889300c6018404e89eb00ca001a030c0a90ee62acc02280a914ea02c4441806100aa062a054c045144202a401e8a58815301140d181a50152016400d40a995660114510803906f60dc415180a9008a28840d181a5023e078402e801a823f000c52c89db023e2ada0f0c045144229d40c5ca59156e235450b40678072019c0f0818a80cf019c0c5c18b1541019e02281a3034a019c00d40798b4e185a033c06700722acc0228a2114ea0dec1b8803700b20a8c03c80a98b9e169c0fe4079956e2a940cf81a50ca601e412c80a9085e29645d284710efd01e603c8a5880cf0a8453a818b000e389401b8ab30072169c4db801f00ce1d446d8847300ae29745d2862915a10a860228a75000e00dc01c85cf1442017402c886f0572296454582a1142d0ae655989950c15) (q (ReplayFast.packedGroup 6 0x19438287030fea16642e9879c8feb16bc2d887d50b7a29ac53886591e691f5640388af15f901963ce87d5051a296c0328aa28fab2a3438287010faa17445d786408fab296c56083111d4a2a8a3cece0f1571167e2cf8abc8d3f012c34f479180860a3c34f42bd8f220af23cdc8c50c1222da3b8c393036117562e585d504811a7e2de8e2e87af0e4416783d68ce30f044ed429d876a0a72100c5530766071a001c6d3000608041138cca84031b6c36c86d3040238846ad42018da61b647268e47000638dc36682008b87391c6a042019ade332c5ae8d41043a113c64f8bbd004631f43b88ba080071b4c36c86cd0db638dc1f98d5b1ade000c11c822d1c8e38845ae8c9f1a82008c77088d118fd000e34f8d4f07e633bc3cd8bbd00860a3c2e18e4716ba35047708c51061e19c410080031da5170e0bc8d6f0466327c175879d1a823b84628844d1c32170c6b6479d8bf21e743c0479b9ade0fcc2278d411c8e08cc0268c9f05d61e6c3ea807d0fea3034468c30f18a11fd66778d6f07b205f41e384a5060e300424989448fab35bc0158075094a0c1c4688c008f37054c0b9807d0056300234fc3f308ce39347218233044e321477084a91996356c6b78c9f0d3e31443cd830f008e059c3b28eb918fd1e763cf8b7c8b0f0c3c199879b0b0e36c43ea45878f3a1e6c3fa8db10b0d385e1bb8371063d303670b8eaa962b30345b48173162930360bd816f1819390e7218d409c9b2d746ad84031a9d391e6ad83fd16b9390e6ad83f51a9d1fde026807c8b9317243fb4e378db61b4c68b469f9a2e35bc64f8c511996059c18782eb0665161e34f85870f8538d66488d251c630bbc5f44e2b968a058458d4e2585d6223a45ac54d1d5122c64588469116922ae23788aa9403005c5004e2196ba05ec68b4e098a7a06e24ebc35d0e6a275a6f5c011001e01dc5d14d838a12360a6efcfa30c2e1c147744a1f85aa287a6e8c4791c390f3e19583ce9b970eb40df46318c62117a4f5cce507fe337a434c35310d1207e07a881e891b02fc4f542e185c21232129c63904a50dee1bd80390c0e0da41434dbf804632425e8c5ed17a1368e02e8f6e8ee70e5c3d887730611335e1d3892c92db16a44b64935897e31d21cfc3a3073e0e7449a4cad86c60c8a654c50b09fa0fc2650c5450a8e218264dc3c307011f262aa84ce8a3f147c3e44c7580ba0fc2639c015001e0282637c5db0b3118c631883f084ab095430247e78fce178a0fcc6a503f216ca4dbc599049e26da635cc1916a105166ec81450a49318e7618464984b006400980a4813b158404e469383421a4a60ccd5107fe34d260bcee10df1095e12b8e50972b097412d8b9490373764121409d813a206c609c1db1065027604e881983a220620f0c5d91df60782306c58d0c19304629a88b68193004400780c8907f22740ee883e8e3b0e5438e4be19486001a547c025151d2f7608080f3101120967d0883d03b620925ecc3f10b2a123a5ebc2d917ad130e261845297af03cc06d4ba79f2a07740eb883296631dcc1c0445b87e2116a4b7c5350a6625ba407c80f03aa077c428480f9036075c41247c98a4e11923c4c747166a05bc5f0474799ae2cc40b88bdc8d8b005436242e79ea61e243144263873e152c39186ff056e0e141248629101e205c3e487470e9e098c17383ce9747140c6f18196811302243d94b018b5a2be67c6861695eb0b543a34ae98a7e06da4c2c04d130a01f2022cadb008927161c983b514e922b60f688ac863714fc25040d5813203ec0d84089881e0e4c4e283c10abe071c18d89a5195e02ac0cf870101aa0e04044826903620aac7594ae58306071a56dc019002e0322568c45908a2106a06ac0d50d2d2b361a981f100ea08f234bc69705c52b1e03a81f5048524e606282a686b30d6449c4ac38b5a1aa2557c54101f62aba3d5c7ab08e51e9e12487a6941f0494507434d869a3d7255bc139009a0652467c3b3119d1a2e1d3868a955f026c0d94aab8d6a12242664aa58d6a1afc3074aa193e22662098c8090262006a54fc5d71c511d1e124838b0e8d1ece1c987b28833106476b4a9b802200640894a95813206e2541cdd10bf628aa53fc6910d5129e61c983b314eb0d6c1ea4a6d8aba15042b184271b8219ea534c1ef047d299614085fb0b5e185a18bc32d062d298616f832094bb14547914a55857e08241db880a94a7104403e448d891a1a6a401c3a70d161ab408e8802949b006400980a29493006405140c7857e092c06384128e270ec41c882bf1c8d1a2e2a487128d0b1a2c2288684947f00a40514a2b8b1a1902512c3b31b95288616583b30722391a50fc11d141d1efe35687be942708fc509824494370ec47aa457f85a21c7c2bf4a178bea091214ec72d0e31022614e80888f4f0e9431285490f4d284e0168f8a941f0e9c356880308e50f4e2d58284870f04ec2aa8e9885830ec416083d284c70e1c131495993e225640524a098bfa1192500c00f021d27ee1828033060527c600a800f014927be6f48d9a93db016c15349eb84a23d9a43fc5af0c311c4e3568712828318e431e8598827b050409e801a84af00bc01883068113022412b486b891614c2083c397020e21aa33dc55d10fd18762e08397033e150446585630c3a1d7433d49e988c2117c2148ea29107157444149e7872e) (ReplayFast.packedGroup 6 0x1cf2033c02104622ac2010c021156217b42d54021809600844c44049806209c472840218096177c122802107fe16ec02480670bd101261ff803f1e15008602585df048a2a340108a5b154600f42de80491d6e36c43ec8069080a2a9c2268ab9040a2ad433f81fa80d316f473780679d3e190c0fd8ab480932a8c38187011582012426585d71dc2166c36483f3061a38b2024c7050a5a0dfc291851b15822a7c551403b8e7e22ba010ca8d0ef608b4558877b00ce008452d803b03f616e43c98eb71b621f641028ab4807716e43c98643007617a42f184050b0a296c1888eb70f021e943578709154e1a04562403b8fb236c475b8a5a8043019c2dc877b0f261aac116837906e60c7c024818b059a1d945088a6f0076058c33c86770ce6298c53584050b3a179437a87e10f821d5c4fe802100d11d9602485b9007a3adc7378db107fe1f642f1859b0e0a1c0c55185990ba62ae20c5c04903f6062c2ce8a290f0629aa0c5c5b90bc61f646d8818b080a3adc3e78a6e831716e42f1818b007a1ffa0c5c7e10eae1f643b28a110626058c4ad8e9511b212bc2858a66809316e432181fb0f9629ac5088a6f0b3a195c3e785e70fb2389c024818a8f9f0ffc0c5c18b14bd1f2e32181fb0b7200f475a8db10fb21e0c5168a291d3e195c1ff818b143907ee38281fa8f0700f475a87830eae058c035840507fe2a8c0c58ab883f709cc43f40678ef608b41bc8373063e012c0fd898914b6019c2eb8ac080cf1c1438185990b361f2c558803d00ce28623e5cab10e061c042038ac1155a0c2e25e86c883f71dec116837906e60c7c02581fb06162ac43c9879d87fe2a8a185c9891432296c187816306161f3c3008ace86171c0c38087810f060c2c3ab8e9509521b2456041fb94b6012c3bd822d03f6174457d899b14622b5c1ff860102c61e0c3ab806a83f716d40258b170ef608b41bc8373063e17740fd830f12f6289c50e83ff1e161e723c9c04b131107ee2da82071b621f643c0879f0b1a08b4025870515461e743c9828d057e0b1c30c81fb0fba26444cb8993040b167410241fb8b6a012c0fd89911d3e264a0fdc58d0b6a058c6e481fb06651e4e2da82071b621f643c187570f021e7c2c6822d00961e743c98643059a1f2c4c487dd87fe2ac23e5c04b0bd226440b1833300d207ee172801d03f51e764bd8a27145a0ffc70388af14661b2c51747938f260fcc5d6479392661e4c4cb8af707fe25723c9c70112c218944af477b809609142f6804b048a16ae2d585658e0a1c0c2cc44eb86220c5450a44c1861e28c21f3c3e71559104654b83fb15210f9e2008aa68097012c3ce822f0456086c50c8a5b151a29dc300830f02be1dea032cba710b6228c0e788428097012c1f9802d173201920c5c44d154d019602583f303163b843ce822f0456086c11987050e061be42d885990ba601941be8373054a0de41908ac114b62a3453b8ab90622193c148893080cb0df41b982a506f20c841b58df91582296c5468a7715720c4414880648317012c0c5879c85771afc2664203954e0fdc551418b831607fe55183fb1559062e1f9802d173101961e3892c809708cc55887f51c4e36c4117822b14ee012c0ff85bd1dc6019450c80470f862e944ec8a99152e20a422c8a9080cb3b8c2de8065142a273c0c58a3106223aac1018a1d05221164516418b9e2e38f450e40658b7a1f0c73d8a9d1e2e38f4548404b809616f40ff404b843608ac11787f514ee01943ef87cb1b621c0c380804b03fe3b8c103830d03160aec2eb84cb0d910aee7138db1174a081c18682bb1dc61c0c38083e70d92174471e8ad287cf12a426083e715962784569817908a213ac2b28ac885771c0c3808a990ba21b2425484cb07ce2a420c5c7f51b622e94117818b13b22a6422c84a31521062e3fa8db1174a389c75a89f315fe1164036ce3d15ad012e119821b045608bc3fa8a771b621c14296870306fe148c28d87010316012c2eb8f1709963b8454f86c9082216bc0f7830d14b63b8c101828d13ba0dac1b98ad10d0e01b2025c1ff00962a8a0ffc21b14b5062e10d822b045e1fd453b80650fbe1e7c71381ff05760de41b9832106d6148c380852907a20f1c3ee8a5f14e61e4c0c588b300f6238435688dd09f213320c5c16b13fa062c25483e28f27253c19a817902d6299c3c989fc8fbb012c56b8311129e0cd40bc816b159628143c9c4f903150aee548804b14ad07fe1bc8373043608bc190822b14ee201c15d841508b2113c3ee81ff0f251f761b9837d054a113c1bc8321082a1f743c9ca6714ae298c1b5852306e6146c3c947dd882a113c3ee8a971526148c28d85770aca22023eec41506d6148c1b9851b06222bbc571879387a215dc2b283c711450aee403821b045608bc3fa8a7700ca1f743c98db111a20aec77189f30622276215dca570576298c20888b28577198c15d48d183fe296a403c21b04561fd453b8db1100e296c77189dc900f0de41b9821b045e0c8411587f51b620df4403820314ae282c46b892e900f0a341bc8373043608bc1908415046600b4382870311a2295c40388d7882a299c291851b00f6104453185770aca05e446b48d1845629dc14884591571201e37c85b10b320fb473e89830089105620a84bf030a39f23fac22b14ee086c11787d900ca1e761198ab080cb))) (q (ReplayFast.packedGroup 6 0x2874014804d1e7110fe713843f0946299a21fc02109561d9c2e4803706be28d44cc83e3981e26aa039c03d055e008c56280210dae088c039869f12fe266c4c585a10b7210fc3778e6d131e1f642558e2707c51a7e5628023007a0abc039869f116501ce1be83731bda01ca21fc43f13151a7e20383ff0dde2b2a21fc3fb087d19be37781fe807b29dc56286ef1166167411a8988804722cc56288d1004600f454286ef15ba2b9c2018235132117565538405131100f656280230baa1bbc11a803c8bab29f420085d48bcf1e1c2f385b914e500f601e8405080e2b622eac6ef150110c61018ab084bf303c2de8fa884bb008412e825f1495097612e825b138501ce02f85db00e5008e4688ab1154e10c44688023158910fe377898e845300bc63c407386920852034c2af00420902011c663004228f42d0807304b2096c4da822914b610fc4c48405004601a221fca5b004228f42d0836b0a3600a446b879113ba013403e8e67030e366a114c12904462622094c405116501ce0108a3d0cc601cc4c484050046291c706407386fa0abc1b5802104520a0451e85a10cc600a421f8ab90446296c0398aa300a604a41f388b2887f0df4157836b00420a0433785d5044610fa2eac0290e0a148c1b987010c8201ac2e98e71009a01f45728e54887f296c0108a3d0b420abc1be8373051a0a8c22c8aa304061a7a114c663055e1c141be83730e0208a44c4843f040617542e9866f08b2190411182a28bab088c55c82af06fa0dcc52d82a50522218a21fc2af06fa0dcc492866f04462ae452d82a50522245a114c021147a101401189251c1a19bc6fb8ab90fb616dc114443191a22b1401084310dc616ca218cab111ae2ac40108a3d156a09742d18aa70cc6146c296843f06fa0abc1b582830e0a1c0c491892508621a1c2cc85d5136a38e47478a5b0f22277246bc6ef07cd23463768ac484bf097c4d348b1804208fa457c02b009e05f403e48ab98f2366a451c0d31b8222061b18d9a90ff120c276849e850f0a1c14180831bdd216e1ba8367060102c65e28b0902aa2c6a003c0b1000d210e0098e7e9057354c5c484311a8520a607e8f36904711bc403c6430c5120162a887168fff146c291857a8feb0eac74347e187220b2c51247cf875e1f3a19cc3391bfd1f762a286288fab0e446e747cf86722e7a3e5c2c50eb11a262f986888f6b0e4c411479d84c2096c67a47938c1219d23b2c37d0ec91e0e1fb8405169917a62f486168ef70ee40e347798c2e27323b2c0210505019e0338ab08eb30e4c1e8475786923e1239ec3b50e791d16458846d11551cfe1ff8b4e8e7b1cb47ba467f87820aaa082c6a70a06041233cc209069208fa339c6731a1d0c161c783048cef0f047cc4673967e0ffc684430585ae0ce4182465d85ae0ce41d7831e8caf0ecc7ad46439c22159a30cc53b08ee38722f4cd9f0c31179635486fc85930b2467845d98a9a133a2ebc3b3182916ae1878e14863703fc18d459b8aa615de29e857889ab36cc70d44bf98320ff42038d36893b2d341fd8b52853b156c14e43f3862230321f2c54f0a610c7616b83951e6d0c2e0d4816b01d50b2667c84b1185d09c62c685930c3500fe01f802313ed08a62d085e4842f2fe40b78d0c83f7060c4ba41f587260b220c0c5530af102a64f58b32813b14e42bb406b8bf628ac30b40698b7a198c03440678f3a2622025c09d134220aa01dc7030e02175c18540218096008410e82170432019c01d83f30a4a176c1be837306f226245588405080e2a9c5568ded126a12f4054403b80762a8a033c0670f2600ec0108219042e08745518aa7151a2ac453b85db031616bc55a86590bd21f843ab806b138205ec50c8df51559019e01d802100ce16c40fd40678f26008410c8217043a012c033822904e2062c2cd81f503022ac432b85e50fc21d5c54689c1143106060c5859b00be119c0c08a8d14ee197418e875718362ac218ec06b02de280a0c0c0cf003606042118c168303148c1b984bf0302397c05e8daa84e308a430380670f2600ec0108219042e08745488acf14f61f543f0875702ea01aa114c2290b5e2ad2114c03b004207ee551818b8e0a1c0c63740678042087410b821900761e4c0c580670076008410b87050a5a0dfc291851b03f6198c2dc8a7b15122a1c2d78a9e83f7008410b821d0e062a1457986530b5e1d1457b418b80ce197432b8a8480cf2a345588aa30b722b042f487e10eae270450c84cb00cd00ee025898900420874558802104322a3401d8abd0316054c0bd816f02c62ab45018a19093a1de20c5c3ff0b7600fc1f287b50eb201aa033c7030e02176418e86c880770ffc2dd803f0075008652d80210f2500f64c68401131d0086033818b00420ffc01e84d48043062c6d887d900ce008411481fb04e2167c3c3859d880e2ab2138c6e314ee2ab45628407100907ee01086e9031636c43ec80670452167c0fd8271080a2a9a138c5bd0bca29dc3318aa683f70084374818b1b621f6403385bd0452167c53b8aa3089a3c7c55c418b807a019c0108229031610141ff8a771dc62e940fd8aa3040b113455c41fb95c22b2422c89e48317019c010822914ee062c37181fb100a2b120c5c067031607ee01e80210452019c53b87d9174a3b8c55c89dd08b2128c551418b8b3e1e1a034c5e51dca) (q (ReplayFast.packedGroup 6 0x7bc4e647919bc637a23c5c20b12711e1e39288c6816b13cc73b40418082020405a4323830a0c8a3c0c44f054d1d9e1618dc68ecb004c007814c87771e745c043b187620eea32bc38f0cad1d461968a1e8aeb14e42ba47178e421f72253c34b094d0cfe2ac833e85830e441604339875e0ce2382c53910fd152e2a58dca80971cac02546cf86d61d9235ec0990f15098e4d28794833b0674131438b87161e9a34fc6c512b11a762aa89e88d1f18ac4db46898b4e25b2340c2d11bf119fe08c82a085570ed439682aa8cfb121c250466f877e0e0231fc3bf0c7d024e012809303cd18fe31f82a48c770c2437483008c431b7436783068aeb153427685748bcf1b7420743e38a760f8a058cbc50162057c0b58b048bc711e43104217842e05b40bb81791611085e10b8b4502d62c420b0c1610bc605740b48bcc8bc705845888155164517562a78c9882c305b40bb8161160917260ba815d187116e60bb8179167d167e1b58d9a8b3b14f46e845878896318a2abc54f192d13ae395867e862f1ab418b44c196162fd41fc8bf6897b057c5e644a78276129a251c54f08f215d2220c2e91c3605cc3d1443f86c60c7a18bc2d5062d10c63cd887082af055c5908c3702de2f2a0abc157161e058c5f4415782b2055c5a14411802a003c05143e799321aa212ec3bd1e59080e39585510d7613d41018f510afa145c12e41ff877a07fa1f1c54f08ee15ea189c3930a7a2c7c1898d9a87a336ac4d2847487770d6c3e5433f891604fc268432392ea004c5cc43138402019c2c042a187d21f2205fc24b012a02fc7b3429386ae064a12ec44d099908a62a88731076a1c62102c63f0ea1080e2ab871683ff154c7968c79038d062e23c857c828b14f47b440778c760a82039cba10d1a1dbc3fc86b080e301dc038801a80db1b0c09d89b080cf020c11440659b560d8c0db405f8b260cfc16b85950b1a1a3a025c6bd077500f61d18549194e12d201dc7330d11008e5628023087e051401e88b30dc200ec2b985df00421c0411f86810e760f14025805f1519012e2ef802104861b54560837906e60c841b58303115e012c44384a30b3d017e501802102d6238c51e404b89d616e452b403b8bbe0084296852306e60de4101803b1dc224d419085d308c21054121403b8dc2080c1b98379063e00ec02f8a5714e6298c508840506262604029804a80bf080c1b98379063e00ec2ea8053009613ac2608a9c809700841bc836b06060dcc18f8065110d00f64598ac5004610fc0a2804b0bbe00f410f8066807b2b14011843f028a012c2ef803d0ae610c201ec36b00460dcc1e88023028a2b14370803d00a2017c032ced700e5017e01e8ac5004610fc0a2805f0bbe012c218405f958a1c0439d81450dc200841bc836b00460c0c028867d00420df41b582830a460dcc28d805f036e01b448c88ef03ba246a02fc0291dae2e646cd805e807b008c01e843e80bf071c032404b86f2149425e83730bb624d41918dd900be24d417a85df004214b4291851b0e0214a465484f50316091c76b807d005237cc025418b858a0b1c39d403d8bbe00f20a2c8b304ba10fc2ef8023158a00841be836b06e60de40a2869d06062a341f381ff089a062c22785b30cfa2ab42038989147a08144ee821f05d629dc6f685c9052624aa0a2c3e3028a2af4208818b03fd10462d68ab487c707fc102c20507cd05160ff859d13120f9c010837d0c0e0dac10f82830a4a176c32280510bbe0dcc28d844f1bda278c0a284110b0e0f446cd844108ee029c03683e3123d161e23d844186d60dcc28d83d11b360192208c37306f200ac220807c84bb10fc2ef80230042090c562843f04ba1044459868107cd104621f85df004622c212ec43f00462b142088a5b151a0974457859f0b0e280c70d817305d21dd43cf833306221b2c560458780420de41b588af06022a5c5338a071c360ba43b78db10b0e0c443658aee8b0f299c1b983791d562b2c7708321110d09765568a5b06e60de418f8a8d1432148c294830f0d96134412e8ac08823008451e8023087e177c20888af00e61be4770843f004600841bc836b060607fc4a44411804610fc20888b307ce11342c38a8d14b628642de8167061e1f0c3c0879f09460cca2c3c37306f20c7c010836b06061c0454b8a671446179c57585bd02be0c3c70c89430c4a24fa208c023087e22cc2918529099e0dcc1bc831f00420dac18184110bc6161c5338acb1446057c3d0458787f605e456a8a5f143a161c18784db1279178e2f383fb0bc5179e54b82eb15d9178e56a82eb152116e61898a108b3f008451e443f887e2ac2251ca8d05d62af221fc7030e0a01a21f1ca77078e2a3212fc70500f10976257889880e700840398a39149e0bb44fc4073941a0bac17789fe80db008412e8a37135e098454340698bda3b6a01ec021048d008e4688ab100e600f401188d1158a01a403641b980fa00ac0dc4069889a008437186d70b3e01a421f85c907c6272c539825f14a10f8e22685c90b3e00842dc85e30fb6128c6fb83e3146917263278ab88947167c3ed87d91bee36c47718021136a2e5c22789d2887f014c1af899880db2b14337803d00e6234456286e30dae1bbc2cf85e70fb2389c21f806d14e510fe03480210bce1f6c3ec8df71b6210fc5208a5f181e3b8c73d89b913c2) (ReplayFast.packedGroup 6 0x1bf23c4cb15169626d469547478f121d1c0bd8173160d197e2c6865e937f2cd40b38b189373322c14249b78f9a370a4dac17117e5179679785e4935f111c29849ab8b6224f23d9ce5500aa1eca4adc01b0d26023248dc24d12b50a86150891b0f9120d649e8697106913ee27d82a09353101c5a74727914e1c9c46240bb826a3e6c5ee80ba934f120c266805d1d2d241e1d1839d120d26862f78a6887130e24423499b805a16ca435c1a310d5265e15488bc8cdf1c04125866e89f30e646cd408b89f2022a4c9c6930fb9264628b8a448c2b120c3e446118c2a18442cc430186121b44180498f906a185a178c02105e11cfe6a2873f1a6526361d183ab19ad050e04a814293170fb435f84d292f734ac6208165169525be01082889263163435441438132050a48cc519011922b612582bf11591a6e244869a915b0e6445648458a3e1f22390c1390e411a4e04a8692907f18d452a482980a6294a19fc3ef136106fe12582bf050102260df808903a3074442341bf837e11bc04441bf837e1f5419f40898112217a3d9c3ef09a51ea60eb88a68e4304bc00d41bf81120f6c0df833f1d3a0aac321467f922a1c84489446f83aa20ba0dfc089037e0f6e41783a983aa217a0dfc33f0a5e22f444284fd067e0d741eb808905563a7442f8ca112f6367c1d488c508de1db41ed81bf0e8911be40a8f6d118d0f6e1eb833f12f61db43d483db116606fe0df809500e10f5e09780f1032506fe4bd87710fba03c428b851900e2093404680ad0cfe06fa038c4fb00e10f46720838080e3006c0388f82867f0224149c8a701ef075c42f40bb89fa0a4a044c1a10ab23e7423783991b3e02241de824b1b56071c05d81430132268c0d887dd0066146c140828907020b0c6438c70811311bc19f83b307a21c7c1eb80f70112190e46385d78e4223121e8c3d11246231a273c281050a169c64443d18ab2367c1e8896f0a8a175c44288bd116e139c3d986431189175e262882e81ef03dc2eb433f867e14fe45384ef83be20ba084c3990a7e13bc3ee81091b3503de07b89308f0f1e1c453433f88de03543a4405989fa03547cd813513620cfc73a80590a2e006c04187dc8e933e641b68f9b026a02f409888d91ef9190e38b846d0c851a1e1cc882888df3774510846e8b171d242c5446f904a04d433b84fd06be065403d8075107e1a1c3ae891903ba20dc424884510821c942a2846e923321e445488a511421514390846f8e2e11bc70883da8ebb3e641b68135103e26f2343c13509fa0d7c0ca80750be60b3427e8f9b026a156405e81310916182c3a184cf154a11643434695802e003c08946938132006a107c6951e0507de19d81eb05ae1a4c42d820f03ee09343ae46b98a12246203bc0770d71262602781509303360c2288116813b140404e40d5873203524a4c6e1032d036e04a85170262209c06d472d8aba2abc2a0886318ee2524032426f86ba0ecc3e9872d00ae0c644c185ef158d099e133826f070125fe1d9898312f703ec04c877092eb18d423d803a829b053434f80cf1e2525b63818e0483ff14f40ff471987321c624b0cf19029118ae35186a50c5525762d385e889471414251495b885626fa35cc6cb0d7118764d4861c92b30d5437e4925876a1cb47ad49238e5a24923d7c53d0a123d420a2cca30a7a067c3808551022e08a4398880d028a111c4918f630a611e9e1de825d038e04ac3d747198a7a2c7c6cd802f027b0ee409e80831e59066630781988ab7268c6de8f6501fa145c04a88270f4e0db406d813086830ebc1a087588633156c18c46b38026123a18cc7190d660c62410c3571041255e3998180929f0ef46f04949812e209a4a2c5f11c01250e395814e927f1cdc65947678ece166249ec6bf0d6a1662499c3451d8d1d9e244878e88eb0ecc2ac89330bad04de09b80f8821306b4084893d00ce11d402c876687d712bc69f41cb8ab2050c0e540f9812e026c00d40ef87de1f22030c083032203bc030408b890614fc2508559090603e4084893d0116050c00d83eb0ecd24f62ac84830a7e067c0e28dab00ca050c1b98eec90c702f4431493982761b0c7c2493380ce071a498c9a310111ece39a82cf0f6503de245813f01ee255a497c3b3130524b66f28ece87a30e4c1d983d092571cd432b49258cae0222491c5690a7a32ac0cf8701022e111c24b491f8a7a376a48dc3ef00f9246639b8576922f14f477848ef82863d2a470c0230a6123761e0898283ff0e646ce80951b3602640ff48d981e204c246bc53d073236740338d9a91a3145c3e448b18aa614f42bd48ab8a0a3c82451c5050b391d9e2ac8ea8820f0b5c19d8107041e006a0ccc24b06ca0b7414181990ecd226623b8cb08fe319a43f88f6a910f016470043bb972a0eea087c02f1492043a43fc2bf082504f62a9813d038d1a262f681eb1b421a241e4824f0d461662431c55d084e1504404886306e60dac45581c690c7067c4518530900b12bc2558c348ff3006c0868113012a2ba23eec399036d0ab61b682ac8fb71cac40241818a1206023ecc54f08ee3c1a3e5cc35187e12ac61c46a18bf62822177c029009a391422b8998857b0bbc35081e8808f011c756425b84b60af20d9c1b103660d8c3d3c515038d0a6e29e8e8a8493092414d47a386be1bea3d0c5051ba11e762838dd08f2b))))) (q (q (q (ReplayFast.packedGroup 6 0x20bc0e888cb1efe163c07e877103760b942b08431184a27c420781330fae12a448388b30e8a11f426f8d89177e360437081bd060a054462d440f87620742092c12504ad0ea6053848c86af094c2cc434f8606008416b89c7069e203a1a8c05513d90d3e0d287d0830b061413a430185fa3c92171c6ef0bcd0ace3728306855736546be84b118cd07c60f888d484d731642588d72849335642588c4683ef16442c686c8826723040998885009207dc124826b055623143218089085e10c42a3846d10e219d4463426b81120aac33f885d08da3284425879310c109262178f7f0a7d07de0fb8249116e232c0e8424988de07de024885e8267012414941078bde1be2024c8850092223a03bc69905c5015e2ae83930ac6218c4ea404980ae012403b810680af01240838671020e01240fb82d30266015c1e08acd130507de3948048820f012449280490abe0f0438081a1104a32bc13a89a5072e29b405e853f0f6206c408381f71346220c598826b07521dcc18086e3081d041e34f8c25020d02ee15983568093012412480bb114d09261d98f71069e24bc080886900ea2522024c0bb0492229c1c783510a82232421e847507661d641c7855d13aa071c4d280bd0f621dc402487fd112515061d981df0c3a211a23ac3b30c3910f629f8541195611d40db4249834e157421e81db104a20c441683b30e2e36ac40980ad0f1a09244a3881c8ab71894462443d834e24ac41243578a8a18943048dac84af1ab423987c7087902ee27780bb111e156c4e94077995e0f041ab88dd13062f743f288210d4601da05dc88f09de0f141ab80bb13a6232c07e8f651b7a14543018dab04ae3a3c4e281970e4e0b4c158858f08623e42301c3c1118d02ee27783c50ac21c1c2a28725139e02ec46089d31b7a145421c85350c060b4c158873b0b1e10c468246039b7a145421c8f65072e06d44608c1106ae180c31589450ace136445e494593e20d5c2338a5d0f5a3a3c72889451bb236a2301c60313ce220a4e9c1dd108d273e0ee88cb108d23761e083191042040446e42579196095c7b249c58e52231a176cbe305d20bb46418f8b1a0526a63458b5092f3004c00781508d171a2c4d48d448d1710042018b5282e305c4345817302f62c4a345cc0b02de2d920b8cd2717de05c45a344dd89ba1f1c3454799801e043226ec54909b91db63b6854a887f0d9421f40f585ba03d477743178a920c5c356811d0f311eae3d5817502be2c923d5cb4702ba30f21c6c34b12f109961c68264866b13ac2cc41cb8856072a006c3350f3e00321d1c3a30f5526e616a832b141d25e609d89789233189415a8d0691bf17bc0f782468c6f093c31b480f81e6040400d40b588f202d2406c53d1ef11cc63128d48816b0fa43d680b48c5f14f47c944f389e6106a2edc72b01551156025845488c3221c23045d78aa63262275c3b704120d243178a6084a30d9c128875489c3376c2bc8449097512fe22284c8896f1124153449d8c7a176c3c0422998d612fc24e41458e6208a42a881170e02067c29e81450aee203422384b685d726e41ba82ea88ab1cac05584eb0a7a157c1e08701195e115413143a98abe0f0413a89a511250af62d282bc83bf22dc0ef85d707521c9c27045d78bae13844ed871f14f1175e4e985d71232138438f89c48baf0ea42eb84e0881b0e3c65943a989c21c7c1d4840d101e18cc1d44681823a046c48143a989c2276c1d486810f0d137608e86ad09b91e663cc84dc89c3077c27048cd856a23120fbc70103ed213e19d8f089033047408d884e89c3229c27081d513b6248c42f47d184a22782270c1df114e231c4ed853f11820ea427083a9125614fc46088cd0ea2223a29ac7d11b4e11cc44d44e189c2151429a88df0ace377440c48df88da231240cc7d11b4e2064442468187661a02466c9cf1135206638b88c48a7f14fc6ee881913b2233240cc1d713b2237c29f89d9076220624f0c3b71c7527764198091109527660ef81d513b1001e010800693b3242c29f83b113a5175e0ea867e8a7f14fc15588b7110a276446385d70a8a022421888c508da19d443849db83b6211a4ecc82f0a7e0f6c1d981db0d02211a4e9c1d5182523f630488fc939f0e4c7ac47cf8f9e0442234c469116527061d586ff15e91a061c98680807f16841ff803e91ff182447f487390920244439495b9c82256a0fbc39903ed0bbe1778e8e91b303ec46c468986aa1a2217dc39913810bc617d82f092eb0e5479f468786a61a1a483c35f1b310b1e163897484930acc1244317874e0c5a1d0c3a1120d1e7629e879c924b0e3c492487f849621fa02fc3b700bd161e2aa85868d7b09fc35e4317823a0c5a313c5bf0c4d20d636188349233075448540659b560dbc48c80648d4b1b8c509442d93761a942cc4255885a09524e5c6d70dde134a320c6d70dde3b321bdc23f048a00b403e40078496001a16fc03905be0dea1e8c69707a1177635f85dc8bf71c8427d43098bf6172c336864085d716b4184419985d638c2003c2110332001c1c042df8c0e290a0ccc2df042606621e9c5a707a52706724869292e707b44b9485b83d6216c6e1424d8906270c4e0807c811b093404649c3805612824e0c04f00a63aa24dac3e91e291c0e2aa81c7027e2022308c7030c221b3a15dc5170a2a0aea4d5c6fb1356) (q (ReplayFast.packedGroup 6 0x314460891b0e42012436184fd0326065403780f080b3031446080490d760e640cf80890a7a115c00b88351cba04e427e85550af20fbc07786d70a4e2adc232404980920314460805901fe13f43d98d9d118503fe06288c101aa13f41cc891b0e4226c47cb89911b360fbc07f41458aaa1fac26189d0826739544b783d081f717bc36b86d10d0a04cc2d940f18732067c07d80f101fe14b41e840ff81f603c44ad40f7919a2212062c0c501b33e0404440c5911e022407b8f770112142429e8ef3011237f404485090c320d7c044871f018a142407b84a9035e06046ee80ff01b206b42c781450336354a07fc0ff1f0e27c47898193184a05420dac5530f4d06be044845700de022422b8509032a016c02a811901ee092c38f80c50f5e0afc15183510736188c45388c70a921c4440887970f7e226a0d6c89b1372217a0cdc96309b6259a0c0c79d0111049615f8a16818b02246fe834b01ee0edc04485090a7a12a438f80d90a92031407f81251bce06d47c38193032e09441b281191d1e1e7412b8da308fe147c70e82090826188c2338321055e1aac385881110261d2c3a684b5096622cc1fd8669118905164b589210c122592062c0890e3e1e7401180c481b302243d788c6818b03dc044834b028a142430c853d1c3a153c25480c50b1e094c06c41459e262c7c24680fb01e2051206cc0890a7a03dc128834b076e1424254819f184a03640cb80fb035a384c4b681ae81b300a470980d90e3503162a783b70a7a067c1cc824b08ae25b41c080170422031424789af0559051600d8365138d03de0448f8101ee223a09bc3630ea503de44280f7011214f44ab8137011214f407b8cb503021ebc44d88cd0e3e06cc463413781ee022418988a6824b03fc7898503069603d409b819281ef02247a3888501ee0224466885f118a1ebc46387230366142444d834b1b5e115c438819d0c321e6a07bc8a71ca6022206dcc711935022602488c280af012446381451185012602484ef00920774423838501ee012602b81db00ae229c06d80490fc2069c0e8405780ae022442340bb86c6071a044c8a7011202ec1ce882e8177022406d897f009102260cd80db10be075441780490a5e022416788bd11821ed40924057860a211c4538293105e02ec0ea805710bd0a4e462854501b60124149852f074a022460888b7117a2214460846d09b2201a109c483093d001e12583b712da18b4161824b076e25b41738213000e183c14143a581b61f54024439d80ae02ea182c8c703370c140cd839d074a0e1427743a581ee0e7618288a6870b036c03280488527036c6cf804881b7036c149864281b715fc149878680cb036c07888d900ca005434940db81aa260c1b683990362036c6cd40658aba03ec07888d910120192030cf9b0e9204d4030438398e62662149c30505261c9a182c383060a248c42381db83b620ba1c1c42f060b074439e83da852718cc14942e78586202a149c72905250af61b28cac84cf263449b83a512a9099600c8353101e25d2054c673078e02a20fac48b0bf5077e391891883af0e1413241338042099a06cc59109d501de06c80768177054c0ef4097804e0af2038c3bb192101260eb80490a5e10ca024c871117a01241c181d702660d744eb850b0e6a17c42f285b108660e4c0fa834306090126219838305ce075c39e850b06ba231c46283ad009223041eb8071116e02ec21e4049918a075c39e88c70a160d7402481250762221405d807b120e22dc0ca80f1026e3752038caaf1baa025c0384383873a075c7bf8382824b217c463812511350e0e0eb84330e7a14cc46388c5070610f61d88884886701240e8c1d110bd0f3e6608d510c02311a1cec4e511650e0e2a288231165075e45381d705cd0c6e09d8db685cf012442f426f8a2210ca132c39d079d06ae2788dc481eb04b407a418583561da413240c3822a068c780404981863774137804881870124394846f030a0b9c3a28049195e030c05e8de3120d0bb61768cda85cf0614024846f1bba0b4c158858f0ac20b9c2188cf485cf0f044c18caf08fa11444d98dea8093061402488c109e2120c09a80ef1f3602f46f1819100ea1d7212bc50306350126024818505ce3e1c4f881b506ca207c1b1867b002200a412b42e78e5a01260248f7f0337274c4534049833611a446388c510e206142188f87011e06d41c1852f0a860b9c6ee872f00920ac443c843d10ed11d643988b888d31cb40cdc19b08c71cbc44d419b9bba012442381850a06066c1ae892f02060e2e03a8196833707740cd430580f617d41218dd90841066e0cd8305114a219c1c58878881f31746c384ad1ae9095e1af8ba283670e1421e4185917a103c0d986771182136449182750fa6157c1e08ddd0d8e1cb40958caf0e52202415882d30b1e10c407d8cf7197234145f1818505c61b543708b3719b6359c2318d02836722f420788c708de095c460840f1f3604d427e874900c3004c07d80610365095e3978475116e226c2348257023231dc05e88d9120d11d626c85450a6614d42b3446f8e5a103a21ec32b0745103e423840f03ba10bc453440f908e066c21e84c5118237740248871118e2214397840f113510f60ee88a6885f3774137440f93822652182c84903ba22a2099c2e5060a04cc42f43059bba0122099c7a903aa) (ReplayFast.packedGroup 6 0x3ee07d842311650f4623588b284c70f441318cd487a3198c3278d22873b22cc1ce8e010981098e3268cdc811b149c245808d0035019e6d581c704c60f44033859e87a31b143b280a0877f1d9471143bd9a162cfc1fc8d08812f1a3404b432b883e0cac4594229845222ca1ddc4831bbd0ec627f84a4874b277442a439d96162fdc2028bfa82c3058441743039212073447a4301973630d461d8efd186d01267c0804885ef074c01842db83d60b6a0e4c53d1e26366c4cc804d03910676216819d06050b860ae81691791052634d82e10291072e29d842707c9050e0118107918a00464538723118d000e044800308be11ec23c899f0ab211940e5800f0022041c1d983bd06c60db40eb87d9105e31dc0a184f5194a190476686cb0e0a27ec4598111042e26641eb42bb90f2076441b4143963e050c3aa4003811213d400141c182aa2fca001c0030112041c05a81c103960ecc1de836303ae1f642ac8ea90eb61f2423d85171166366c6fd882f02c2003c4cc89cb07ad000e0448107016a07040e5802b03e2134c3e485171bf61c7c4598003045107c627a80888397072c044855908ca10ac47741cb820e02240e08809091613d43e44107820e1c0c0838559039611920adcb8316e6056c5bd410781120ec40838089016a22ca083c1f1034202241e8836b0ab2071c7968449074a11ec217836703ae1f6408381d5071e0e442c7877708f6163c088882f05762aac2cc85ef133608a215dcaab0e6e0f9c1cd85a90da20eea083c559038e041c0eb8089016a22bc00789991e26115a083c00f034202241e8836b0ab2071c7968449074a02d421781d7105e041c1cd859b04521b6c10b8033077e0442083c1a101120f441b58559038e3cb422483a5020e1b7c11441079f3a003c6ee81f1042a068404483d106d615640e38f2d08920e9423d836706ca1f642b885311556131c08385990c0a08a42c7827704fa1bb411e41078866041a0f8c1a101120f441b58559038e3cb422483a5016a07c415d8531098e22cc2f685dd073a1be20f8c1a101120f441b58559038e3cb422483a5057610bc04480b50b1a06841e8836b0ab2071c7968449074a0d9c0eb882f07a629fc18082f703e222ca217c3d106d602240d0842f1e5a112473c43d181120f44796446988d22dac3258b6c88d3191432a8b6e87a3022463687d903ae02f41e8846914ea115a236c8a103b22102234c0890fb202f41e881d70e6e115e4178455914e10f60ec884687af00b441781f1077608e4273858f05620f5a219c6ed045110be29c890c87b7266442943d78862265c5f143d3811215640d084e087a314f446b87548003171c00041f1842e07c436f83ba877f20bc1df8ed50b8616e468683cb114d0efe18386cd07770eec0b5816d1a190eee5fc817917ce0fec5f543b18f5a3e4a1d2c56d09750e76044855903420894111832b045211242b684b887373c3c2bc43858b6e16ec2de8ccc86772fdc0ac8c4483eb0e6454a41d786be13f433b8859026a13142ac8f9d1f363e640ca8193017a0e6c5ee802b0262182c24581f50d561f243a18459011218642be871f0e6623141758885056a231c312870d102e1d3c44d81d7111d0bae44e889f115221e4235873085030e5414282eb05010c7619d831c85b70e5416d86a306050c66395831886a7145c47343518d1a162a1a7c8051a350cfe25584ad18c90cd61b187f286570cac3c1873e86571cfc5a983f91a6d09de13b898e8627146460f430593223a2a173c72b0aa2325a16cc393127d0b3e241848b02250b0e6608d5505322ed2156cb3319c60ff466f403584e600d2151c5090df90a4e2248262850f1cdc32b42839302160213dc2d7069e3c2212bc0770a6109461628884842311dc0f741f38b1a2b7a0f7c53b1e9d077647f890e83b723c447e88f683ab0c4c04441d18bea10820d7c1751a2106b62a487f4833b07cc3b3419b86ca2672039c7090b7e01cc35785890b0a1f9c31340738b7e1fec3d287e90fbe160c313400186221a3403986b100023b7a0c7c73b0a0e1be2003c00714aa0afc41f818f0b960f4c0e1819a831f001c52a82bf107e06040c7827d03de0d94104819d069209120cec209076e08bc19085d10337094c19a418f857e19e2003c00702830edc1cc824b033e25b415f8a5504120d244d08140800f0824003827b057e21fc05183490479028e0418a3e80630764476400790fe020c15f824b031e001c14180310145001e30386130072001a0c7c2bf14aa21fc104824b010610445268e45147e0a1c0f68ee70b4e09020c0c24b14ca371a0a8cd5b19c604e6330865b0ca235446a981c31aa904de23c852482671ebc22a40fd877e307206ac36311a502a607880c506a61a1c07e88c105b23d9406a80950d261c84037818e80c302a44594059818a230427e808900b21ebc078888f118e231430c80610f36163c42f819d110a0d7c688832b1272226a07fc0c511823e6c09b8f9881f726a43458d51080a350a078c04906b202fe39b808880cb0e6472086930501012606288c109fa035402480890a9a14f422b85790272019436b8ed080cb02fc3058721067e006a024c065009101662a689168093031446080490d861aec1e18059154a1ad435f80d5073213f40cf868f01e22b6c34b80ff01f62ada07fcadb1b6a04ca078c35f01aa))) (q (ReplayFast.packedGroup 6 0xdbc302858f04b20b2463d8ce503ca1dd43cf833319a50c5e6878c49176e06f42d442c981ee229a154c0490562056a141c33919c5080610f84a6834f0e7c6b1418588060f845a641178ac2353a048c0890baa045c44d80910112061439b834308620aa41008f8f050502461548185034e04444cb80890e6e32cc1c880a70862163c0488b7885530b2408b889a830b045c283889a822f022439b8557117a045c154882e822f02240c28581050e045c39b888f118e0c5c46084f50afa11a6228844f000510ee0ba8b1c876b34340ba8b50830b0614154c35d01121cdc1ac80891e6210c42c78283834e029c0488b8c84030d740448f311e82142439b82a30dee08e40ca85e31dc20d64218858f0ab1061641781cd10bd045e18681a7124a061421d885f092202241da81170aa2160410089a505060aa4088820308a222ac73e839c8877061404488bd0bae217a0c2c089030a0b9c45e4185924a0ed404488b7111e07344178f4106ba3dcc7988391118a21c40c2825080b33e0402c442f9a3a20bc0ba816b02be2d8c60188af18ad09865008ed6812322dc423809110e107962d081e483eb14f46e8815b82b6338c0fa882f0476334c0b9816717be22bc615415b82b607d629e8ef301e2163c2188ce682b714f42a7819f105e338c23784011182093420580531daa01f44cc81f5005a382463d836b067211ec225858f02b60984493433999c20cfc67240f19f0203c216ac15f168906e64cc81b8835f0cac2b4856d0a62111c21487ab0c2e31242348645035d02d62608ad101690a261448088859314cc04442898b1e10c413bc5b10ae616ca0eac525067104fe24c8ba882170a242d6827680af015c0448f81105e328c085838f027e203439b8cb305aa225a09fc38f01123e0441780570592075409f42c98112203439b8cb305aa22520eac8a3011104fe0448f81105e0754237885f01121ce446283d11f0220bc09f811b101a230209fc0891f020e6c02b80891f0220bc6238c450ae61034044889b101a0b5209ec4df166903e6164842e81372cfc0b48be480cf14f42a9809b01f210ec09e80cf027e220403345b7967e34241fe8d0e836b01d40da45b39aba34e41fa8d468b63354c6ae83f91a7100be2a78b2f0aee3d5c1b9802e8b530f1c42845a39a1a05dc1fd882f151634240ca859f889631d22c8c84710be073c45342a58472089c1b38363054a1144207458b8c9235b224bc4971aad16265ae83fb1a81125e5ac83fb1a79011e2e38046805f00bc23b854f1c26029424b8a9a8b0b350c5a783fb1a65160e38f857111c115fe63d823916510c0e18181d303b223aa2b3cd0b167e04a468742b38de20aca2b1c723122915866a083f716b90c6e27b831a8abf355469d83fb16ad157637680fa8ab7354c1cf8d5c8ab32d546a983fb1a71151e2018d528a8b168c6a345439b7e2d3a0edc1db11e6182447c40e191f603841b0c361129515060b48b548a7f356c6a7840316b914d61b18dfe8a671cdc20645158a2a145c27a8f1c8a5f311c0af8d0c8a3305ac0b6815518710ce632e8ee10671142e34886f48a0f0b4449945038d4e2562205c40b19c909861308ce6881f0d8c76443b7876e092c4e4426b881e09ac25784ab18a513f61748c0689e711bc5a844f1976a2ecc1fc8bb689df00bc30c8e4489d72e2c274cb8907f22e12062c0c51181138e014802d03350c5678b831489c335641fc8d6085e30bc408a40fd8e5603f226fc4e109be2ccc2018ce089bf08941af86db0dda1b9c26f84e289cb11dc04444e38b9e2cec59e84e3095212bc63a8b1889c7113c417846f01122cb458188c1089a080c3828b39054e0a64384893a89c3337c1fd8b3289bf05dc417434f87d217d420d43158a4a0c92023c047062a2002086c7cb021a34642588d28821b12b41a740658056033c027817d00ca0432250c4ff0a72120c25044dd908631cc4b044db88f20fa427944d98ba631d21a1c3910685130e4c88e9a8983374423c89b488d711ac42b44bb8a9a133c4e585170af1108e69e8d4b07c2355a205cce307f2337a124c2491a69102620588b2880f10244594403880622ca200c4e311650ffe26d88b287fb0ffc45943fb87fa22ca1fcc3fb11650fde1fc88b287eb0fdc45943e187ea22ca1efc3e111650f5e1ef88b2873f101c459433f880222ca19ec33f0845098e13183d6860b13dc18241438e02050a13dc33d04f5070e33681c284cb005c1324267873e099a107c4c7041d0bb617282ec8973159438e44b582aa05ac61b449f8a7a3c4c0158db888ff005c3cc42ad855a22ca101c203011111f60f5858e88df13a4459446b9082073c450445f9092073c45442c9859212b42558c30867f0cfc62f84b11b1510ce27f856d0ad22eaa217cc2d059212bc679442398aa35dc2578d7a883f2d840ba8d188737075440682d902950cb62a6839a83171cdc27a818a85ab328c460842305aa042c20f862509ba22f216ac2d50846230439b832d0c4a1ce44a6432d89ba155c44642d58846230416a832d10061ce42ad44238e6e0e4c50d842311821cdc43a83170aae21f2211c2511ba5107e39c88c483bb07744894405911620e21f3c19f03420bde17b8851039a20f21f2c197042e20ba0c8c0d301ae05860c8816087af34b4690865319b10f4e4df817b02c630ba1dec3bd1165) (q (ReplayFast.packedGroup 6 0x27604e8088826704cc04444c18d72022225fc577011112de4a18088894f1f6c04444a391620222177c2ef0111126646b80888923226404444858aea022201dc03b0111012e025808887c70f8c044425d84ba022223dc59b011111e6382808888ef328c04444719b06022222dc4710111110e2218088885b3a2c0444427965e02221e8cca501110eae64b8088874f37ec04443999e8202221c0cbcf01110dfe789808886e73a3404443579ce602221a8ce7901110d3e70e8088860337c404442cf8a9a0222163c56901110aae27680888553140404442a189fe022214fc4f7011109ee2a7808884bf14e404442578e660222125c5530111091e23c808884531cac04442178afa0222108c57b011108362bc8088841715cc04442098ae20222100c56f011107fe2b6808883eb15ac04441f38a7a02220dfc53b011106de2848088835f186404441919ac22d6c0948d4c82830eac1d3890104f6240a07ec089084e11dc2a78df1042231cc54181f308b501de04485290a36148c1bf852d00ee02d6044857301e202d41b98a75028503c6282808881a311ec04440b5811215cc28d8e72813f0224011871f0ffd02562228ecc80ef15e46e8858280c3169c2d686f8807f00fc1638088807f02246ce8099041a082403b803f012a0344364859703ee0e6404f8061016a086c3bc40d181120e6429e819f0e02154412b866e816b0224078882f041607fc104814b041a14f410082250dae08a2030c0890132082c3498077007e22b407883990a7a1b6428286dd0a4a01f41958d9b01a6018204ac08903fe026410480f100ee052c01f83990a7a149c2908387013e20bc04a89cd0432086c10086d500c215ea04ac0890bfa250c0fb861680ef02244568099041600fc27a809501a202d410480f1073207fc29e807701fa273410c89ef011203c409bc201105d03f604484f50bfa094c49e85ef0635034610682bf0d9e184412f80890042153429e8351048d02d6044854d01e20e6429e819f0a6221ac16786931c110256044820b115a03c4113807d016a022201fc03f070e022427a854d0132082c10480f1073207fc29e8693091627bc26840778c5e022201fc08901fa026410588ad0e2603c403b803f012a1414292807d00c2041c19586eb022d018604480f1057e22b404c820b0a0a01f46cf882f11be08342b2852503fe08240a5871311820e6429e819f0ad215cc6cd87f90a6203442148bd100c21a040d788c4812b02240ff8099041203c40a5820b0a7a025441781410bea04da0a0c08906361e842924095807e02641058399044e086c37c81bf139a16b404a809f0c2e165c1548ac2826f38041e9403f811207fc04c820901e2052c07e871304460864112882f007e03ec0448137063500fe04488c104b214143778525020e20641558c57164e00fc610407781120264104820b115a0e64125853d033e149c294807707020a7c72b895a824b25f44bd817b02ce2c9a089cef9011102661508191022607d41008089073214f40db8099024a03c42a681130af207d40c882a1042e05040ff8de91cb2269c369842c84a7022429e819f097d049604481ff028203c40a588c10322044c0fa882f024a0224078882f03fe05040d5c819118104960d58b23024a100211ec44d0f01064604481130a7a38740448479022607d40c8418183021e020c8c089057e0e6429e81b71bf608f4376819106361a4c226878a847b022429e819f1bf6153c3768583088a0c6a089c08903ea03c41cc853d033e0c042b481b71b36026427f811301a6034411e86f1057e09040108531088e12da11ec2bf085a08f45e8827f04a50c0604482bf01e213fc28284910d2a081437586ef06f50a9e6ed8088840b247c04441f5811207d4282820485430224078882e840b022445681f501e20e6429e807d1b36022400b88ad01e213fc08941f5811203c41cc819f0a9e07d419488ad057e0b1c15087f700fa0a9c00b80530c7a22640c083010d7a124410281131e5e3a3424284470b050c0611981c313990a862ce808883eb022407888ad03ea0a84027807d08f20d3a150c08903ea22b407882a1059e12420fac089115a03c429e81f510523872102c79506ad07d604481ff028203c40a588c104960afc31f88ad073214f4102822f04760b1c0df89cd013e20bc0fa83011dce07dc19e826b811209ac23c83d0860302241538dd10fed081604488ad01e2050415f82050b3a1fda102c089118207fc078814b021a153c1cc853d033e0814153889903ee18e431e8635105e07d47738e29139a111c1198819060109ae13586631189124604483991df110b615f82448843112c77543d389a623041e8c40104910e7e485856312250d0e07a88b684030d0c0d58200868705e41a143879b3a0222114c38707e208a21c3c4a301110d4636b8578868f1e840444343835638aa19cc4cb0637108411442fb8b4a0d445d042d587a630a2164c6b714c10aa6496802905f60292100c2d5164507960af8b42835705dc2e441158916176207ac3d1118903be04484f7027601b407a8483070e323445a8e790a7203bc38f8445004613240d2801b1bc6270c0d5406d811213dc1a38af1063601d409d86190aaa054c186806d094e1b0c3058f450a2a3294100898b0eae086c1138f97060a1cdc37c844d0552045470582e5085a) (ReplayFast.packedGroup 6 0x187c2fe8630812f0404016802b00ea32444178d4308de353404b8bf6849b361c6c28ccf0b8e0bea0cbc2cf04be093208ac197022906162c2818504a22d42145c25f069d0a2617b89f485031c8c453425599660ebc6d24253841a1bb41f242518b0a0fdc69a41a3856a21320cec235047203620adc2831811036606c8d0e828733ac671849317bd04d6270814307f22fe466081351925050e64a8bfb198604d617483f281b30f74140409583ae0a7c0d7804680b30364054886500b22222023c30501a20c140238094814f0b3c39084c7034a0a2a04ac08d012a02a42c84095853e01ec046835f01de163c04a819f03e6141c0a188c508620a241298d67089a113c22580a7043e33145dc8d1118960c4414b40a782b60c5c3278d64812b163c14f807b011a0d7c10180ef014e02540d2842b091a0b4c158840b089a113c1f68dd904aa3d9c4f1837506ce0df44d5820909921be40ce86a4812b0b3c14f807b00de01d4390801b0346122c04484450a2a23142c78431002235a2046c35f04060b3c14f84c11efe02fc1cc82cb04a2134437d821f037e0234227844d0996163c04a843119a22f0414c8d8e812b029c2c788c5012a0e9423a862508622f0c0de8c68812b2dc45c782990c8a2dfa046c07b053e3dfc165858f086216c2023c239073217cc1018227047608cc2ef830508ce01ec14f806302a6101c3db8da7008e1b3436f84c3065a141c0be8135089e08f404681071a2d0236046857f17622f7c65b8ced05d2010c76e408d878e16a422f8107118a3db443c404784720e64113823b060a011c69e8cc719d6344c226823d078e35ac1488878808f11e41828239073217cc101823b053e011c04686f703ae025422784cb020e31445de8cef037a16a468b40958be608e41cc8203020e3502046c5ef0bda0b3c11c860700720c1403d829f00de1b4c04a8515091216642ff80750412159403185df08ce101c3dc87bd073217cc0eb81af0b1e02a445b8437011e370c04680c3089e2fd41798d34808f17bc2f68565044e08ec119830500f601bc03a829f09520cfc10486d3066634546848cbb15161a34023859f18650cfe11c83990a0e075c2c843338aca0b3c25482090da60254435801b034a1454244859904aa11346478cbd000234fa182c47103ae0a6c2c842f3892611aa0ccc19909f90bc605f86fa85d70d0c6bf8970852b08e46714197852a0cfc0cb42959a8a0f8469b428397f60fe45fa42819a1a0fe4684426387f2358a10dc2bf0751065e08a83f91a65024e1678092830f120c28241019a96357c19f8d5681eb342c59f84031a19024e12f83ba80d7024c14f842d020203ec10b817d030e06fc12b858f08e201ac14f8353085a06fc27d82bf116e03d46858ce102770f1c453406b81260a7c216810101f6085c0be83050d9604ec0eb8353059e133c0298509030e06fc12b865f09ea0c4c0a9821500d613ec14a88b701ea32446a58b871a1632fc5478c44827710b4049829f020203ec0be8509037e085c12b85af1dce086c115818708e204ea0c7c45f10c104ee14f8353085a06fc46288b704c613ec14180f5078e311465f830f1121040621681bf053e085c12b858f09ea11c4049851d06a20d4c14d85a70da6185c1828e750bfe04bc09d8101006609fc17882eb0e41040614f842d020206fc10b86df0dda095c2fa88b701ea32446a58e251a15040614f82170da60c1409d812f012605f41a982cf099a017412b842d037e169c30b859703861bb42c782590cbe054c1728101116e107407a869d0fd6150c64882150665024e14f8217031e1b7c179829f042e063c36585ad0126065c1af842d037e095c4dd858f1dce0a02199c1e30eea1e7c6858d4d197e0c44199428185360a7c21681bf116e136c34e80f5014632446a28d0b1a862fdc6a6828108820c4410f8cbe85e7063c2d6829f042e024c0cb835f032621ec578842d037e147401682f30e4211c412b84f51376163c32f84b904fe0bae24683c2831f024c1af829f085a06fc10b830704ae11f2049c29f032e0d7c0c9812f10f610b40df8351059e085c1a9829b095211c412b84f50b1e0964580818f044e169c0e182330da6185c2668597082e1a7403a823901461c843f5807f012633ac46288b705d603d41e38d248127108c6498b891a8603d42d28092884711ac2498bdb17fe2f940008bd4831f0d4421681bf053e085c12b8b0108e20d7c43d81930536063c23586f91dc20454211849308372fd45fb83f517f5063e14f84f5042e095c238835f032610b40df83510836132c0c7806115f1065e14f81970aba085a28dcce919ce191c67741159a8634d41fa8d5081130454044405980b202220f7c1ef0111019e0338088805f00bc044415b82b6022228ac583011106d60da808885470a8c044427784ee0222284c515011105360a6808889b7136c04444a189420222283cdfd011112ee25d80888987130c04444ef89de02221d8c3b1011114162f580888a031c64044439b873602220c5c18b0111127e24f8088886710cc04444ff9bae0222196c32d011113de725808880930124044429b853602220e5c1cb011107260e4808889eb3c840444305860a0222173c2e701110a1e143808889db3d2404442d985b2022226fc5db01110c6618c808886a70d4c044431386260222268ce9b0111)))) (q (q (ReplayFast.packedGroup 6 0x2b60ee81cd03b5025e0b58b0e81133114036cc4307ea3122035c8291332004c24f400781ae001a000c2570001011e11c825280730ac4169840a803b03646844007889e112c472400380ba113c2104001800200740fa820b000600e400381a118ee112428a8c77017a0d7c03a819301a604c2003c01d041601ac0018c870cbe08a4003804711821b24030c24900c212ac2568c4e80c30fac6214047817e163c01c80a900020074105806b000622dc4628229031e001c0a9820903ea0d0c303871f0046134c4e587c91d52011c35586d30d96064c293846b01b200ac29b80c3072a025c2d787cd00da01841d083ad028101b604488c5031e0d0c32f858f0c0e01b43f588450c4604ec333406d85ca134c1a186071cd2247442282ef1b860abc036409785ca1f2429584d30d560d0c2c786070046185c77385ff0d420bbc0a282b91b86099c157806100db19ac333838507f218946608e19188d01863f687ef1b4e1ef4137870e800f00e407788c10b1e02a411480bf031e152437f865f003a07d4035820b00060d2c0c980dd04121c7c0038e6900c2063c46280ad00da03240c780970c4a12b469d406d918a03243128d5480c322dc350851f08ca185c7d1842508d60ffc2408537092a2aa42894039800601ac00e8209041607d40008c870cbe163c05f8229105e00e403680610692001c4c286a10c2e169c14487dd1332005c35e406d817e134c4e580890da60a2435e87dc80c308a42c7865f190e000400e806b000620bc01c8209041607d405f88c10d920a243ee82ef04f21a8407c85e904d6169c19e4039841607d40e38c7706c60dbc1dc804d0fee11a44b986c91daa230411a8401021a146425e400380d6000432f8229009e00e40c1807d0692004c3b281471bba39a400140398002013c457806b003a082c0fa8343190e163c05f82290c0e1c7c03688c1007220bc4cc807d070e004c3b288431e76031c0d084490a2a123c25286df00c20abc05382bb035a2312053c8a903b22122030c40b118a036c15d403980da0004035801d041607d4643865f045200e409584390d92018430b86a100ea202201cc06d000222bc00e820b03ea321c30380a70b4e1b7c11c84a50c2e00e42fe8f030a29029e1148001003a082c03688af0412321c32f858f014e1b244c486f904ca19f458040a7817e163c05488c50452000403a88c1009e0464035801d03ea197c38f812d000e006c734842b08ca02b44428097831e22ec40a876d10bd01b6000806b003a082410581f5017e1c7c04b88af094201b409780950b1e02a443d8153009e197c0118075014e018430b86a105de1fac10a80f5047208ac09a819c81eb12842c7885b1602231423581430192036e15a88a68193213441b81cf10f1025e00088af0942013c035801d0416197c2c780bf0452266403e8387005a025c42d80c91602089c37c8e6b1252377414440c98002013c4cc807d005a163c11480bf0cbe01ac1c380970336004c1bd84e70da6070c1b180030642051a04bc2bf1cd2000c144406b803a08240fa80010cbe163c303871f00460f742278053064e111404a886b132600d4770859f03420ddc1b88039028e08d410f8320806b07d405f81c50511007600083430cbe163c01a80c900a60c9c035882f1daa007426586d71a16393c0af8c58803b000406480530cbe0c9c035807d1daa20bc2c78343006a007404b86e31a16393c0b58c04803b0d0c00080c900a6197c193806b00fa00b4648801d1daa20bc2c780350b4e1bb436f82270c2e17dc727824d1a3d03262c783430002094401ac1b705421bbc375882f006a3b5c6858079905e05ac5fb4035802e013c14889df0d7a127a000c3430cbe000410581b70dde1bac417832b0ace24d40ba815f164100061a1858f006a000407d85a70da61b7c0e186170bee0f940c2828b01ea0c4c07d827b069e11840f9806b1322043c287882f022200740f689b7192208840bc824c800308240fa80350686197c2c780bf0452181c38f802301b6046408181370152063c4628001015a113c18d85df0b4e1b4c36f86170bee01e4157866b0fda1dac2a5885e80f31c7c10483e5019e0154227849702fe032405484ef1b6a11240fa8023055a370c0618479118201e45a68b5109562d6a0bfc44f057e1fac156801d03da05fc5a6829716a105fe01180798276168a000c58f07ca04dc32f860700f23b8402e8c750b3e12a41c681a50072261c3c8880f04e6168c15f8b011036088452c8abf1576000451d407986361a8403c41378cbe163c417828907ce12642cf86a112ba0c6a081c03507ca08a42c7865f190e07d410480db019e1c7c01181a11bba167c734831b0006169c36986df1182185c24b85f70bfa1a8428a8809091e00740f68103105e1004686841f02ea0f5c59582fb16cd036e0ca8136806b321c32f858f017e08a4303871f00461bb407d81f504120c6c227803502fe0714120827304fa09fc13682f9007208640c0834901b5090637680fb03ea197c18d844f0e3e008c05f82090b1e00d40bf81c505ee149417987dd04f2090217bc445041207d405f871f00460fbc435899305e70d7c144417f82fe167c1f3882e806b181c0b08c750b3e06840d2819f00720a243908bd300690a5e1fd8b5b16522cfc2e282fa852312d45fb4251822a070c27b41018c1a) (q (ReplayFast.packedGroup 6 0x26c07e84b1085e01b45f340fd841600bc698806d17e1026e5a084b1169101e60db882f02be0554068820b005a00bc078806917ca16dc036c1f11182046c20c806d009a31dc025839e80db07c4460811d023610640268c77120901a6417805b9a2e057c628402d813600b403680b503fe06dc417802f01e207c415083e701a2016c070800300d210cc07e8079022103f606781b7054201e434a80e5932610c203cc2db086101a636c86e503e206dc1508527089210a477586950f1e01a202dc02f036e20bc1f3806d03fe07c41508079089210ac775800f00b6280434a8dbb0fc60292070c0b503e2169c64386170bfa10ca04dc02d00da06dc417809b02d6039204dc02d00da06dc04d882e80db03c40f881b71732004c4218f3b034201b42248079816a07fc163820b01e207c4150819d018501b60f881b701e22e6442181a100263cec19183b903fe0b1c150822705921124081402d836e20bc07881f100f2013c5cc8323115e2664016884307720dfc07081170dca1b6411c85f300da089c1a18321192203f42718199080a2dda08bc16b083503f60db816b105d038607881b7054205dc5f2806d132d01e6078832b0dd6045c2f981b7005e03c40f882a102ce01e4025810680f31d940a584a30a1d01b636c86e50566213c10e853480af17cc1a14043833238d2017c06d0086015c01780f101c204a2036c06d07020b4405f804300ae00bc0db81f1105e03c415086d9110e380414e8079040a280203cc47702ae01e41a140e180ae233c0db81f1105e230440c80f103e201b4292838105a2010c02b802f036e20bc15083af05b20754192831f1c2e04441bc82dd02ae3d840e5834280db010c02b88cf005e06dc0f8882f01e20a8419586d90256230403680ad10320b643e740ad988a2c741fb8c4280db0ef40ab806d015a05bc58e406d82c601b2056cbc907ee2c1203cc30108b6048c63982c1061101b625881591619010e1c080f1036e00bc05f81f1054208e4021806d015a3c5c19386f50b2a24c2036c1f3034d010e01780bf040a07c446082e500ae233c07881b7058a2614017822b031208e4165821f05a201e441782a107060984310806d053a0c9c5ba80fd0b6a09c41a1854503d220643b78c3718ba309c5ce8db1008638fa036c057005e06dc41780f100da05da03cc0bf00ae01e2056c111132e106a03cc3d9043e069202bc02f017e06dc0f880f105420e6c02b80ad0222038412583b307b208447bd83d5037e0d0c1b283231b4608e403c817681c3210c5cc4057836e0e6c01780bf01e207c41508f7b015a04440b381bf0422092c0a58cb307221374180402f836e00bc1cd82a1015a04440f880f1017e015c417817502d605a459f40ad817e07c40db8287081a052a02bc3d9043e0612017c0bf07b206dc07883e3005e08ac1658aa1084e02b402b80dd071e18ec1b6834c80af02fc15081b701e220bc1f1802f07b20b2c550842701c202b2017c0bf036e20bc1f183d9016206b40cf8057059600ba0d6c0bf07c602460488846834f11dc1c98695037102b605f83d901e206dc16582a104c206dc4678f7b105e13942c78145015a2fb20d2c43f196506160ff82c717320c8c4218255041e06120bacbe501cb05d45854007816a178400340e186c20b9407280e080db106c19d815900d9059e4178343012f059c04b419d9e0a083c37a4129963a31240948c4483370b5c2928da3135906160d087850892030a0c0c431000505de0bb8d0a82ff08cc18341779a1e0fd46844097812e2d0a0b3c16902ea2fa2001c00302ce000c2ac81b7000615645aa882f02ea05fa0a3c0911065001e0ff805d028e05cc0a9800682db1bac15340038006048e27281ee80072ad40c0844f089a05b46ae8bb90b9e000c4178177189605b46ae8d6516aa060c2928e0111820314662841105322e3400f80410242048c05b4183836e065436d86ed098505de2268d6501a22acc2cf8c751dc207cc10482031ace35a4384810701222122001cb55000605dc6a9418196aa351c2a3816d1aba3a0c62581b7105e058c0bfc6f11a2105b60b68b5482e709ec0b8c445018505b609485df0ab6351c001882f0bbe06dc2ad414783fe0b1c7428445018620bc1548e32800707fc55a8ab302a6051c2a0800317f9059e6ae8b5507fa34e20a3cc4b02ba2d520a2c82f02be2f1a0a0c491154104ee0af85ab0f8504de6b081371a9a0fd469f41378276050c0a08d610416054c6b881451a2a057c0b58136828b08d4111822f19da332464e8661079a168446d8bbb0fee00a45c8825b172d050e2708d788283358469f83fd16b504ee26b813b0282050c2708d7a82870fe469f414182ee2d6c0a980531daa05b45ff413b89ae04ec5ad81771ab104ee11d8d1502ce05cc09bcc4f115e2ffa098c37106d20f541f3412b9a9a2d6c1fb8d3e821f05ac5fc40db855a036c0008130821b04ac086810e826b05c43c486510e8d036e06d80bc82631564324855e825f146c0978d690ca23592097c65b0b1504ae095810d19f504ae0868d910ca2363a087c10f1b2e193c682410f8cc2192c680410d821a043c32286591a0d043e0868d930c9233fa086c6470cb6195467e41039c66030a07ac1fd0d8103be1a4876481b719442af40c796ba069c6ad40c38a2a14c410680b586d602d205ec5891ab5) (ReplayFast.packedGroup 6 0x231423388c7020e189433487ed0fde369c3de86290a22143421a40898bde177c06888c508ce0a1419a82af057e0b2c18c8885020e231c31287f10cd2217c3f68da71176230423488be80f3072401588af0fee31da03bc24b0fee01f40e280171e7501ce1b5807680db0aac0cb4069837e0832017c0d1005d019e2708d3e80bf010c6a0405d87fe34d2017c007005d015e0c38615115e0c6a021c2631ab500ce0038216805f095c10b402d800e13d2010c29b018900560d78007800e005437880f1036e00bc016802106b620bc018805313320dfc22a40318112055420d402f81e2005436e80070de2064419586ef03e206dc0178129006600c413d82a707c607cc460811b00860a2417181c508b22d745ab8709014d010e467814680670054378800701e200bc09481b702ba20ba017c007002a1bc419586ef01e207c40db82a1005e00cc02e8355094639644cb839c806700540f881b701dd00be00a81f1036e3c9a003c015008606dc078802f000e113c63b84e5054207fc019819f09f20e1c0b980d30d260d5434a4043802a00bc0db80f109ca034415081f1008601562c78180801f034422284e50026003c5ec83f1018616342c98be105be186a021c1ff046a0c9c41485950026047c2478172805f07fc00a80f1036e00bc016835b00860a2427c837f09ca2a82021c01501e206dc017835b005a072422b403381220a22017c033008607fc16380150dd21b7437880f103e206dc1508057118213e41bf8113105e0d9409b805f005e210c70980c31c66052402a849113e1017e1b182c7002a07c40db80bb134a0d24033814c80af06dc4178033002a1b7437880f103e206dc150813700ae0a241718349118211b402f806901c62124356883a80d32c2c1fe8bfa80bf2fd40b48b4c80af005436e86f101e204dc01980b503fe0b1c0f881b7068a230402b802f805e0b8462181551619015e0a5878507660a4a021c01503e206dc0d0819f051220bc1a2814b12ed00ce00a86f101e206dc0f888c10dba0a841aa83490d2a20bc7598137005e310c0ae8b4c805f12c462483fd163900b600a80f1036e0a841aa802c8043005407881f106920c8a00ac01509ca005401086eb07c500b634a8ed68043005407881f1036e0a84016832b0a4a0084094802f006100862f08e851c66090c01081ca806306dc417402d805a014c00a804d092100b60db80f1133200540df8e1e802b03c40db882f005a00cc018801503fe015c01780531dae057c417815517c900be0af8566802b017c0198031005a06dc417802f01e207c4150806900da0f9c00a804280db20bc460811d0236014c18a806b089e31dc34081d911d1010e0348033005a06dc021882e80d301a436a82a680d301a40b6806d01e200cc0db882f0062159c0b1834303c901b607881f1005a1494019832500be00c40db882f054206ac193859504f606840e284530d661fda034c25706ad017e07880b5013d00ce01680f1036e001c02f809f0065017e034802d01e224d42c68e8505423b8474182010dea1aa40f8852503d6017c1214069840203c40db802d000e3a0c0f884d9126a1834341818100bf03c40f8802d09b206dc0038e83040224d42c68e8505423b8437a86a914ba105402f819b07722612019c0f1005a09ec1508e851c6606dc2f084530a6210ac01980f1036e07c479e8b98806703c40db802d000e3a0c49a858d03e2136402e8525105e09141218033012e0d0c12b8683059a0402019c0cf0066006a02bc0f103e200b47008c85036e0a840f981ff140217cc0b34015805a03c40f88e01002a321437281b7105e0a84058844502e6280434a84330d320e5c76287548087082c0588131016a07fc163820b01e207c4150844502e610cc0698f610a1500c607881f1005a14940db882f1866308c0188c4908763c5c0298315189e32041888c4d00863114326807318a2095c4af404388320382018c1f1036e20bc642843a805b00bc078802d00d201b436c86eb006202b46288c33079608e46228c2b189e19942f98227064a308c1888950806306dc417802f03e201e404d80430606046c0184043813601b436c802d036e20bc1508057014a010c24d811080af07c4460404380da03c40db882f00d21b6402183bd0256058c258805716bd010e03681b7105e047404d86e500d203c415082330be609841a1817f1922010c4a0409b80da1bac03484a3036e20bc0f888c1023600b448786d903e2230437584a30542046c488811d01e214dc04d8904814b02942588d0902b22fd2052cd1502b22ffa04dc4810bbe135c19282bd013612543e287bb044e0ef409581630962102204dc0dd022501e60f888c1036e00b403c802f105e0474125877b12a501e60db882f005e01e408d890a80f300bc0f8896880db01a40db802d01e205dc417815f011101a601681b7105e03c4105806d00f201a404d80a518660386417816b0289029607881b7005e20bc1f380d1016a082c0f882a1083209840158015002e1a5424f80a505b61af40fc84330852111c07a81068137312421d8c3507fa2c6a03cc06d036e20bc068802d00f210ec61940798dca00bc0db882f07ce03c41508233047230cc0b581450832098401580e1002a005c34a849f07920292036c0d1005e07c4460820b005a06dc41780f102aa057c0ae80790db2))) (q (q (ReplayFast.packedGroup 6 0x2f45ae844f02ca2ef4272882f089a141c6b6800d0a4a38044608ccb082212bc14c8b931ae2007c71b8041061e048405b400d98a22d740b28183105d002e068831b089a031c00080031aa2355432288c48013001c002c8c10012002c006800505050036005800917f2001600c882f000a0c6c1af801d078e0184068804b018a1cbc019812d009e0c3400482af10a220f40d484eb0052006c03f8083010a13c420982b101920c74057888901be039c00640198016002418d8005105e012c062835f006600741e38025131225e400c80d70a0a11ac41e80270352099405084ea804f20f40748888804b001418d806101a2002c417835f003a0f1c01980c50096092c448883d035213ac01481b5104e020c0438caf08ca22a443786ad00cd002e004831b02a60224200801d17f20554623804f00fa004c0fd808906920072004c31b000a0abc03080d100aa3b544578009118210040058079188e046c4628819068221440d182b7076e212a005c31b00aa00ac0058077017e0a22005c31b00aa3b54500850308fd002602a882e800b01840378007063601ec4608235003a002402a822b000a100441740058636015476a8051115e08d400e8c47079e1df46fb831b046a00746a880551daa0134278805101a2002c2748cc11926009400281bd024d009618d80551daa013470682590281002e18d80551daa0134278803701021dfc3b0877d1bee324c2d080250e82079c090825901720a3401c4009800e00246a8800700120c6c037800b04563252005c0070012056c01382e900c201bc03d808f11820ffc69b84ad18920c6c068821f1986303418683bf018a002c0f18259007206d44c4846b090e1412005c007063601bc047800902b623041ff8d37095a3124174821f1986303418683bf00ea009c1ef876f0eea36c43af87630f3e17e407580ed066e0a3400581cf008a0232004c08f000e0c6c037804305060fe4004822b191d00261fc88c107fe001c18d8e1b05d2009c220876f0eea0c343af876301da032c004800b019a310c027898903760c2c27480290036020c046c0b309e1010e0038d35000e2fe4047806111820c6c03780d10456087c649808d1982386c1868311061e1dbc0a18c471b6217e414683bf00ea0244021804505861c544374045800e0c6c1df886d008902461e588e2811f001c18d806f046a022400e408d8b760f7c6498cc109aa081a03dc007063601bc025882f046a007403d808982f2043a03dc00700de0c6c0258235003a20bc45781790a5d01be003840a80c3001c08a405d94023b5202ac17d006701ec003805500661c7c011805d07ba014c04a80c50a4a0c9c7008e910b2a163413d81af1e9a08a41af86f9032600ac7d3813f00c21aa412f8171013901860c6804b005e03cc17f82fd101e08fc10d82d307863904134810a80bb00cc03086d3000e134c062805c80c300cc00381af0002015413b804b005e1644054843080bb012c2c88055802a31dc12581c706c601540f980a90ea5015663b80a300f600cc017804b049611740e3800103ae230402a82d304560cd202ac0330002001c1af819318ee0134125845d038e1cbc025802f01aa0ac402a8dd903c203e202ac02f00960ac400384a900aa1b4c64280f880ab0d7c003804b005e08fc3e080391d221be2019c06105ea00cc123803309ca00cc02a806100de053c13d88c1000e0eac02e83271d22127411a86fa80bb141c025802f118a063c02e8281008501be017827b009601544608507000e0eac462846b07fe356c09c829480c3001c1d3805500ea01ec02588c10a0e145c12f80611d22022402e872f04ea26f40fb8bd706be17942e68239011d017602e846a80c3085c02a806f00c2380c3d1406180aa0184460408980aa2304030835f00960154460807b07ae06fc12f8507005e0234397846b118a0ffc6868d5b02720f2c671821f01110236017807b037e097c02a804b1182141c48e808d0b9a08e4047827508d623141ff8150811f06fc01786c91d42321c09788c4811b141c0c9804b11820f5c1518f2f01b2010c1e5808904ea31dc5ee81f70d51022623583ff188e04ec6604055853e025426883dd11a1012e003804b018a06bc048404b80960e6405f84d1047206fc017818b06b20152031c3e903a1012e02584c5011a11c2025c35d053e065419c82f0807f018c068827b118a17bc01f80011dce163c04780970096229c463808903be08941aa8885013210f2044c0d104f6018c01f8001012e23142f78ee7011e012c083858f0c2e093c0a98007026a036c22780890826253c6e68124812f001c04f404b82a6001c101804b0156129c460814b10321b6c200812505aa1944630408f81a2018c01f858f0bde3b9c0008237057e0b2c044c00701a223144428089118e041c3128d8d02f634ba044c8a702a6001c101804b015623040a58819113610041978c38807f03440018431007e08b404d808f011100fe068800304f6029445384310bde001c344803f096e08a431b80f701ea1134156403f81a2000c453888f066210c404b808f03b20a144238231007e03dc66940a5800e02fc04fc4bf0121025e06888a703b2211c01f888501ee025a04dc0d1000610c42f78153000e0abc15f82cb110a025c11486370632080c02580f503fa0f040a5844d07a5025e06888b70bbe) (ReplayFast.packedGroup 5 0x5e0e9885e800b07cc0a98007068e01e42378005076900061a3800100f2000a009c46310bd003e15580928013001c004400d809601240178507000e06bc0f98347004601541bf8021086201cc0cf800d018a112c2c785b102260a9402c800504f6011c01482b105d900360628007001212ec00d803300c5002e005827b000e02fc034400b84f60292004c03303290016003801700160454002800f06be006420088c108de01b445e40058016005c003831b000a002c00b800706be0d541a4800d00121fdc7408012801300141af8223046a103c003801700160d54004801d00fa013c25d401d8012015c015802917f206c44cb400d84ba01e40608ed517f2002402b8996800b002c00b8007001a003c1af898508d20012006c00f001a002c00b8007046a088c20584f1051e3302006c01906b60074006871f0016005c1e88008803b002c00b8007003a082402f401d800e005c005800f06aa08d411780d1001200e425d82bb00ca13e2009c4bb0009003e0058017000e0c6a005c0070036149400e844f06be0d6c460801f105e09ec226840100161c7c161820d001b07cc15d400b803623041af8017003a139441784010692001c00588290026003c0fd800c801f0d7c0298ed5003a20a411a801b04f61b8c10483b1001d009638f83aa804700040c0401f803623041af801d0a4a005c00384e5047a20bc11a8401001600741ad84b701a2041a00ec007002e03ec00d8017000e0d7c02983271332320411a830100762304417865f080220ac175401b86be006c00e801f046a08bc029899909fe001c10b899900fa095c000834307b601c4438401f8036005c00380fa803b006c00383128037006c00e8ee1001a03441ad8203020d007600e801700360d6c0688203000e041c063401d802e001c00d86f306be13942268355046a01b40688b01021a231200dc44d089e0fbc272835506be0d6c003871f0dae1b8c10480010046007400d823500d62f842c380348037006c001401d800e084a00dc2cf088a21ac272882f089a113c1f780d107ce161c0b080e50221005e1af882f0be61bb44628017000e110c01f8216802f08ec3768007002e006c460840108862da432d86510006070c5b2401b800e08ec373847909e622f200bc2370279003600f801d00360034628815300b6005c0aa8c00802f00ac76a8829002e00240368f10803b0034628801d003e08ec0af81c0803f0034019882e803b003402a882f001a08ec02d401b801a00cc417800d042e31440aa815f1a2e08ec00d80531dae300200dc0330062002424284ed03e60172006c0070a7e031c0068d5a80330d7c417400d98a2)) (q (ReplayFast.packedGroup 3 0x1c1e288c51bba003407b88850022231c0d983a30c4a11cc2a486ad111e0ca44088009001e1d2c08c803d09660f741ff824706e5005e0178001105e000c0dd8013078a231408282e7111e004446381d71bba230407b81b2801f0024003886d17ba0e2a006ccaf09be1144016400583e602a407f4003800220bc0068847039e217a000c02f000a054c00a88bd000e097c001889b03b2211c0e9885f08f614042188000800710f400c8005117a005c017830d0036231c0cf8153002a1704447875111820424007808b086201b4001401b82a6080c11481331182052c40c8c50803309ec0028025117900160ec8847000a) (ReplayFast.packedGroup 0 0x2c453802f002e22f400a8001105e000c0eb88c1090206ec00980050712))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23707 : (runProg 6 (evenMask 217) (s23707,get4 s23707 0) p23707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h34 h62 h72 h80 h84 h98 h103 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4041 u8 8) u62 62) u72 72) u126 126)
  have u81 := (R (R (R (R Z4042 u8 8) u62 62) u72 72) u126 126)
  have u33 := (R (R (R (R Z4043 u8 8) u62 62) u72 72) u126 126)
  have u97 := (R (R (R (R Z4044 u8 8) u62 62) u72 72) u126 126)
  have good : Claims4 f s23707 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3857,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z6194 u34 34) u98 98),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1835,(R (R Z7256 u34 34) u98 98),Z1835,Z1835⟩,(R u113 Z2719 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z4821 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1142,Z6468,Z1142,Z1142⟩,⟨(R u45 Z2084 45),Z7506,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2886⟩,⟨⟨Z499,Z5224,Z499,Z499⟩,⟨Z1354,Z6698,Z1354,Z1354⟩,⟨Z2281,Z7678,Z2281,Z2281⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z595,Z5980,Z595,Z595⟩,⟨(R u93 Z1499 93),Z6974,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),Z7798,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4738 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1022 84),Z6266,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1868 u98 98),Z7319,(R Z1868 u98 98),(R Z1868 u98 98)⟩,(R Z2786 u126 126)⟩,⟨⟨(R Z294 u72 72),(R (R Z4852 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1193,(R (R Z6534 u34 34) u98 98),Z1193,Z1193⟩,⟨(R Z2184 u98 98),Z7532,(R Z2184 u98 98),(R Z2184 u98 98)⟩,(R Z2971 u62 62)⟩,⟨⟨Z525,(R (R Z5462 u62 62) u126 126),Z525,Z525⟩,⟨Z1408,Z6771,Z1408,Z1408⟩,⟨(R u109 Z2319 109),Z7706,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3272⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6034,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),Z7083,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2526 49),Z3589⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4761 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1038 84),Z6368,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1972 u98 98),Z7352,(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2835⟩,⟨⟨Z343,(R (R (R (R Z4892 u8 8) u62 62) u72 72) u126 126),Z343,Z343⟩,⟨Z1229,(R (R Z6564 u34 34) u98 98),Z1229,Z1229⟩,⟨Z2225,(R (R Z7590 u34 34) u98 98),Z2225,Z2225⟩,(R u124 Z3034 124)⟩,⟨⟨Z555,(R (R Z5596 u62 62) u126 126),Z555,Z555⟩,⟨(R u84 Z1444 84),Z6830,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2364 109),(R (R Z7740 u34 34) u98 98),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3319⟩,⟨⟨Z767,Z6082,Z767,Z767⟩,⟨(R u93 Z1595 93),Z7158,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2587 49),Z3694⟩⟩,⟨⟨⟨Z139,(R (R Z4783 u8 8) u72 72),Z139,Z139⟩,⟨Z1114,Z6418,Z1114,Z1114⟩,⟨(R u103 Z2027 103),Z7379,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2858⟩,⟨⟨Z471,Z5011,Z471,Z471⟩,⟨(R u93 Z1299 93),Z6616,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2249,(R (R Z7644 u34 34) u98 98),Z2249,Z2249⟩,(R u124 Z3090 124)⟩,⟨⟨(R u16 Z572 16),(R (R Z5707 u62 62) u126 126),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1483 29),Z6849,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2435,(R (R Z7757 u34 34) u98 98),Z2435,Z2435⟩,Z3385⟩,⟨⟨Z883,Z6136,Z883,Z883⟩,⟨Z1774,Z7231,Z1774,Z1774⟩,(R Z2649 u60 60),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z967 84),Z6210,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1841 u34 34),Z7272,(R Z1841 u34 34),(R Z1841 u34 34)⟩,Z2750⟩,⟨⟨(R u65 Z232 65),(R (R Z4827 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1146,Z6488,Z1146,Z1146⟩,⟨(R u109 Z2121 109),Z7515,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2891⟩,⟨⟨Z503,Z5262,Z503,Z503⟩,⟨Z1358,Z6753,Z1358,Z1358⟩,⟨(R u124 Z2287 124),(R (R Z7688 u34 34) u98 98),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3216⟩,⟨⟨Z606,(R (R Z5992 u34 34) u98 98),Z606,Z606⟩,⟨(R u29 Z1503 29),(R (R Z6994 u34 34) u98 98),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2499 49),Z7811,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4744 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1026 84),Z6276,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7332,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R Z2810 u39 39)⟩,⟨⟨Z298,(R (R Z4858 u8 8) u72 72),Z298,Z298⟩,⟨Z1198,(R (R Z6541 u34 34) u98 98),Z1198,Z1198⟩,⟨Z2189,Z7546,Z2189,Z2189⟩,(R Z2997 u126 126)⟩,⟨⟨Z536,(R (R Z5504 u62 62) u126 126),Z536,Z536⟩,⟨Z1413,(R (R Z6796 u34 34) u98 98),Z1413,Z1413⟩,⟨(R u109 Z2323 109),Z7716,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u16 Z682 16),Z6050,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1567 29),Z7088,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2550 113),Z3613⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4767 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1044 29),Z6382,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2007 103),(R (R Z7356 u34 34) u98 98),(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2844⟩,⟨⟨(R Z347 u72 72),(R (R Z4919 u62 62) u126 126),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1236,Z6572,Z1236,Z1236⟩,⟨Z2232,(R (R Z7595 u34 34) u98 98),Z2232,Z2232⟩,Z3051⟩,⟨⟨Z560,(R (R Z5615 u62 62) u126 126),Z560,Z560⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6837,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2394 45),(R (R Z7744 u34 34) u98 98),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3328⟩,⟨⟨(R Z774 u80 80),Z6094,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1624,Z7179,Z1624,Z1624⟩,(R u49 Z2591 49),Z3722⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4803 u8 8) u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1124,Z6426,Z1124,Z1124⟩,⟨Z2041,Z7388,Z2041,Z2041⟩,Z2865⟩,⟨⟨Z478,Z5061,Z478,Z478⟩,⟨Z1321,Z6638,Z1321,Z1321⟩,⟨Z2257,(R (R Z7648 u34 34) u98 98),Z2257,Z2257⟩,(R u124 Z3094 124)⟩,⟨⟨(R u16 Z576 16),(R (R Z5741 u62 62) u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1487 93),Z6868,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2466,(R (R Z7762 u34 34) u98 98),Z2466,Z2466⟩,Z3455⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6146,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u103 Z1796 103),Z7240,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R (R Z2653 u20 20) u60 60),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,Z6244,Z979,Z979⟩,⟨Z1851,Z7308,Z1851,Z1851⟩,Z2770⟩,⟨⟨Z267,(R (R Z4838 u8 8) u72 72),Z267,Z267⟩,⟨Z1155,Z6500,Z1155,Z1155⟩,⟨Z2136,(R (R Z7523 u34 34) u98 98),Z2136,Z2136⟩,(R u113 Z2927 113)⟩,⟨⟨Z508,(R (R Z5296 u62 62) u126 126),Z508,Z508⟩,⟨Z1369,Z6757,Z1369,Z1369⟩,⟨(R u45 Z2303 45),(R (R Z7692 u34 34) u98 98),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3235⟩,⟨⟨(R Z613 u80 80),Z6008,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z6999 u34 34) u98 98),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2508 113),Z7836,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4750 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1030 84),Z6288,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1940,Z7341,Z1940,Z1940⟩,Z2820⟩,⟨⟨(R Z321 u8 8),(R (R Z4864 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1203,(R (R Z6548 u34 34) u98 98),Z1203,Z1203⟩,⟨Z2209,Z7551,Z2209,Z2209⟩,(R Z3023 u60 60)⟩,⟨⟨Z543,Z5528,Z543,Z543⟩,⟨Z1425,Z6818,Z1425,Z1425⟩,⟨(R u109 Z2328 109),Z7732,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3300⟩,⟨⟨(R Z718 u80 80),Z6058,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z7108 u34 34) u98 98),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2557 113),Z3645⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4773 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),Z6396,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2013 103),(R (R Z7361 u34 34) u98 98),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2849⟩,⟨⟨(R u65 Z440 65),Z4984,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1245 84),Z6586,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2238,Z7618,Z2238,Z2238⟩,(R u124 Z3082 124)⟩,⟨⟨Z564,Z5659,Z564,Z564⟩,⟨(R u124 Z1452 124),(R (R Z6841 u34 34) u98 98),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2411 109),(R (R Z7748 u34 34) u98 98),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3351⟩,⟨⟨(R u16 Z781 16),Z6114,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1653 u80 80),Z7203,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2612 113),Z3758⟩⟩,⟨⟨⟨Z176,(R (R (R (R Z4811 u8 8) u62 62) u72 72) u126 126),Z176,Z176⟩,⟨Z1133,Z6440,Z1133,Z1133⟩,⟨(R (R Z2053 u8 8) u39 39),Z7492,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,Z2869⟩,⟨⟨Z486,Z5098,Z486,Z486⟩,⟨Z1341,Z6650,Z1341,Z1341⟩,⟨Z2272,Z7653,Z2272,Z2272⟩,(R u124 Z3098 124)⟩,⟨⟨Z580,(R (R Z5812 u62 62) u126 126),Z580,Z580⟩,⟨(R u93 Z1491 93),(R (R Z6891 u34 34) u98 98),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2475,(R (R Z7768 u34 34) u98 98),Z2475,Z2475⟩,Z3489⟩,⟨⟨(R u84 Z923 84),Z6162,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1815 u97 97),Z7246,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u124 Z2671 124),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4733 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1017 84),(R (R Z6256 u34 34) u98 98),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1862,Z7313,Z1862,Z1862⟩,(R Z2782 u126 126)⟩,⟨⟨Z290,(R (R Z4843 u8 8) u72 72),Z290,Z290⟩,⟨Z1167,Z6520,Z1167,Z1167⟩,⟨Z2172,(R (R Z7527 u34 34) u98 98),Z2172,Z2172⟩,(R u113 Z2939 113)⟩,⟨⟨Z512,Z5432,Z512,Z512⟩,⟨Z1394,Z6767,Z1394,Z1394⟩,⟨(R u109 Z2315 109),Z7698,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3260⟩,⟨⟨Z618,Z6018,Z618,Z618⟩,⟨(R u93 Z1534 93),Z7054,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3578⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4755 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1034 84),Z6360,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1950 u34 34),Z7346,(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R u103 Z2829 103)⟩,⟨⟨(R Z326 u39 39),(R (R Z4875 u8 8) u72 72),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z6556 u34 34) u98 98),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2219,Z7573,Z2219,Z2219⟩,(R u124 Z3030 124)⟩,⟨⟨Z547,Z5547,Z547,Z547⟩,⟨Z1440,Z6825,Z1440,Z1440⟩,⟨(R u109 Z2356 109),(R (R Z7736 u34 34) u98 98),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3310⟩,⟨⟨Z722,Z6068,Z722,Z722⟩,⟨(R u93 Z1591 93),(R (R Z7132 u34 34) u98 98),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2577 49),Z3653⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4778 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,(R (R Z6410 u34 34) u98 98),Z1095,Z1095⟩,⟨(R u103 Z2022 103),Z7370,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2853⟩,⟨⟨(R u65 Z452 65),Z4998,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1286 93),Z6604,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2243,Z7637,Z2243,Z2243⟩,(R u124 Z3086 124)⟩,⟨⟨Z568,Z5667,Z568,Z568⟩,⟨(R u84 Z1456 84),(R (R Z6845 u34 34) u98 98),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2421 109),(R (R Z7752 u34 34) u98 98),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3359⟩,⟨⟨(R u16 Z789 16),Z6128,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1657 u80 80),Z7208,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u113 Z2616 113),Z3793⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4815 u8 8) u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1137,Z6458,Z1137,Z1137⟩,⟨(R u103 Z2061 103),Z7501,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z2876⟩,⟨⟨Z492,(R (R Z5163 u62 62) u126 126),Z492,Z492⟩,⟨Z1347,Z6666,Z1347,Z1347⟩,⟨(R u124 Z2276 124),Z7671,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u16 Z584 16),Z5966,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1495 93),Z6912,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2484 u80 80),Z7780,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3496⟩,⟨⟨Z927,Z6180,Z927,Z927⟩,⟨Z1825,(R (R Z7250 u34 34) u98 98),Z1825,Z1825⟩,(R u49 Z2682 49),Z3850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z6196 u34 34) u98 98),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1836,Z7264,Z1836,Z1836⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z4822 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1143,Z6470,Z1143,Z1143⟩,⟨(R u109 Z2110 109),Z7507,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2887⟩,⟨⟨Z500,Z5247,Z500,Z500⟩,⟨Z1355,Z6736,Z1355,Z1355⟩,⟨(R u124 Z2284 124),Z7679,(R u124 Z2284 124),(R u124 Z2284 124)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z599,Z5982,Z599,Z599⟩,⟨Z1500,Z6975,Z1500,Z1500⟩,⟨(R u49 Z2491 49),Z7799,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4739 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1023 84),Z6268,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1870 u98 98),(R (R Z7322 u34 34) u98 98),(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z2787⟩,⟨⟨(R Z295 u72 72),(R (R Z4854 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1195,(R (R Z6536 u34 34) u98 98),Z1195,Z1195⟩,⟨Z2185,Z7533,Z2185,Z2185⟩,(R u124 Z2976 124)⟩,⟨⟨Z528,Z5464,Z528,Z528⟩,⟨Z1409,Z6772,Z1409,Z1409⟩,⟨(R u109 Z2320 109),Z7708,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3273⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6038,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1557 29),Z7084,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2529 49),Z3591⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4763 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1039 84),Z6374,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1974,(R (R Z7353 u34 34) u98 98),Z1974,Z1974⟩,Z2840⟩,⟨⟨(R u103 Z344 103),(R (R (R (R Z4896 u8 8) u62 62) u72 72) u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1231,(R (R Z6566 u34 34) u98 98),Z1231,Z1231⟩,⟨Z2229,(R (R Z7591 u34 34) u98 98),Z2229,Z2229⟩,(R u124 Z3035 124)⟩,⟨⟨Z556,Z5597,Z556,Z556⟩,⟨Z1445,Z6831,Z1445,Z1445⟩,⟨(R u45 Z2383 45),(R (R Z7741 u34 34) u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3320⟩,⟨⟨(R Z771 u80 80),Z6084,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1604,Z7163,Z1604,Z1604⟩,(R u49 Z2588 49),Z3710⟩⟩,⟨⟨⟨Z141,(R (R Z4799 u8 8) u72 72),Z141,Z141⟩,⟨Z1117,Z6420,Z1117,Z1117⟩,⟨(R u103 Z2028 103),Z7382,(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2859⟩,⟨⟨Z472,Z5015,Z472,Z472⟩,⟨(R Z1304 u81 81),Z6624,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2251,(R (R Z7645 u34 34) u98 98),Z2251,Z2251⟩,(R u124 Z3091 124)⟩,⟨⟨Z573,(R (R Z5715 u62 62) u126 126),Z573,Z573⟩,⟨(R u93 Z1484 93),Z6855,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2452,(R (R Z7758 u34 34) u98 98),Z2452,Z2452⟩,Z3417⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z6138,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R (R Z1786 u33 33) u39 39),Z7233,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R (R Z2650 u20 20) u60 60),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z968 84),Z6218,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1842 u34 34),Z7274,(R Z1842 u34 34),(R Z1842 u34 34)⟩,(R Z2756 u62 62)⟩,⟨⟨(R u65 Z233 65),(R (R Z4829 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1147,(R (R Z6494 u34 34) u98 98),Z1147,Z1147⟩,⟨(R u109 Z2122 109),Z7516,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2892⟩,⟨⟨Z504,(R (R Z5266 u62 62) u126 126),Z504,Z504⟩,⟨Z1359,(R (R Z6754 u34 34) u98 98),Z1359,Z1359⟩,⟨(R u124 Z2288 124),(R (R Z7689 u34 34) u98 98),(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3232⟩,⟨⟨Z607,Z5996,Z607,Z607⟩,⟨(R u29 Z1505 29),(R (R Z6995 u34 34) u98 98),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7821,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4746 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1027 84),Z6278,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7333 u34 34) u98 98),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u103 Z2816 103)⟩,⟨⟨(R Z299 u72 72),(R (R Z4859 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1199,(R (R Z6542 u34 34) u98 98),Z1199,Z1199⟩,⟨Z2197,Z7547,Z2197,Z2197⟩,Z2999⟩,⟨⟨Z539,Z5517,Z539,Z539⟩,⟨Z1414,Z6799,Z1414,Z1414⟩,⟨(R u109 Z2324 109),Z7717,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 Z3296 124)⟩,⟨⟨Z696,Z6052,Z696,Z696⟩,⟨(R u29 Z1568 29),Z7089,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2552 113),Z3619⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4769 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),Z6384,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2008 103),(R (R Z7357 u34 34) u98 98),(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z2845⟩,⟨⟨Z406,Z4927,Z406,Z406⟩,⟨(R u84 Z1238 84),Z6576,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2235,(R (R Z7596 u34 34) u98 98),Z2235,Z2235⟩,(R u124 Z3079 124)⟩,⟨⟨Z561,(R (R Z5636 u62 62) u126 126),Z561,Z561⟩,⟨(R u124 Z1449 124),Z6838,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2398 45),(R (R Z7745 u34 34) u98 98),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3333⟩,⟨⟨Z776,Z6096,Z776,Z776⟩,⟨(R u16 Z1625 16),Z7180,(R u16 Z1625 16),(R u16 Z1625 16)⟩,(R u113 Z2602 113),Z3729⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z4804 u8 8) u72 72),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1127,Z6432,Z1127,Z1127⟩,⟨Z2042,Z7489,Z2042,Z2042⟩,Z2866⟩,⟨⟨Z482,Z5067,Z482,Z482⟩,⟨Z1322,Z6640,Z1322,Z1322⟩,⟨(R Z2267 u60 60),(R (R Z7649 u34 34) u98 98),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u16 Z577 16),(R (R Z5748 u62 62) u126 126),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1488 93),Z6874,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2469,(R (R Z7763 u34 34) u98 98),Z2469,Z2469⟩,Z3460⟩,⟨⟨(R u84 Z920 84),Z6154,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1800,Z7242,Z1800,Z1800⟩,(R (R Z2654 u20 20) u60 60),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,Z6246,Z980,Z980⟩,⟨Z1852,Z7309,Z1852,Z1852⟩,Z2773⟩,⟨⟨(R Z270 u8 8),(R (R Z4839 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1158,Z6504,Z1158,Z1158⟩,⟨Z2152,(R (R Z7524 u34 34) u98 98),Z2152,Z2152⟩,(R u113 Z2928 113)⟩,⟨⟨Z509,(R (R Z5308 u62 62) u126 126),Z509,Z509⟩,⟨Z1370,Z6760,Z1370,Z1370⟩,⟨(R u45 Z2312 45),(R (R Z7694 u34 34) u98 98),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3237⟩,⟨⟨(R Z614 u80 80),Z6012,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z7000 u34 34) u98 98),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2511 113),Z7839,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4751 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1031 84),Z6292,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1945 u34 34),(R (R Z7343 u34 34) u98 98),(R Z1945 u34 34),(R Z1945 u34 34)⟩,(R u103 Z2821 103)⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R (R (R Z4866 u8 8) u62 62) u72 72) u126 126),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1205,(R (R Z6550 u34 34) u98 98),Z1205,Z1205⟩,⟨Z2212,Z7553,Z2212,Z2212⟩,(R u124 Z3026 124)⟩,⟨⟨Z544,(R (R Z5530 u62 62) u126 126),Z544,Z544⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z6819 u34 34) u98 98),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2330 45),(R (R Z7733 u34 34) u98 98),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u124 Z3307 124)⟩,⟨⟨(R Z719 u80 80),(R (R Z6062 u34 34) u98 98),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z7128 u34 34) u98 98),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2574 u98 98),Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4774 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),Z6398,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2016 103),Z7362,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2850⟩,⟨⟨(R u65 Z441 65),Z4992,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1251 u72 72),Z6588,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2239,(R (R Z7633 u34 34) u98 98),Z2239,Z2239⟩,(R u124 Z3083 124)⟩,⟨⟨Z565,(R (R Z5661 u62 62) u126 126),Z565,Z565⟩,⟨(R u84 Z1453 84),(R (R Z6842 u34 34) u98 98),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2412 109),(R (R Z7749 u34 34) u98 98),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3352⟩,⟨⟨(R u16 Z783 16),Z6116,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1654,Z7204,Z1654,Z1654⟩,(R u113 Z2613 113),Z3762⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4812 u8 8) u72 72),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1134,Z6444,Z1134,Z1134⟩,⟨(R (R Z2055 u8 8) u39 39),Z7494,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z2870⟩,⟨⟨Z488,(R (R Z5100 u62 62) u126 126),Z488,Z488⟩,⟨Z1342,Z6656,Z1342,Z1342⟩,⟨Z2273,Z7658,Z2273,Z2273⟩,(R u124 Z3099 124)⟩,⟨⟨Z581,Z5907,Z581,Z581⟩,⟨(R u93 Z1492 93),Z6905,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2478,Z7769,Z2478,Z2478⟩,Z3491⟩,⟨⟨(R u84 Z924 84),Z6164,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1818,Z7247,Z1818,Z1818⟩,(R u124 (R u84 Z2672 84) 124),Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4734 u8 8) u72 72),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u84 Z1018 84),Z6258,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1865 u98 98),Z7314,(R Z1865 u98 98),(R Z1865 u98 98)⟩,Z2783⟩,⟨⟨Z291,(R (R (R (R Z4847 u8 8) u62 62) u72 72) u126 126),Z291,Z291⟩,⟨Z1172,Z6524,Z1172,Z1172⟩,⟨Z2175,(R (R Z7528 u34 34) u98 98),Z2175,Z2175⟩,Z2942⟩,⟨⟨Z519,Z5438,Z519,Z519⟩,⟨Z1396,Z6768,Z1396,Z1396⟩,⟨(R u109 Z2316 109),Z7703,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3261⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6024,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,Z7057,Z1553,Z1553⟩,Z2522,Z3581⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4756 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1035 84),(R (R Z6362 u34 34) u98 98),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1954,Z7347,Z1954,Z1954⟩,(R u103 Z2830 103)⟩,⟨⟨Z340,(R (R Z4884 u8 8) u72 72),Z340,Z340⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z6558 u34 34) u98 98),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2222,(R (R Z7578 u34 34) u98 98),Z2222,Z2222⟩,(R u124 Z3031 124)⟩,⟨⟨Z548,Z5571,Z548,Z548⟩,⟨(R u84 Z1441 84),Z6827,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2357 109),(R (R Z7737 u34 34) u98 98),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3314 u126 126)⟩,⟨⟨Z724,Z6070,Z724,Z724⟩,⟨(R u93 Z1592 93),(R (R Z7135 u34 34) u98 98),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2578 49),Z3656⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4779 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1107,(R (R Z6412 u34 34) u98 98),Z1107,Z1107⟩,⟨(R u103 Z2024 103),Z7372,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2855⟩,⟨⟨Z455,Z5002,Z455,Z455⟩,⟨(R u93 Z1287 93),Z6606,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2244,Z7638,Z2244,Z2244⟩,(R u124 Z3087 124)⟩,⟨⟨Z569,Z5668,Z569,Z569⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z6846 u34 34) u98 98),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7753 u34 34) u98 98),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3373⟩,⟨⟨(R u16 Z790 16),(R (R Z6130 u34 34) u98 98),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1658 u80 80),(R (R Z7217 u34 34) u98 98),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u113 Z2617 113),Z3794⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4816 u8 8) u72 72),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1138,Z6460,Z1138,Z1138⟩,⟨(R u103 Z2064 103),(R (R Z7502 u34 34) u98 98),(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z2878⟩,⟨⟨Z496,(R (R Z5176 u62 62) u126 126),Z496,Z496⟩,⟨Z1350,Z6668,Z1350,Z1350⟩,⟨Z2277,Z7673,Z2277,Z2277⟩,(R u124 Z3103 124)⟩,⟨⟨Z585,Z5968,Z585,Z585⟩,⟨(R u93 Z1496 93),Z6920,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2485 u80 80),Z7785,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3498⟩,⟨⟨(R Z934 u81 81),Z6182,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1826,(R (R Z7251 u34 34) u98 98),Z1826,Z1826⟩,(R u113 Z2708 113),Z3853⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z959 u17 17) u20 20),Z6200,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1837,Z7265,Z1837,Z1837⟩,Z2731⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z4824 u8 8) u62 62) u72 72) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1144,Z6472,Z1144,Z1144⟩,⟨(R u109 Z2115 109),(R (R Z7512 u34 34) u98 98),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2888⟩,⟨⟨Z501,(R (R Z5256 u62 62) u126 126),Z501,Z501⟩,⟨Z1356,Z6748,Z1356,Z1356⟩,⟨(R u124 Z2285 124),Z7681,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z600,Z5986,Z600,Z600⟩,⟨(R u29 Z1501 29),(R (R Z6992 u34 34) u98 98),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2492 49),Z7800,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4740 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1024 84),Z6270,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1871,Z7323,Z1871,Z1871⟩,Z2796⟩,⟨⟨(R Z296 u72 72),(R (R Z4855 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1196,(R (R Z6538 u34 34) u98 98),Z1196,Z1196⟩,⟨(R Z2186 u98 98),Z7535,(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R u124 Z2987 124)⟩,⟨⟨Z531,Z5469,Z531,Z531⟩,⟨Z1410,Z6775,Z1410,Z1410⟩,⟨(R u109 Z2321 109),Z7709,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3274⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6046,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),(R (R Z7085 u34 34) u98 98),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2531 49),Z3594⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4764 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1040 84),Z6378,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u103 Z2004 103),(R (R Z7354 u34 34) u98 98),(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2841⟩,⟨⟨(R u103 Z345 103),(R (R (R (R Z4899 u8 8) u62 62) u72 72) u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u84 Z1232 84),(R (R Z6568 u34 34) u98 98),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2230,(R (R Z7592 u34 34) u98 98),Z2230,Z2230⟩,Z3037⟩,⟨⟨Z557,Z5601,Z557,Z557⟩,⟨(R u124 Z1446 124),Z6832,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2385 45),(R (R Z7742 u34 34) u98 98),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3321⟩,⟨⟨(R Z772 u80 80),Z6086,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1606,Z7177,Z1606,Z1606⟩,(R u49 Z2589 49),Z3712⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4800 u8 8) u72 72),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1119,Z6422,Z1119,Z1119⟩,⟨(R u103 Z2029 103),Z7386,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2860⟩,⟨⟨Z475,Z5016,Z475,Z475⟩,⟨Z1307,Z6630,Z1307,Z1307⟩,⟨Z2253,(R (R Z7646 u34 34) u98 98),Z2253,Z2253⟩,(R u124 Z3092 124)⟩,⟨⟨Z574,(R (R Z5723 u62 62) u126 126),Z574,Z574⟩,⟨(R u93 Z1485 93),Z6865,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u16 Z2453 16),(R (R Z7759 u34 34) u98 98),(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3422⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z6140,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z7238 u34 34) u98 98),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R Z2651 u20 20),Z3813⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3881,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u84 Z969 84),Z6224,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1849,Z7277,Z1849,Z1849⟩,Z2757⟩,⟨⟨Z244,(R (R Z4831 u8 8) u72 72),Z244,Z244⟩,⟨Z1148,(R (R Z6496 u34 34) u98 98),Z1148,Z1148⟩,⟨(R u109 Z2128 109),Z7520,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u49 Z2895 49)⟩,⟨⟨Z506,Z5272,Z506,Z506⟩,⟨Z1360,Z6755,Z1360,Z1360⟩,⟨(R u45 Z2297 45),(R (R Z7690 u34 34) u98 98),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3233⟩,⟨⟨Z611,Z6000,Z611,Z611⟩,⟨(R u29 Z1508 29),(R (R Z6996 u34 34) u98 98),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2506 113),Z7829,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4747 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1028 84),Z6280,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u109 Z1917 109),Z7334,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2817⟩,⟨⟨Z300,(R (R Z4862 u8 8) u72 72),Z300,Z300⟩,⟨Z1200,(R (R Z6544 u34 34) u98 98),Z1200,Z1200⟩,⟨Z2198,Z7548,Z2198,Z2198⟩,Z3018⟩,⟨⟨Z541,Z5521,Z541,Z541⟩,⟨Z1416,Z6806,Z1416,Z1416⟩,⟨(R u109 Z2325 109),Z7719,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u124 Z3297 124)⟩,⟨⟨Z714,Z6054,Z714,Z714⟩,⟨(R u29 Z1569 29),Z7091,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2553 113),Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4770 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),Z6386,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2009 103),(R (R Z7358 u34 34) u98 98),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2846⟩,⟨⟨(R u1 Z408 1),(R (R Z4935 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1240 84),Z6578,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2236,Z7601,Z2236,Z2236⟩,(R u124 Z3080 124)⟩,⟨⟨Z562,(R (R Z5648 u62 62) u126 126),Z562,Z562⟩,⟨(R u84 Z1450 84),(R (R Z6839 u34 34) u98 98),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2409 109),(R (R Z7746 u34 34) u98 98),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3335⟩,⟨⟨(R u16 Z778 16),Z6106,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u16 Z1626 16),Z7181,(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u113 Z2603 113),Z3737⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z4808 u8 8) u72 72),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1128,Z6434,Z1128,Z1128⟩,⟨Z2044,Z7490,Z2044,Z2044⟩,Z2867⟩,⟨⟨Z483,(R (R Z5071 u62 62) u126 126),Z483,Z483⟩,⟨Z1323,Z6644,Z1323,Z1323⟩,⟨Z2269,(R (R Z7650 u34 34) u98 98),Z2269,Z2269⟩,(R u124 Z3096 124)⟩,⟨⟨(R u16 Z578 16),Z5774,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1489 93),Z6877,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2472,(R (R Z7765 u34 34) u98 98),Z2472,Z2472⟩,Z3465⟩,⟨⟨(R u84 Z921 84),Z6156,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u103 Z1808 103),Z7243,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u124 (R u84 Z2663 84) 124),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z988 u81 81),Z6252,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1853,(R (R Z7310 u34 34) u98 98),Z1853,Z1853⟩,Z2779⟩,⟨⟨Z281,(R (R Z4840 u8 8) u72 72),Z281,Z281⟩,⟨Z1160,Z6506,Z1160,Z1160⟩,⟨(R Z2158 u34 34),(R (R Z7525 u34 34) u98 98),(R Z2158 u34 34),(R Z2158 u34 34)⟩,(R u113 Z2933 113)⟩,⟨⟨Z510,(R (R Z5312 u62 62) u126 126),Z510,Z510⟩,⟨Z1380,Z6763,Z1380,Z1380⟩,⟨(R u109 Z2313 109),(R (R Z7695 u34 34) u98 98),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3242⟩,⟨⟨(R Z616 u80 80),Z6014,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1531 93),Z7011,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),Z7842,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3550⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4753 u8 8) u72 72),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u84 Z1032 84),Z6352,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1946 u34 34),Z7344,(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R u103 Z2823 103)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4872 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1210,(R (R Z6552 u34 34) u98 98),Z1210,Z1210⟩,⟨Z2215,Z7555,Z2215,Z2215⟩,(R u124 Z3028 124)⟩,⟨⟨Z545,Z5531,Z545,Z545⟩,⟨(R (R Z1438 u20 20) u60 60),Z6822,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2331 45),(R (R Z7734 u34 34) u98 98),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u124 Z3308 124)⟩,⟨⟨(R Z720 u80 80),(R (R Z6064 u34 34) u98 98),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1583 93),(R (R Z7130 u34 34) u98 98),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2575,Z3651⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4775 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1088 93),Z6402,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2019 103),Z7364,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2851⟩,⟨⟨(R u65 Z446 65),Z4996,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1255 29),Z6592,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2240,Z7635,Z2240,Z2240⟩,(R u124 Z3084 124)⟩,⟨⟨(R u16 Z566 16),Z5662,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z6843 u34 34) u98 98),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7750 u34 34) u98 98),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3355⟩,⟨⟨(R u16 Z784 16),Z6118,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1655 u80 80),(R (R Z7205 u34 34) u98 98),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2614 113),Z3763⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4813 u8 8) u72 72),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1135,(R (R Z6454 u34 34) u98 98),Z1135,Z1135⟩,⟨(R u103 Z2057 103),Z7495,(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z2872⟩,⟨⟨Z489,Z5142,Z489,Z489⟩,⟨Z1343,Z6658,Z1343,Z1343⟩,⟨(R u124 Z2274 124),Z7662,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u16 Z582 16),Z5954,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1493 93),(R (R Z6907 u34 34) u98 98),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2482,Z7774,Z2482,Z2482⟩,Z3493⟩,⟨⟨(R u84 Z925 84),Z6170,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1823,(R (R Z7248 u34 34) u98 98),Z1823,Z1823⟩,(R u124 (R u84 Z2674 84) 124),Z3843⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4736 u8 8) u72 72),Z35,Z35⟩,⟨(R u84 Z1019 84),Z6260,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1866 u98 98),Z7316,(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R Z2784 u126 126)⟩,⟨⟨Z292,(R (R Z4849 u8 8) u72 72),Z292,Z292⟩,⟨Z1190,Z6528,Z1190,Z1190⟩,⟨Z2178,(R (R Z7529 u34 34) u98 98),Z2178,Z2178⟩,Z2946⟩,⟨⟨Z522,(R (R Z5441 u62 62) u126 126),Z522,Z522⟩,⟨Z1406,(R (R Z6769 u34 34) u98 98),Z1406,Z1406⟩,⟨(R u109 Z2317 109),Z7704,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3263⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6026,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),Z7060,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2523 49),Z3582⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4757 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1036 84),(R (R Z6364 u34 34) u98 98),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1966,Z7349,Z1966,Z1966⟩,(R u103 Z2832 103)⟩,⟨⟨(R u103 Z341 103),(R (R (R (R Z4887 u8 8) u62 62) u72 72) u126 126),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z6560 u34 34) u98 98),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2223,(R (R Z7588 u34 34) u98 98),Z2223,Z2223⟩,(R u124 Z3032 124)⟩,⟨⟨Z550,Z5592,Z550,Z550⟩,⟨Z1442,Z6828,Z1442,Z1442⟩,⟨(R u109 Z2359 109),(R (R Z7738 u34 34) u98 98),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3317⟩,⟨⟨(R u16 Z729 16),Z6074,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1593 93),(R (R Z7136 u34 34) u98 98),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2579 49),Z3672⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4780 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1108,Z6414,Z1108,Z1108⟩,⟨(R u103 Z2025 103),Z7375,(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2856⟩,⟨⟨Z459,Z5006,Z459,Z459⟩,⟨(R u93 Z1292 93),Z6608,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2246,Z7639,Z2246,Z2246⟩,(R u124 Z3088 124)⟩,⟨⟨(R u16 Z570 16),(R (R Z5670 u62 62) u126 126),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u124 Z1458 124),(R (R Z6847 u34 34) u98 98),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7754 u34 34) u98 98),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3375⟩,⟨⟨(R u16 Z793 16),(R (R Z6132 u34 34) u98 98),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1765,Z7227,Z1765,Z1765⟩,Z2626,Z3795⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4819 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1139,Z6464,Z1139,Z1139⟩,⟨(R Z2082 u72 72),Z7503,(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z2880⟩,⟨⟨Z497,(R (R Z5188 u62 62) u126 126),Z497,Z497⟩,⟨Z1352,Z6680,Z1352,Z1352⟩,⟨(R u124 Z2278 124),Z7674,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u124 Z3104 124)⟩,⟨⟨Z593,Z5974,Z593,Z593⟩,⟨(R u93 Z1497 93),(R (R Z6949 u34 34) u98 98),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2486 u80 80),Z7786,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3500⟩,⟨⟨Z936,Z6184,Z936,Z936⟩,⟨Z1827,(R (R Z7252 u34 34) u98 98),Z1827,Z1827⟩,(R u113 Z2713 113),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z960 u17 17) u20 20),Z6208,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1838,Z7269,Z1838,Z1838⟩,Z2734⟩,⟨⟨(R u65 Z227 65),(R (R Z4826 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1145,Z6476,Z1145,Z1145⟩,⟨(R u109 Z2116 109),Z7513,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2889⟩,⟨⟨Z502,Z5257,Z502,Z502⟩,⟨Z1357,Z6752,Z1357,Z1357⟩,⟨Z2286,Z7684,Z2286,Z2286⟩,Z3211⟩,⟨⟨Z605,(R (R Z5990 u34 34) u98 98),Z605,Z605⟩,⟨(R u29 Z1502 29),(R (R Z6993 u34 34) u98 98),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2496 49),Z7801,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4741 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1025 84),Z6272,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7324,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R Z2808 u39 39)⟩,⟨⟨(R Z297 u72 72),(R (R (R (R Z4857 u8 8) u62 62) u72 72) u126 126),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1197,(R (R Z6540 u34 34) u98 98),Z1197,Z1197⟩,⟨(R Z2188 u98 98),Z7537,(R Z2188 u98 98),(R Z2188 u98 98)⟩,(R u124 Z2988 124)⟩,⟨⟨Z533,(R (R Z5492 u62 62) u126 126),Z533,Z533⟩,⟨Z1411,Z6778,Z1411,Z1411⟩,⟨(R u109 Z2322 109),Z7714,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3284⟩,⟨⟨Z671,Z6048,Z671,Z671⟩,⟨(R u29 Z1566 29),Z7086,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2549 113),Z3596⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R (R Z4766 u8 8) u62 62) u72 72) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1041 84),Z6380,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u103 Z2006 103),(R (R Z7355 u34 34) u98 98),(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2842⟩,⟨⟨(R u103 Z346 103),(R (R (R (R Z4903 u8 8) u62 62) u72 72) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u84 Z1234 84),Z6570,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2231,(R (R Z7594 u34 34) u98 98),Z2231,Z2231⟩,Z3038⟩,⟨⟨Z559,(R (R Z5606 u62 62) u126 126),Z559,Z559⟩,⟨(R u84 Z1447 84),Z6835,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2386 45),(R (R Z7743 u34 34) u98 98),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3323⟩,⟨⟨(R Z773 u80 80),Z6090,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u16 Z1623 16),(R (R Z7178 u34 34) u98 98),(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u49 Z2590 49),Z3719⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4802 u8 8) u72 72),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1122,Z6424,Z1122,Z1122⟩,⟨Z2030,Z7387,Z2030,Z2030⟩,Z2864⟩,⟨⟨Z476,Z5017,Z476,Z476⟩,⟨Z1309,Z6632,Z1309,Z1309⟩,⟨Z2255,(R (R Z7647 u34 34) u98 98),Z2255,Z2255⟩,(R u124 Z3093 124)⟩,⟨⟨Z575,(R (R Z5736 u62 62) u126 126),Z575,Z575⟩,⟨(R u93 Z1486 93),Z6867,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2456,(R (R Z7761 u34 34) u98 98),Z2456,Z2456⟩,Z3427⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6142,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1789 u33 33),Z7239,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R (R Z2652 u20 20) u60 60),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z970 84),Z6242,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1850,Z7307,Z1850,Z1850⟩,Z2764⟩,⟨⟨Z247,(R (R (R (R Z4836 u8 8) u62 62) u72 72) u126 126),Z247,Z247⟩,⟨Z1154,Z6498,Z1154,Z1154⟩,⟨(R Z2133 u97 97),(R (R Z7522 u34 34) u98 98),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u113 Z2921 113)⟩,⟨⟨Z507,(R (R Z5283 u62 62) u126 126),Z507,Z507⟩,⟨Z1368,Z6756,Z1368,Z1368⟩,⟨(R u45 Z2299 45),(R (R Z7691 u34 34) u98 98),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3234⟩,⟨⟨(R Z612 u80 80),Z6004,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z6997 u34 34) u98 98),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2507 113),Z7833,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z4749 u8 8) u62 62) u72 72) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1029 84),Z6284,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1924,Z7336,Z1924,Z1924⟩,(R u103 Z2819 103)⟩,⟨⟨Z317,(R (R Z4863 u8 8) u72 72),Z317,Z317⟩,⟨Z1201,(R (R Z6546 u34 34) u98 98),Z1201,Z1201⟩,⟨Z2199,Z7550,Z2199,Z2199⟩,(R Z3021 u60 60)⟩,⟨⟨Z542,Z5522,Z542,Z542⟩,⟨Z1419,Z6809,Z1419,Z1419⟩,⟨(R u109 Z2326 109),Z7729,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3299⟩,⟨⟨Z715,Z6056,Z715,Z715⟩,⟨(R u93 Z1580 93),Z7093,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2555 113),Z3642⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4772 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),Z6392,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2010 103),(R (R Z7360 u34 34) u98 98),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2847⟩,⟨⟨(R u65 Z434 65),Z4969,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1242,Z6580,Z1242,Z1242⟩,⟨Z2237,Z7605,Z2237,Z2237⟩,(R u124 Z3081 124)⟩,⟨⟨Z563,Z5653,Z563,Z563⟩,⟨Z1451,(R (R Z6840 u34 34) u98 98),Z1451,Z1451⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7747 u34 34) u98 98),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3339⟩,⟨⟨(R u16 Z780 16),Z6108,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1628,Z7202,Z1628,Z1628⟩,(R u113 Z2604 113),Z3756⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4809 u8 8) u72 72),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1132,Z6436,Z1132,Z1132⟩,⟨Z2047,(R (R Z7491 u34 34) u98 98),Z2047,Z2047⟩,Z2868⟩,⟨⟨Z485,Z5089,Z485,Z485⟩,⟨Z1327,Z6648,Z1327,Z1327⟩,⟨(R u124 Z2271 124),(R (R Z7651 u34 34) u98 98),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u124 Z3097 124)⟩,⟨⟨Z579,(R (R Z5800 u62 62) u126 126),Z579,Z579⟩,⟨(R u93 Z1490 93),Z6880,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2473,(R (R Z7767 u34 34) u98 98),Z2473,Z2473⟩,Z3488⟩,⟨⟨(R u84 Z922 84),Z6158,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u103 Z1809 103),Z7244,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u124 (R u84 Z2669 84) 124),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1016 84),(R (R Z6254 u34 34) u98 98),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1854,Z7311,Z1854,Z1854⟩,(R Z2781 u126 126)⟩,⟨⟨Z282,(R (R Z4842 u8 8) u72 72),Z282,Z282⟩,⟨Z1165,Z6508,Z1165,Z1165⟩,⟨Z2166,(R (R Z7526 u34 34) u98 98),Z2166,Z2166⟩,(R u113 Z2934 113)⟩,⟨⟨Z511,Z5421,Z511,Z511⟩,⟨Z1383,Z6766,Z1383,Z1383⟩,⟨(R u109 Z2314 109),(R (R Z7696 u34 34) u98 98),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3258⟩,⟨⟨(R Z617 u80 80),Z6016,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1532 93),Z7039,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2515 113),Z7845,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3575⟩⟩,⟨⟨⟨Z88,(R (R Z4754 u8 8) u72 72),Z88,Z88⟩,⟨(R u84 Z1033 84),Z6356,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1947 u34 34),Z7345,(R Z1947 u34 34),(R Z1947 u34 34)⟩,(R u103 Z2827 103)⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R (R (R Z4874 u8 8) u62 62) u72 72) u126 126),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1216,(R (R Z6554 u34 34) u98 98),Z1216,Z1216⟩,⟨Z2218,(R (R Z7568 u34 34) u98 98),Z2218,Z2218⟩,(R u124 Z3029 124)⟩,⟨⟨Z546,Z5541,Z546,Z546⟩,⟨(R (R Z1439 u20 20) u60 60),Z6824,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2334 45),(R (R Z7735 u34 34) u98 98),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u124 Z3309 124)⟩,⟨⟨(R Z721 u80 80),Z6066,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z7131 u34 34) u98 98),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2576 49),Z3652⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4777 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1091 u81 81),Z6408,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u103 Z2021 103),Z7369,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2852⟩,⟨⟨(R u65 Z447 65),Z4997,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1281 93),Z6596,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2242,Z7636,Z2242,Z2242⟩,(R u124 Z3085 124)⟩,⟨⟨Z567,Z5666,Z567,Z567⟩,⟨(R u124 Z1455 124),(R (R Z6844 u34 34) u98 98),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2420 109),(R (R Z7751 u34 34) u98 98),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3357⟩,⟨⟨(R u16 Z787 16),Z6126,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1656 u80 80),Z7206,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2615 113),Z3774⟩⟩,⟨⟨⟨Z182,(R (R Z4814 u8 8) u72 72),Z182,Z182⟩,⟨Z1136,(R (R Z6456 u34 34) u98 98),Z1136,Z1136⟩,⟨(R u103 Z2058 103),Z7499,(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z2875⟩,⟨⟨Z491,Z5161,Z491,Z491⟩,⟨Z1346,Z6660,Z1346,Z1346⟩,⟨Z2275,Z7668,Z2275,Z2275⟩,(R u124 Z3101 124)⟩,⟨⟨(R u16 Z583 16),Z5962,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1494 93),Z6909,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2483 u80 80),Z7776,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3495⟩,⟨⟨Z926,Z6178,Z926,Z926⟩,⟨Z1824,(R (R Z7249 u34 34) u98 98),Z1824,Z1824⟩,Z2681,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4737 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1021 84),Z6262,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1867 u98 98),Z7318,(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R Z2785 u126 126)⟩,⟨⟨Z293,(R (R Z4850 u8 8) u72 72),Z293,Z293⟩,⟨Z1191,Z6530,Z1191,Z1191⟩,⟨(R Z2183 u98 98),(R (R Z7530 u34 34) u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R Z2970 u60 60)⟩,⟨⟨Z524,Z5460,Z524,Z524⟩,⟨Z1407,Z6770,Z1407,Z1407⟩,⟨(R u109 Z2318 109),Z7705,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3264⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6030,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),Z7082,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2524 49),Z3585⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4758 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1037 84),Z6366,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1971 u98 98),Z7351,(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u103 Z2833 103)⟩,⟨⟨(R u103 Z342 103),(R (R Z4889 u8 8) u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u84 Z1228 84),(R (R Z6562 u34 34) u98 98),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2224,(R (R Z7589 u34 34) u98 98),Z2224,Z2224⟩,(R u124 Z3033 124)⟩,⟨⟨Z551,Z5594,Z551,Z551⟩,⟨(R u124 Z1443 124),(R (R Z6829 u34 34) u98 98),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2362 109),(R (R Z7739 u34 34) u98 98),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3318⟩,⟨⟨Z750,Z6078,Z750,Z750⟩,⟨(R u93 Z1594 93),Z7147,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2586 49),Z3691⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z4782 u8 8) u62 62) u72 72) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1111,Z6416,Z1111,Z1111⟩,⟨(R u103 Z2026 103),Z7377,(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2857⟩,⟨⟨Z465,(R (R Z5010 u62 62) u126 126),Z465,Z465⟩,⟨(R u93 Z1293 93),Z6614,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2247,(R (R Z7643 u34 34) u98 98),Z2247,Z2247⟩,(R u124 Z3089 124)⟩,⟨⟨(R u16 Z571 16),(R (R Z5703 u62 62) u126 126),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6848,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2424 109),(R (R Z7756 u34 34) u98 98),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3382⟩,⟨⟨(R u16 Z796 16),Z6134,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1773,(R (R Z7228 u34 34) u98 98),Z1773,Z1773⟩,Z2628,Z3797⟩⟩,⟨⟨⟨Z194,(R (R Z4820 u8 8) u72 72),Z194,Z194⟩,⟨Z1140,Z6466,Z1140,Z1140⟩,⟨Z2083,Z7505,Z2083,Z2083⟩,Z2882⟩,⟨⟨Z498,(R (R Z5220 u62 62) u126 126),Z498,Z498⟩,⟨Z1353,Z6696,Z1353,Z1353⟩,⟨(R u124 Z2280 124),Z7677,(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z594,Z5976,Z594,Z594⟩,⟨(R u93 Z1498 93),Z6966,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2487 u80 80),Z7797,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3501⟩,⟨⟨Z953,Z6192,Z953,Z953⟩,⟨Z1828,(R (R Z7255 u34 34) u98 98),Z1828,Z1828⟩,(R u113 Z2714 113),Z3855⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23707 ok23707)
