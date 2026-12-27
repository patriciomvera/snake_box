import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s31961 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 8707745990788493377558) (lf 57349)) (node (lf 8486322024707295297670) (lf 6715389545532692463640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 8265006131814288850990) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 137999715532836) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268778631) (lf 3490133) (lf 1044942872669356080) (lf 10268778631)) (node (lf 35737416622125) (lf 864777994168942620) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 9371846814931498893376) (lf 5839167571) (lf 5839167571)) (node (lf 62129722499121) (lf 1153059505665212472) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14161207443) (lf 918841536568459288) (lf 9445795942803289505896) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 14362001436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 9371954912317672259668) (lf 2056403) (lf 2056403)) (node (lf 9372058511608756486326) (lf 7674521149379438624776) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10268876937) (lf 1135014320159031342) (lf 10268876937) (lf 10268876937)) (node (lf 1135012671898681516) (lf 9298167906335885885470) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1876069) (lf 1130534357749841932) (lf 1876069) (lf 1876069)) (node (lf 70926084087873) (lf 7231862345302922264590) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1597587) (lf 3359023) (lf 7674593222366639472676) (lf 1597587)) (node (lf 127555698196616) (lf 98966247473176) (lf 127555698196616) (lf 127555698196616)) (node (lf 1053954476615417994) (lf 7896026217641687826484) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104396091621) (lf 1130504672680280102) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476787339) (lf 3178857) (lf 1153052355081388080) (lf 11476787339)) (node (lf 16308953267) (lf 1008900880973791260) (lf 16308953267) (lf 16308953267)) (node (lf 14832803989) (lf 8265105220901695832128) (lf 14832803989) (lf 14832803989)) (node (lf 132507057856721) (lf 1130531063778312272) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 810731505810817156) (lf 105564055535644) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416639129) (lf 1135039055815114780) (lf 12416639129) (lf 12416639129)) (node (lf 15101305045) (lf 1130484879457419272) (lf 15101305045) (lf 15101305045)) (node (lf 2007225) (lf 7674728314962298044424) (lf 2007225) (lf 2007225))) (node (node (lf 122606218043535) (lf 1135014321366990912) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325175) (lf 7822230229749414133804) (lf 17114325175) (lf 17114325175)) (node (lf 15906676933) (lf 1062934733740933134) (lf 15906676933) (lf 15906676933)) (node (lf 141304224686273) (lf 8781713106670514438158) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 13221568645) (lf 3309881) (lf 7674728330355460833316) (lf 13221568645)) (node (lf 90673421238059478307651620) (lf 8265006119719660945432) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 112713566560397) (lf 131953475846196) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 101163324604464) (lf 1957999) (lf 1957999))) (node (node (lf 13758734477) (lf 3211639) (lf 9003083065844430651448) (lf 13758734477)) (node (lf 134702591025317) (lf 1135006070465789980) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761493) (lf 8265096218100487585864) (lf 1761493) (lf 1761493)) (node (lf 68727329415221) (lf 1153049058358591592) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 100615985504407) (lf 878307491057238046) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564861) (lf 8855247890182446678046) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 1062934733338279944) (lf 17114587351) (lf 17114587351)) (node (lf 114852675792889672121417788) (lf 9445777875628221857800) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1297089471254331416) (lf 17047249022) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 140750441922744) (lf 7527172396562072010796) (lf 140750441922744) (lf 140750441922744)) (node (lf 843815) (lf 1130517865612050452) (lf 843815) (lf 843815)) (node (lf 3514795) (lf 936830091722620948) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 3227973) (lf 8707691956389057855526) (lf 188423)) (node (lf 25841409253391) (lf 123155503644696) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843418185) (lf 9371810780636921724982) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144045712696983726) (lf 140747891277872) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9597722761) (lf 3383707) (lf 9445795923012080205892) (lf 9597722761)) (node (lf 30239992635415) (lf 1135012667535654940) (lf 30239992635415) (lf 30239992635415)) (node (lf 761931) (lf 123159530176596) (lf 761931) (lf 761931)) (node (lf 9298262528114529304756) (lf 1153059509289091182) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1677910037) (lf 11544059948) (lf 1677910037) (lf 1677910037)) (node (lf 4362575925) (lf 8855355976573503766558) (lf 4362575925) (lf 4362575925)) (node (lf 13060808272824844976162) (lf 738675560435449868) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 141304358887647) (lf 8707691942095406694412) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12148056197) (lf 1080947480969052184) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172895966150788) (lf 9298239971626505338924) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175145191) (lf 137998776008726) (lf 16175145191) (lf 16175145191)) (node (lf 3277077) (lf 9445795896623801139220) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 9518673074317735018500) (lf 3326245) (lf 8781587010278994346006) (lf 9518673074317735018500)) (node (lf 12416508041) (lf 7822194189957278826520) (lf 12416508041) (lf 12416508041)) (node (lf 114912455598217) (lf 9371864819434403758126) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792478797) (lf 936838892849070116) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 110511187370119) (lf 3490135) (lf 1044949469739221040) (lf 110511187370119)) (node (lf 1369129474381430828) (lf 1008893184392282140) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1744981) (lf 8265060184905422045248) (lf 1744981) (lf 1744981)) (node (lf 70926083956785) (lf 1130531062973005892) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 29138736029715) (lf 1008913529116033048) (lf 9076870070726705397868) (lf 29138736029715)) (node (lf 35737953558553) (lf 17046683676) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956932425629850) (lf 9298239994716249522262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577896633) (lf 7674584199774221926408) (lf 16577896633) (lf 16577896633))) (node (node (lf 1269787) (lf 878307492667850806) (lf 1269787) (lf 1269787)) (node (lf 8523358271) (lf 9372080983420424912926) (lf 8523358271) (lf 8523358271)) (node (lf 7047258149) (lf 1130538755796418572) (lf 7047258149) (lf 7047258149)) (node (lf 141304359002337) (lf 9076536752677232869390) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1409359877) (lf 3506479) (lf 882795691481890852) (lf 1409359877)) (node (lf 11745468587) (lf 9371756720948718764056) (lf 11745468587) (lf 11745468587)) (node (lf 42336231399437) (lf 7896071253637961613364) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091565) (lf 1130517866820010022) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1155085) (lf 3309929) (lf 9445615772429915291704) (lf 1155085)) (node (lf 31339638579237) (lf 918829986595848220) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 8855446067257749012544) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919587536) (lf 1130534362313244752) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 954862087049461892) (lf 1335324) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288703129) (lf 7527046288075924013086) (lf 106115288703129) (lf 106115288703129)) (node (lf 16980353237) (lf 747682759421771784) (lf 16980353237) (lf 16980353237)) (node (lf 1153056760913526968) (lf 9002893888271801679880) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 999903581552459918) (lf 13423370312) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581121) (lf 9371756731943835041836) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 1153059502846640142) (lf 15369543845) (lf 15369543845)) (node (lf 17248821441) (lf 6789077440436839301140) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074183301) (lf 3473723) (lf 8707800041680603316260) (lf 11074183301)) (node (lf 130304812884133) (lf 7527172385566955733016) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724033677) (lf 8855446060660679245876) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735787) (lf 114359611818032) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9961448981879698046982) (lf 3342711) (lf 8707800059272789360708) (lf 9961448981879698046982)) (node (lf 9002857885867424759972) (lf 12214255644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761433) (lf 117661435084876) (lf 1761433) (lf 1761433)) (node (lf 13724904574675183108148) (lf 1099008061853302892) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118208171532435) (lf 954870333990141982) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056381) (lf 8264961087021922041886) (lf 2056381) (lf 2056381)) (node (lf 8657838161) (lf 1098963530357309448) (lf 8657838161) (lf 8657838161)) (node (lf 9445872513900345131196) (lf 9445795890026731372552) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1351843) (lf 711652306021744664) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 8265060173910305767468) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 1130533258775068692) (lf 16577847527) (lf 16577847527)) (node (lf 3227913) (lf 8781478922788425629716) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 8707908129171172032550) (lf 11208302727)) (node (lf 91277957943850287122169894) (lf 8265096191712208519192) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513271052884082760) (lf 123157516910646) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 62129856946257) (lf 1130511270958104632) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9530605704) (lf 3506559) (lf 8781695128555888640080) (lf 9530605704)) (node (lf 93696104730988573316399126) (lf 954873077803057180) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 680011) (lf 123159664394326) (lf 680011) (lf 680011)) (node (lf 13798732086116386390070) (lf 7674476113383164837896) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 3825410071) (lf 1135014320024813612) (lf 3825410071) (lf 3825410071)) (node (lf 4094074925) (lf 117658348077086) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 85221546786828) (lf 1876163) (lf 1876163)) (node (lf 9445881521099197104318) (lf 9076734909961325903884) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 125906229502117) (lf 6420178589958019465240) (lf 125906229502117) (lf 125906229502117)) (node (lf 179227241021446) (lf 7822230230848925761582) (lf 179227241021446) (lf 179227241021446)) (node (lf 1908965) (lf 936833944711200790) (lf 1908965) (lf 1908965)) (node (lf 3375389) (lf 738672805482364950) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 8781695096670051434518) (lf 1335429)) (node (lf 15637880997) (lf 7084333434206809341976) (lf 15637880997) (lf 15637880997)) (node (lf 15638077641) (lf 131953073193006) (lf 15638077641) (lf 15638077641)) (node (lf 68726792233005) (lf 1062939682415673380) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10268778629) (lf 3375457) (lf 1153035862406725680) (lf 10268778629)) (node (lf 1466419) (lf 783720896249823260) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879316) (lf 117660629778496) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 111225898279994892218925104) (lf 1130534361507938372) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 46732801187861) (lf 107212987154460) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405158271937331224) (lf 1144030862041055260) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 8389402717) (lf 9372026976508780085344) (lf 8389402717) (lf 8389402717)) (node (lf 2023657) (lf 1044909887320358920) (lf 2023657) (lf 2023657))) (node (node (lf 1269907) (lf 1144021519950659638) (lf 1269907) (lf 1269907)) (node (lf 8523341871) (lf 7895990184446622285868) (lf 8523341871) (lf 8523341871)) (node (lf 7852564549) (lf 747682759824424974) (lf 7852564549) (lf 7852564549)) (node (lf 17249067201) (lf 8707691943194918322190) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2483134469) (lf 3309873) (lf 1071946878650023972) (lf 2483134469)) (node (lf 15772016811) (lf 100065759117336) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 9371810779537410097204) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 1130533259983028262) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 42334217674757) (lf 3285391) (lf 9076734934150581715000) (lf 42334217674757)) (node (lf 64325255864357) (lf 1008901980485435420) (lf 64325255864357) (lf 64325255864357)) (node (lf 7986667603) (lf 9372026958916594040896) (lf 7986667603) (lf 7986667603)) (node (lf 7986913395) (lf 1062977065811017832) (lf 7986913395) (lf 7986913395))) (node (node (lf 47830836387863) (lf 123158389325852) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622745) (lf 9297933719155262193694) (lf 12416622745) (lf 12416622745)) (node (lf 6510338135) (lf 828747552714588168) (lf 6510338135) (lf 6510338135)) (node (lf 2072827) (lf 8781587002582412951560) (lf 2072827) (lf 2072827))) (node (node (lf 4362330137) (lf 1144024269602144328) (lf 4362330137) (lf 4362330137)) (node (lf 8657575993) (lf 8855256905078282829868) (lf 8657575993) (lf 8657575993)) (node (lf 7986815079) (lf 1130493676355878932) (lf 7986815079) (lf 7986815079)) (node (lf 3187075) (lf 738671705970737172) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 9445669804630327558180) (lf 1006706695)) (node (lf 1062944631225090188) (lf 9371846792941266337816) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132676) (lf 9372080995515052818484) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735727) (lf 129752774836272) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671480971) (lf 3375485) (lf 9445669822222513602628) (lf 10671480971)) (node (lf 9002857885867424645268) (lf 1144014369366392860) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295834777) (lf 139651667968076) (lf 14295834777) (lf 14295834777)) (node (lf 139104664576181) (lf 1108015258960576620) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782210711) (lf 1144021518340046878) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056383) (lf 7896071241543333707806) (lf 2056383) (lf 2056383)) (node (lf 15101305041) (lf 1153006725885853704) (lf 15101305041) (lf 15101305041)) (node (lf 2089087) (lf 9445399575458545303564) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 819738698689249304) (lf 1351717) (lf 1351717)) (node (lf 11953940561512800755716) (lf 123156845821996) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1908841) (lf 1130538756333289492) (lf 1908841) (lf 1908841)) (node (lf 3178765) (lf 8560226080294565445652) (lf 3178765) (lf 3178765)))) (node (node (node (lf 747680011046158471) (lf 3375437) (lf 9445795906519405789222) (lf 747680011046158471)) (node (lf 131403384971407) (lf 9298167903037351002136) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432137) (lf 8265105215404137693238) (lf 14027432137) (lf 14027432137)) (node (lf 62129856913457) (lf 1062950674377408539) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13959807112) (lf 107212584484888) (lf 8781713142954398154832) (lf 13959807112)) (node (lf 135801968418967) (lf 13690830876) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810635) (lf 131956428636256) (lf 1810635) (lf 1810635)) (node (lf 16577880247) (lf 5534689829625983565832) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 900815593925050414) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107757) (lf 139648580960286) (lf 8389107757) (lf 8389107757)) (node (lf 1892547) (lf 1130511268005314572) (lf 1892547) (lf 1892547)) (node (lf 70927023841377) (lf 9076861010750892507148) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10846928735012479320070) (lf 86871619387416) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436416069) (lf 7084369475098456277038) (lf 5436416069) (lf 5436416069)) (node (lf 1908937) (lf 1071941933532561430) (lf 1908937) (lf 1908937)) (node (lf 3490077) (lf 8560027923010472411158) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3391789) (lf 9445795897723312766998) (lf 1335431)) (node (lf 127555698213028) (lf 9371729699350954491928) (lf 127555698213028) (lf 127555698213028)) (node (lf 1663051) (lf 8265105211006091182126) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 1153011674963247140) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1646729) (lf 3162467) (lf 1153049056546455600) (lf 1646729)) (node (lf 12282405043) (lf 918828887084204060) (lf 12282405043) (lf 12282405043)) (node (lf 14295916693) (lf 139650862661696) (lf 14295916693) (lf 14295916693)) (node (lf 141303419363561) (lf 1130538759554515012) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 83418980840616371656237060) (lf 107214061027356) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416639157) (lf 1144031961552699420) (lf 12416639157) (lf 12416639157)) (node (lf 6241820701) (lf 698134917183275016) (lf 6241820701) (lf 6241820701)) (node (lf 2105589) (lf 7231952413996934955016) (lf 2105589) (lf 2105589))) (node (node (lf 1302559) (lf 954870336271843392) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 7084360466799689891884) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 1130511268139532302) (lf 16443580645) (lf 16443580645)) (node (lf 17249050865) (lf 8707908115977032499214) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 7231952429390097743908) (lf 4630814725)) (node (lf 59926672416805) (lf 7527136356769936703512) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114897932) (lf 7822338320538517733428) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8855504637150434525356) (lf 1107976778201088038) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11610988683) (lf 3482023) (lf 9445777902016500924472) (lf 11610988683)) (node (lf 101716973740197) (lf 864790088797028380) (lf 101716973740197) (lf 101716973740197)) (node (lf 14967038103) (lf 116561655005256) (lf 14967038103) (lf 14967038103)) (node (lf 16577880243) (lf 1099005862830047336) (lf 16577880243) (lf 16577880243))) (node (node (lf 84023517546404981246148614) (lf 774708756708950046) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515673) (lf 7379508364282998194206) (lf 1515673) (lf 1515673)) (node (lf 6376054815) (lf 936833943771676680) (lf 6376054815) (lf 6376054815)) (node (lf 2072701) (lf 8707908112678497615880) (lf 2072701) (lf 2072701))) (node (node (lf 6509797401) (lf 1080976073842098252) (lf 6509797401) (lf 6509797401)) (node (lf 106115624304824) (lf 7896071249239915102252) (lf 106115624304824) (lf 106115624304824)) (node (lf 909415) (lf 1130504671472320532) (lf 909415) (lf 909415)) (node (lf 3293443) (lf 8707601874500905631764) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543626759) (lf 3522881) (lf 8781713118765142343716) (lf 1543626759)) (node (lf 1433647) (lf 9298077831044803428376) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 7896071254737473241142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9372026984762366017710) (lf 134150821412912) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11745353871) (lf 3473789) (lf 9076843027138708570180) (lf 11745353871)) (node (lf 65424767508531) (lf 954868679756480540) (lf 65424767508531) (lf 65424767508531)) (node (lf 1646745) (lf 9298239989218691383372) (lf 1646745) (lf 1646745)) (node (lf 16443547861) (lf 1130537662861443182) (lf 16443547861) (lf 16443547861))) (node (node (lf 7896026202252887867526) (lf 878307491996762156) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1400987) (lf 9371810767442782191646) (lf 1400987) (lf 1400987)) (node (lf 843877) (lf 698139315498287116) (lf 843877) (lf 843877)) (node (lf 115457138711704186634616894) (lf 828739301008605196) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 88255274414894044026257412) (lf 10200776728) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172896167502018) (lf 8265105209906579554348) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1621353597059760200) (lf 1130493676490096662) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3162383) (lf 8781695095570539806740) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1188989884648439812) (lf 3178833) (lf 1044936275599491120) (lf 1188989884648439812)) (node (lf 1071961176664260774) (lf 9372080980121890029592) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206729) (lf 9371954895824997842998) (lf 15101206729) (lf 15101206729)) (node (lf 70926084186217) (lf 1130534360702631992) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10134659219) (lf 878297595049787416) (lf 9076897076931306881104) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 1080976068271767580) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827019) (lf 139654083887216) (lf 1827019) (lf 1827019)) (node (lf 16577781975) (lf 8559955857719852957704) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893333) (lf 11678277678) (lf 10268893333) (lf 10268893333)) (node (lf 16980123837) (lf 8265105202209998159902) (lf 16980123837) (lf 16980123837)) (node (lf 1925283) (lf 1130531059214909452) (lf 1925283) (lf 1925283)) (node (lf 70927023611969) (lf 6051207674188580175886) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15503581351) (lf 9297870665461944008728) (lf 15503581351) (lf 15503581351)) (node (lf 5436416009) (lf 8855256906177794457646) (lf 5436416009) (lf 5436416009)) (node (lf 16040960235) (lf 1130538756467507222) (lf 16040960235) (lf 16040960235)) (node (lf 3211553) (lf 1071939182068629526) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 9445615753738217619478) (lf 90117)) (node (lf 12416508069) (lf 7084324427007554584600) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874249) (lf 9371810776238875213870) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234301610) (lf 828752501791981604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1122439) (lf 3359063) (lf 1062957271447273520) (lf 1122439)) (node (lf 62125695688749) (lf 918821190502694940) (lf 62125695688749) (lf 62125695688749)) (node (lf 16309199059) (lf 112163071557696) (lf 16309199059) (lf 16309199059)) (node (lf 70926084153425) (lf 936856485035114564) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 7748434236364146507923) (lf 10939990040) (lf 9445804950002544263272) (lf 7748434236364146507923)) (node (lf 1515577) (lf 15033171996) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 9298239993616737894484) (lf 1728667) (lf 1728667)) (node (lf 17249001717) (lf 8559964864919107715080) (lf 17249001717) (lf 17249001717))) (node (node (lf 12416393365) (lf 819754099167117364) (lf 12416393365) (lf 12416393365)) (node (lf 1564735) (lf 9371954882630858309662) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 1098963530625744908) (lf 7315726437) (lf 7315726437)) (node (lf 14167680482238421401664) (lf 7674584203072756809742) (lf 14167680482238421401664) (lf 14167680482238421401664)))) (node (node (node (lf 7158066364012550996100) (lf 3408175) (lf 8560036937906308562980) (lf 7158066364012550996100)) (node (lf 1400875) (lf 8264952076524132401176) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 8264961099116549947444) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 882796796832153638) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13624270987) (lf 3211625) (lf 7674728341350577111096) (lf 13624270987)) (node (lf 16308920467) (lf 1080958476085461020) (lf 16308920467) (lf 16308920467)) (node (lf 16443416773) (lf 8855401031261475225664) (lf 16443416773) (lf 16443416773)) (node (lf 141303419347153) (lf 1062963871671484496) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 954846693886673028) (lf 107215269134364) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1515703) (lf 1144046255204073500) (lf 1515703) (lf 1515703)) (node (lf 15101305037) (lf 698140414741495816) (lf 15101305037) (lf 15101305037)) (node (lf 2105577) (lf 8560172030501967134728) (lf 2105577) (lf 2105577))) (node (node (lf 855771350710796430) (lf 1144021520621748288) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 8264952087519248678956) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 1071941932995690510) (lf 15906676901) (lf 15906676901)) (node (lf 141304224555201) (lf 9076861011850404134926) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 8560172045895129923620) (lf 10000375941)) (node (lf 90673421238059478307651596) (lf 8855301930079440338968) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871693) (lf 138550545711156) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856929839) (lf 138001057775664) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 918828891447050372) (lf 3252619) (lf 9445804923614265196600) (lf 918828891447050372)) (node (lf 103915996881045) (lf 864791188308672540) (lf 103915996881045) (lf 103915996881045)) (node (lf 1843415) (lf 8265105225299742343240) (lf 1843415) (lf 1843415)) (node (lf 68727329169461) (lf 1153059508886437992) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171548823) (lf 918821190502735902) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548467) (lf 9297969747952281223198) (lf 1548467) (lf 1548467)) (node (lf 14967038111) (lf 1130533257969762312) (lf 14967038111) (lf 14967038111)) (node (lf 114852565098911132447113276) (lf 8781713103371979554824) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1297089473536049176) (lf 1135030264486920288) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 140750441906360) (lf 8265042159511796252716) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040927463) (lf 1044920335634071572) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 1062930883168043028) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3293509) (lf 9445561719338782097446) (lf 319495)) (node (lf 34637770711055) (lf 131951596797976) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192781) (lf 109963377180726) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 140746079297584) (lf 1974385) (lf 1974385))) (node (node (lf 14026924173) (lf 3408255) (lf 9445804930211334963268) (lf 14026924173)) (node (lf 65424633258023) (lf 1144019866924613660) (lf 65424633258023) (lf 65424633258023)) (node (lf 1007709) (lf 131955623329876) (lf 1007709) (lf 1007709)) (node (lf 2023543) (lf 1130538762775740532) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 13087637548) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575917) (lf 9298077834343338311710) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 1130493675819008012) (lf 1892581) (lf 1892581)) (node (lf 9445881521099734106334) (lf 8707745985290935238668) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15369412773) (lf 1134990677302804504) (lf 15369412773) (lf 15369412773)) (node (lf 5839069191) (lf 9372080991117006307372) (lf 5839069191) (lf 5839069191)) (node (lf 1908967) (lf 1130504671606538262) (lf 1908967) (lf 1908967)) (node (lf 3277079) (lf 9445804903823055896596) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 9076734915458884042774) (lf 1106053)) (node (lf 15637880999) (lf 8264916047727113371672) (lf 15637880999) (lf 15637880999)) (node (lf 15638012101) (lf 116559910174766) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930637) (lf 1130517866685792292) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10268778629) (lf 3359067) (lf 1062963868517138480) (lf 10268778629)) (node (lf 1369155862660497452) (lf 1080950779503951900) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 64327135043605) (lf 9298077853035035983936) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225898279995991999184944) (lf 1062957274601717828) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 29139004497941) (lf 1080971123154092056) (lf 9445804952201567518828) (lf 29139004497941)) (node (lf 35737953542169) (lf 1008922871206674460) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810525) (lf 9372026971011221946454) (lf 1810525) (lf 1810525)) (node (lf 17249001705) (lf 8560027915313891016712) (lf 17249001705) (lf 17249001705))) (node (node (lf 237595) (lf 900827140072210486) (lf 237595) (lf 237595)) (node (lf 4228309039) (lf 6715398563727063498796) (lf 4228309039) (lf 4228309039)) (node (lf 7852630117) (lf 1153006726154289164) (lf 7852630117) (lf 7852630117)) (node (lf 141304359002305) (lf 9445480641351349747726) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2483101701) (lf 3178801) (lf 936838887815643172) (lf 2483101701)) (node (lf 11611234443) (lf 7084369463003828371480) (lf 11611234443) (lf 11611234443)) (node (lf 59928551710733) (lf 8265006135112823734324) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057627309) (lf 1044926383417786406) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 42333143932939) (lf 3342697) (lf 8560226100085774745656) (lf 42333143932939)) (node (lf 31339638579221) (lf 11677319196) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 9298167925027583557696) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153054011731837136) (lf 1130537660848177232) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 954862087250813060) (lf 1597468) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12953526453) (lf 94568603549726) (lf 12953526453) (lf 12953526453)) (node (lf 16980353229) (lf 1130494775062216712) (lf 16980353229) (lf 16980353229)) (node (lf 1024123) (lf 9445615746041636225032) (lf 1024123) (lf 1024123))) (node (node (lf 2080612377) (lf 1008916280780783688) (lf 2080612377) (lf 2080612377)) (node (lf 8657575999) (lf 7084369473998944649260) (lf 8657575999) (lf 8657575999)) (node (lf 9003074085041038983332) (lf 698140415546802196) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141303419248833) (lf 8559964871516177481748) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 8781587017975575740452) (lf 13221666949)) (node (lf 130303739076749) (lf 109961363914776) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 9298167918430513791028) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192090799) (lf 138002668585008) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1215988393071165446) (lf 3449251) (lf 8781587035567761784900) (lf 1215988393071165446)) (node (lf 9002857885867424759956) (lf 963870381587218460) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1843413) (lf 123158993305676) (lf 1843413) (lf 1843413)) (node (lf 16980549875) (lf 1130537662727225452) (lf 16980549875) (lf 16980549875))) (node (node (lf 118209782145171) (lf 1008913529518686238) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564851) (lf 7379562407478526738462) (lf 1564851) (lf 1564851)) (node (lf 12987084341976450695248) (lf 1130537656016338952) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 9445872513900345000124) (lf 9003083039456151584776) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1368227) (lf 774702701744455704) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 9298077842039919706156) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1130534358286712852) (lf 16040911015) (lf 16040911015)) (node (lf 3260681) (lf 9445561709443177447444) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134610055) (lf 3227975) (lf 9076843010646034153510) (lf 10134610055)) (node (lf 91277957880799342247591950) (lf 8855392002071987912728) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1513271053890756684) (lf 131953610063926) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129856946225) (lf 1130517868027969592) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114358739894408) (lf 3539327) (lf 9003056057440805912656) (lf 114358739894408)) (node (lf 101717107957911) (lf 1008916274136809500) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608356753915930) (lf 131955757547606) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13798700558169410289718) (lf 8559919828922833928200) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 31337759301641) (lf 1144021519279570988) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094074909) (lf 123155906297886) (lf 4094074909) (lf 4094074909)) (node (lf 1876131) (lf 137998104920076) (lf 1876131) (lf 1876131)) (node (lf 9408965512754617893054) (lf 8707908114877520871436) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125905692565637) (lf 6641539518842936737816) (lf 125905692565637) (lf 125905692565637)) (node (lf 1468229559387750406) (lf 7896017207143898185774) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 16175145161) (lf 1044920335768289302) (lf 16175145161) (lf 16175145161)) (node (lf 3391773) (lf 6789140491931134230550) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 9076843001849941131286) (lf 1597573)) (node (lf 15637717129) (lf 7527055291976643887128) (lf 15637717129) (lf 15637717129)) (node (lf 14027399305) (lf 138550143057966) (lf 14027399305) (lf 14027399305)) (node (lf 110016382146554406048989228) (lf 1130533259848810532) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13490004101) (lf 3408225) (lf 1062977062656868400) (lf 13490004101)) (node (lf 3691421747) (lf 810742494416699420) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726246480931749908) (lf 123158187999296) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107241) (lf 1098986071620747332) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 83418980840616371656237074) (lf 94568939094044) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1405158271937314840) (lf 1008923970718318620) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 6510321693) (lf 9372081019704308629600) (lf 6510321693) (lf 6510321693)) (node (lf 16577798329) (lf 1062924286098276360) (lf 16577798329) (lf 16577798329))) (node (node (lf 1269899) (lf 900827140743299136) (lf 1269899) (lf 1269899)) (node (lf 8523341855) (lf 8264925065921484406828) (lf 8523341855) (lf 8523341855)) (node (lf 7852564517) (lf 1130494775464869902) (lf 7852564517) (lf 7852564517)) (node (lf 141304358904033) (lf 8560172033800502018062) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 1098968476816900132) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 8264961083723387158552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 109963242962996) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 1071947981182058534) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 42334217805837) (lf 3375473) (lf 9445669815625443835960) (lf 42334217805837)) (node (lf 64325255864341) (lf 1080959575597105180) (lf 64325255864341) (lf 64325255864341)) (node (lf 7986667543) (lf 9372081002112122585152) (lf 7986667543) (lf 7986667543)) (node (lf 16577896691) (lf 1130533264412213352) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447000599) (lf 131954482479132) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526425) (lf 9371720695450234617886) (lf 12953526425) (lf 12953526425)) (node (lf 8523620447) (lf 1130504670667014152) (lf 8523620447) (lf 8523620447)) (node (lf 2089211) (lf 9002947931467330224136) (lf 2089211) (lf 2089211))) (node (node (lf 6509813785) (lf 13691543628) (lf 6509813785) (lf 6509813785)) (node (lf 8657575985) (lf 7527136367765052981292) (lf 8657575985) (lf 8657575985)) (node (lf 860263) (lf 1130494775867523092) (lf 860263) (lf 860263)) (node (lf 3195139) (lf 7231862348601457147924) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543577607) (lf 3408193) (lf 8707908128071660404772) (lf 1543577607)) (node (lf 1062952877763674252) (lf 112160387203096) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8117504253868195217548) (lf 7527136373262611120182) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773485231) (lf 138004547862576) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11745222795) (lf 3391869) (lf 8707908145663846449220) (lf 11745222795)) (node (lf 1499191) (lf 900825483422728220) (lf 1499191) (lf 1499191)) (node (lf 1745049) (lf 8855446073854818779212) (lf 1745049) (lf 1745049)) (node (lf 16980549861) (lf 1130538762238869612) (lf 16980549861) (lf 16980549861))) (node (node (lf 6715326495144419672198) (lf 783720904101576748) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466539) (lf 8265006123018195828766) (lf 1466539) (lf 1466539)) (node (lf 17248821469) (lf 1153059502443986952) (lf 17248821469) (lf 17248821469)) (node (lf 70927023792239) (lf 738667307924226060) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 10773132750418740527108) (lf 864774695634042904) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11953940565910847266820) (lf 131952938975276) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 13282160193960349040712) (lf 1153002877058244628) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3195149) (lf 8707800032884510294036) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122313) (lf 3457357) (lf 9445804913718660546598) (lf 1122313)) (node (lf 131404458746023) (lf 9371954879332323426328) (lf 131404458746023) (lf 131404458746023)) (node (lf 132506252353741) (lf 9298122883533751631926) (lf 132506252353741) (lf 132506252353741)) (node (lf 70926084202577) (lf 1062950677531951160) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 13959790728) (lf 878288798956634136) (lf 9076861048134287851600) (lf 13959790728)) (node (lf 105015642742935) (lf 954875276826345500) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056413) (lf 138553498501216) (lf 2056413) (lf 2056413)) (node (lf 17114783975) (lf 6789068426640514777096) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410057) (lf 900827139535339566) (lf 3825410057) (lf 3825410057)) (node (lf 8389107741) (lf 8265096195010743402526) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 936833944040112140) (lf 1892515) (lf 1892515)) (node (lf 70927023841345) (lf 9445795892225754628108) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10847144907794593103878) (lf 7895918115857467949080) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047028805) (lf 100067235512366) (lf 7047028805) (lf 7047028805)) (node (lf 1925227) (lf 1130534358420930582) (lf 1925227) (lf 1925227)) (node (lf 3522845) (lf 8707601875600417259542) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597575) (lf 3457325) (lf 747687701318516772) (lf 1597575)) (node (lf 127554490237064) (lf 7084360455804573614104) (lf 127554490237064) (lf 127554490237064)) (node (lf 7181279307) (lf 9298167915131978907694) (lf 7181279307) (lf 7181279307)) (node (lf 139104127639757) (lf 1153059504323035172) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1006739467) (lf 3195235) (lf 1071986461069115440) (lf 1006739467)) (node (lf 12148170899) (lf 11543085084) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 7896161332227578953792) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192074449) (lf 1153029267149291588) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 99516071190675) (lf 98966985670684) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526455) (lf 1080987063388209180) (lf 12953526455) (lf 12953526455)) (node (lf 8389369933) (lf 698136016694919176) (lf 8389369933) (lf 8389369933)) (node (lf 17248985273) (lf 7674674271766769500168) (lf 17248985273) (lf 17248985273))) (node (node (lf 2080563215) (lf 963877535526600768) (lf 2080563215) (lf 2080563215)) (node (lf 17114341567) (lf 7379508371979579588652) (lf 17114341567) (lf 17114341567)) (node (lf 15638241477) (lf 1130517865209397262) (lf 15638241477) (lf 15638241477)) (node (lf 17249050849) (lf 8781695092272004923406) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9463472261) (lf 3178809) (lf 7674674287159932289060) (lf 9463472261)) (node (lf 59926672416781) (lf 105563317338136) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082885) (lf 9371864822732938641460) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007368015970476) (lf 1130538757541249062) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13758472331) (lf 3195253) (lf 8781713129760258621496) (lf 13758472331)) (node (lf 99517816152213) (lf 918833285130780700) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577650839) (lf 117661166649416) (lf 16577650839) (lf 16577650839)) (node (lf 9224480056519836713138) (lf 1130537662458789992) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84023517546408279848181766) (lf 878296495940796446) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 516139) (lf 98966650126366) (lf 516139) (lf 516139)) (node (lf 8523603999) (lf 1130517864806744072) (lf 8523603999) (lf 8523603999)) (node (lf 70926889558125) (lf 8781695088973470040072) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6510092317) (lf 1135019269370642508) (lf 6510092317) (lf 6510092317)) (node (lf 1153027620231151800) (lf 8265006130714777223212) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927719) (lf 882790749048438804) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 9002758786880050085908) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 9076861023945032040484) (lf 2617368583)) (node (lf 26941189316623) (lf 9371864807339775852568) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 8265006136212335362102) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080995317913796782) (lf 138005084799024) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 96217938911371) (lf 3506557) (lf 9445777908613570691140) (lf 96217938911371)) (node (lf 31339772698647) (lf 963875879145439260) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008923978503880856) (lf 9372026965513663807564) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16443547829) (lf 1108016360619688046) (lf 16443547829) (lf 16443547829))) (node (node (lf 7896026205551489900678) (lf 900827139401121836) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056363) (lf 109961766567966) (lf 2056363) (lf 2056363)) (node (lf 942181) (lf 1130484879725854732) (lf 942181) (lf 942181)) (node (lf 115457138711704186097745982) (lf 1044912086343614476) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 12148121765) (lf 954846689523630104) (lf 12148121765) (lf 12148121765)) (node (lf 7822338331541218279556) (lf 8855446056262632734764) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1621357445551800392) (lf 747682760361295894) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3211535) (lf 9076843000750429503508) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205143286557491204) (lf 3244369) (lf 1062950674377408560) (lf 9740205143286557491204)) (node (lf 1071952929991475342) (lf 774706000279355420) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16174948553) (lf 109964048269376) (lf 16174948553) (lf 16174948553)) (node (lf 62129722695761) (lf 1130537659237564472) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 864780748853870616) (lf 8781713156148537688168) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1135019264605519900) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056415) (lf 139654889193596) (lf 2056415) (lf 2056415)) (node (lf 16577781943) (lf 8707529810309797806088) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462601) (lf 13087653934) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058221) (lf 8855401012569777553438) (lf 12685058221) (lf 12685058221)) (node (lf 1990851) (lf 1062934733606715404) (lf 1990851) (lf 1990851)) (node (lf 70926889525345) (lf 6125057700878335901710) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 12282290311) (lf 9371657641756916432920) (lf 12282290311) (lf 12282290311)) (node (lf 7047028745) (lf 9371765740242601426990) (lf 7047028745) (lf 7047028745)) (node (lf 15906726091) (lf 1153059503383511062) (lf 15906726091) (lf 15906726091)) (node (lf 3244321) (lf 7674674279463350894614) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 8560226081394077073430) (lf 155653)) (node (lf 11208532105) (lf 7527046284777389129752) (lf 11208532105) (lf 11208532105)) (node (lf 14027399365) (lf 109962840309806) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 1130504672546062372) (lf 1941613) (lf 1941613))) (node (node (lf 13490004103) (lf 3408215) (lf 1071964470836232240) (lf 13490004103)) (node (lf 62126769446959) (lf 10603446300) (lf 62126769446959) (lf 62126769446959)) (node (lf 16309215443) (lf 7822338327135587500096) (lf 16309215443) (lf 16309215443)) (node (lf 70926084153393) (lf 1130517868833275972) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1220629) (lf 13087473688) (lf 9076897090125446414440) (lf 1220629)) (node (lf 35737953558581) (lf 16107044892) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056395) (lf 8855446079352376918102) (lf 2056395) (lf 2056395)) (node (lf 16577896681) (lf 8707538817509052563464) (lf 16577896681) (lf 16577896681))) (node (node (lf 12416393353) (lf 900818892459933748) (lf 12416393353) (lf 12416393353)) (node (lf 4362592311) (lf 9298239963929923944478) (lf 4362592311) (lf 4362592311)) (node (lf 7852597349) (lf 1130537656284774412) (lf 7852597349) (lf 7852597349)) (node (lf 17249067261) (lf 8560027918612425900046) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1089541) (lf 3440943) (lf 9002758795676143108132) (lf 1089541)) (node (lf 3154485291) (lf 8855247886883911794712) (lf 3154485291) (lf 3154485291)) (node (lf 44535388921925) (lf 105565196386356) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057823917) (lf 1130511269750145062) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624500363) (lf 3228009) (lf 8560172056890246201400) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 1135001672419213340) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295802005) (lf 9298122889031309770816) (lf 14295802005) (lf 14295802005)) (node (lf 141303419314385) (lf 1130533262801600592) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 954862087250813074) (lf 109964249595932) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12416639129) (lf 1144052852273938460) (lf 12416639129) (lf 12416639129)) (node (lf 16980386013) (lf 1130485978969063432) (lf 16980386013) (lf 16980386013)) (node (lf 2105529) (lf 8707745983091911983112) (lf 2105529) (lf 2105529))) (node (node (lf 999886538786652302) (lf 918844288233209928) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325167) (lf 8855247897879028072492) (lf 17114325167) (lf 17114325167)) (node (lf 16443547845) (lf 1130534357884059662) (lf 16443547845) (lf 16443547845)) (node (lf 17248952545) (lf 9445795893325266255886) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 8707745998485074772004) (lf 11074117765)) (node (lf 90673421238057828838834188) (lf 9298023787849274884120) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301381) (lf 139650057355316) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856897071) (lf 107762541953072) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1171471) (lf 3277175) (lf 9445840952411284226104) (lf 1171471)) (node (lf 134702322458773) (lf 900819985864507420) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101255833) (lf 9298167929425630068808) (lf 15101255833) (lf 15101255833)) (node (lf 13724936101522781798484) (lf 1071986464089030764) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 118209782161559) (lf 918841536971112478) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548459) (lf 7084369466302363254814) (lf 1548459) (lf 1548459)) (node (lf 17114587295) (lf 1071941932593037320) (lf 17114587295) (lf 17114587295)) (node (lf 141304224719085) (lf 9003074032256896827400) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 303139) (lf 1135039060579942512) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 112161729380396) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 1130531059751780372) (lf 16577798375) (lf 16577798375)) (node (lf 3178761) (lf 1071938082557001748) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 8707745999584586399782) (lf 9597689991)) (node (lf 61026049777679) (lf 138548666662936) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192777) (lf 7896107283534492270646) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 140754333728816) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14026924169) (lf 3441023) (lf 9445840959008353992772) (lf 14026924169)) (node (lf 65424633159703) (lf 918844280247222300) (lf 65424633159703) (lf 65424633159703)) (node (lf 778315) (lf 138552693194836) (lf 778315) (lf 778315)) (node (lf 65428660084791) (lf 1153059509691744372) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 31337759301653) (lf 1008913530458210348) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575901) (lf 9371864810638310735902) (lf 4362575901) (lf 4362575901)) (node (lf 1925349) (lf 747682759690207244) (lf 1925349) (lf 1925349)) (node (lf 9445881521099734106302) (lf 8560226075896518934540) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15369281669) (lf 1143997876691763224) (lf 15369281669) (lf 15369281669)) (node (lf 179227241136200) (lf 7084360467899201519662) (lf 179227241136200) (lf 179227241136200)) (node (lf 16175145189) (lf 882790749182656534) (lf 16175145189) (lf 16175145189)) (node (lf 3293463) (lf 9076897043945958047764) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 9445669796933746163734) (lf 1138821)) (node (lf 15637733513) (lf 8855211858086892765208) (lf 15637733513) (lf 15637733513)) (node (lf 13490495625) (lf 117659421818926) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930605) (lf 1044925283906158628) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1122437) (lf 3391835) (lf 1071971067906097200) (lf 1122437)) (node (lf 1369155863667154990) (lf 1134993975837704220) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 12544308438262509879364) (lf 9371864829330008408128) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 111225898279995991998988336) (lf 1130533261996294212) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 46731190542357) (lf 1135014318682636312) (lf 9076897092324469669996) (lf 46731190542357)) (node (lf 1405158271937331252) (lf 1080980466318344220) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 6510321749) (lf 9372081014206750490710) (lf 6510321749) (lf 6510321749)) (node (lf 2105591) (lf 882780298319101960) (lf 2105591) (lf 2105591))) (node (node (lf 253979) (lf 1080971125167358006) (lf 253979) (lf 253979)) (node (lf 4228309023) (lf 7527055302971760164908) (lf 4228309023) (lf 4228309023)) (node (lf 7315693637) (lf 1153059502712422412) (lf 7315693637) (lf 7315693637)) (node (lf 17249067249) (lf 1044913185855242254) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 4630585349) (lf 3211569) (lf 1044925280483147812) (lf 4630585349)) (node (lf 15772000427) (lf 7379517368183718068248) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 8855301945472603127860) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 1130531060959739942) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42334217674763) (lf 3359083) (lf 8707800052675719594040) (lf 42334217674763)) (node (lf 29140480991253) (lf 954858784151683100) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 9371954901322555981888) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011731804368) (lf 1130538760359821392) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1237015) (lf 116561319460892) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 8264916051025648255006) (lf 12416622745) (lf 12416622745)) (node (lf 1135030266232471756) (lf 85221278351368) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1040507) (lf 8560226073697495678984) (lf 1040507) (lf 1040507))) (node (node (lf 4362330141) (lf 1080973874818842696) (lf 4362330141) (lf 4362330141)) (node (lf 4362543153) (lf 7896026213243641315372) (lf 4362543153) (lf 4362543153)) (node (lf 1892455) (lf 1130485979774369812) (lf 1892455) (lf 1892455)) (node (lf 9482770506746634698944) (lf 8707538824106122330132) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 9002947946860493013028) (lf 13221798021)) (node (lf 846771849111306380) (lf 7822320290746845429784) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629957) (lf 9371954894725486215220) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203907735783) (lf 127553751547952) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1215997189164187654) (lf 3187075) (lf 9002947964452679057476) (lf 1215997189164187654)) (node (lf 9002839869819446395028) (lf 1008906378532012060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101239449) (lf 131955086458956) (lf 15101239449) (lf 15101239449)) (node (lf 16443662549) (lf 1108015258624950299) (lf 16443662549) (lf 16443662549))) (node (node (lf 100615985488007) (lf 1080971123556745246) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564843) (lf 7527136360068471586846) (lf 1564843) (lf 1564843)) (node (lf 15101321425) (lf 1107970729612066824) (lf 15101321425) (lf 15101321425)) (node (lf 9445872513899808129212) (lf 9445804897225986129928) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1400995) (lf 783709901133414424) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 116559775957036) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 1098963531162615828) (lf 16577781927) (lf 16577781927)) (node (lf 3293449) (lf 7674728321559367811092) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 8781713119864653971494) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 9371900836136794882072) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513271053890756680) (lf 138550679928886) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 70926084202601) (lf 1044936279022436408) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 114358739894408) (lf 3342721) (lf 9076843033735778336848) (lf 114358739894408)) (node (lf 105015777091735) (lf 1135017065582231580) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827037) (lf 138552827412566) (lf 1827037) (lf 1827037)) (node (lf 17114783987) (lf 7231763262812585050120) (lf 17114783987) (lf 17114783987))) (node (node (lf 1677893641) (lf 864786796906020910) (lf 1677893641) (lf 1677893641)) (node (lf 8389107765) (lf 131951999451166) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 828747552983023628) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 9445777877827245113356) (lf 2105473) (lf 2105473))) (node (node (lf 8412526040113556504708) (lf 7084261376612771282968) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 179227241136134) (lf 8264952088618760306734) (lf 179227241136134) (lf 179227241136134)) (node (lf 1974505) (lf 1130531059885998102) (lf 1974505) (lf 1974505)) (node (lf 3440925) (lf 7231862349700968775702) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 9445777883324803252246) (lf 1138823)) (node (lf 15637880969) (lf 95667712540696) (lf 15637880969) (lf 15637880969)) (node (lf 15638012041) (lf 139649654702126) (lf 15638012041) (lf 15638012041)) (node (lf 139104396091627) (lf 1071946881670430756) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1253513) (lf 3490145) (lf 1071984262045827120) (lf 1253513)) (node (lf 3691405331) (lf 819749693805658140) (lf 3691405331) (lf 3691405331)) (node (lf 14295916741) (lf 131954281152576) (lf 14295916741) (lf 14295916741)) (node (lf 141303419363565) (lf 1130537660042870852) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 83418980840614172431630340) (lf 107213926793244) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115288719541) (lf 1080981565829988380) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820749) (lf 9372081028500401651824) (lf 6241820749) (lf 6241820749)) (node (lf 2023609) (lf 1071931485487235080) (lf 2023609) (lf 2023609))) (node (node (lf 1946329101) (lf 12886237248) (lf 1946329101) (lf 1946329101)) (node (lf 12953575607) (lf 8855220876281263800364) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 85221681004558) (lf 6778560549) (lf 6778560549)) (node (lf 141304358904001) (lf 8707745986390446866446) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 2483200005) (lf 3506485) (lf 1107975676205858852) (lf 2483200005)) (node (lf 1417261) (lf 8855256894083166552088) (lf 1417261) (lf 1417261)) (node (lf 100344827885064449117683724) (lf 7896107282434980642868) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298240007368016167116) (lf 1130534359494672422) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9887652997285959254020) (lf 3408241) (lf 8707908139066776682552) (lf 9887652997285959254020)) (node (lf 64324987297813) (lf 1135002771930857500) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248672278) (lf 112163608428616) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443662547) (lf 1071984265065775208) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447049751) (lf 138551552344092) (lf 47832447049751) (lf 47832447049751)) (node (lf 1581241) (lf 95668115193886) (lf 1581241) (lf 1581241)) (node (lf 6510338079) (lf 882790748243132424) (lf 6510338079) (lf 6510338079)) (node (lf 2056435) (lf 9076734907762302648328) (lf 2056435) (lf 2056435))) (node (node (lf 6510092319) (lf 13691805772) (lf 6510092319) (lf 6510092319)) (node (lf 96718788228421268288241712) (lf 105564659515436) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047274535) (lf 85222083657748) (lf 7047274535) (lf 7047274535)) (node (lf 3219847) (lf 7674584206371291693076) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 9003056033251550101540) (lf 2617319431)) (node (lf 8707709974640019669132) (lf 7822338305145354944536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 105565330604086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773452463) (lf 130852286480432) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671480967) (lf 3416479) (lf 8781695121958818873412) (lf 10671480967)) (node (lf 31339772796967) (lf 918839882200645660) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843401) (lf 9298167931624653324364) (lf 1843401) (lf 1843401)) (node (lf 16980549845) (lf 1153051255569743899) (lf 16980549845) (lf 16980549845))) (node (node (lf 7895918115861830975622) (lf 878297596391964716) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466523) (lf 8855301933377975222302) (lf 1466523) (lf 1466523)) (node (lf 17248821457) (lf 698136016963354636) (lf 17248821457) (lf 17248821457)) (node (lf 115457138711704186634747998) (lf 6789140486433576091660) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10773348923200854310916) (lf 900803493189877784) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953940565911115702276) (lf 138550008840236) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1621357445551800420) (lf 1153059503249293332) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3244301) (lf 9076734914359372414996) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133852209157) (lf 3490125) (lf 882806686598234160) (lf 40133852209157)) (node (lf 131403384938639) (lf 9298239960631389061144) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206733) (lf 8855446061760190873654) (lf 15101206733) (lf 15101206733)) (node (lf 70926084202545) (lf 1062950675384467512) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1204243) (lf 774708756306296856) (lf 9445795929609149972560) (lf 1204243)) (node (lf 135801968320663) (lf 963882476215304220) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810587) (lf 139653010145376) (lf 1810587) (lf 1810587)) (node (lf 17114783959) (lf 7231790284410349322248) (lf 17114783959) (lf 17114783959))) (node (node (lf 84122774184073) (lf 918829992434565166) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 8855392005370522796062) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 1130517865075179532) (lf 1990891) (lf 1990891)) (node (lf 70927023743073) (lf 9445804899425009385484) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 10847144912192639614982) (lf 8264852997332330070040) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4899512329) (lf 7896026214343152943150) (lf 4899512329) (lf 4899512329)) (node (lf 7449976939) (lf 1130537656955863062) (lf 7449976939) (lf 7449976939)) (node (lf 3359007) (lf 936831191234248726) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204363) (lf 3506477) (lf 6789149506826970382372) (lf 1204363)) (node (lf 1044936279761125512) (lf 7379508360984463310872) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15772262603) (lf 9371954891426951331886) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 91269867372582) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9597722763) (lf 3309923) (lf 1108015258624950320) (lf 9597722763)) (node (lf 16308936883) (lf 954857684640038940) (lf 16308936883) (lf 16308936883)) (node (lf 14832804037) (lf 8265096213702441074752) (lf 14832804037) (lf 14832804037)) (node (lf 141303419363537) (lf 1153059506470518852) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 117108257235091) (lf 107214463729692) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288719513) (lf 1135030259721961500) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241755165) (lf 1130481580922486792) (lf 6241755165) (lf 6241755165)) (node (lf 2007273) (lf 8560117987306438590472) (lf 2007273) (lf 2007273))) (node (node (lf 86441664369572064459407374) (lf 1008911880586788928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292335) (lf 7527082324569524437036) (lf 12819292335) (lf 12819292335)) (node (lf 15638241445) (lf 1044920335231418382) (lf 15638241445) (lf 15638241445)) (node (lf 17249050817) (lf 9076842997451894620174) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000343173) (lf 3211577) (lf 8560118002699601379364) (lf 10000343173)) (node (lf 59926403915789) (lf 7822284261949826400280) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 117659824472116) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298226494919463764140) (lf 1153059504457252902) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11610988677) (lf 3342709) (lf 9076861034940148318264) (lf 11610988677)) (node (lf 103916265447589) (lf 12080021532) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553951382) (lf 123158724870216) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007157) (lf 1108013062084804712) (lf 2007157) (lf 2007157))) (node (node (lf 87421443301523) (lf 878297595452440606) (lf 87421443301523) (lf 87421443301523)) (node (lf 417835) (lf 7896017198347805163550) (lf 417835) (lf 417835)) (node (lf 17114603743) (lf 1044920334828765192) (lf 17114603743) (lf 17114603743)) (node (lf 114852675792889672658419804) (lf 9003056017858387312648) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6510092313) (lf 15033983072) (lf 6510092313) (lf 6510092313)) (node (lf 1153027620231151800) (lf 8855301941074556616748) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 974951) (lf 1130511268542185492) (lf 974951) (lf 974951)) (node (lf 3449251) (lf 828743699055116308) (lf 3449251) (lf 3449251)))) (node (node (node (lf 122887) (lf 3178821) (lf 9445795905419894161444) (lf 122887)) (node (lf 61026184060967) (lf 116558433779736) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712209) (lf 8855301946572114755638) (lf 1712209) (lf 1712209)) (node (lf 1144046262788374702) (lf 135250333057072) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 96217938911367) (lf 3539325) (lf 8781713136357328388164) (lf 96217938911367)) (node (lf 65424767508519) (lf 1008911876090232860) (lf 65424767508519) (lf 65424767508519)) (node (lf 778333) (lf 9372081008709192351820) (lf 778333) (lf 778333)) (node (lf 139104664461493) (lf 1130538762373087342) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7896026205551422750854) (lf 918828892922937388) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9224227824150015983770) (lf 7896107270340352737310) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 827427) (lf 698140415009931276) (lf 827427) (lf 827427)) (node (lf 115457101795695841518534718) (lf 1107962482066325516) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11611185285) (lf 963853888912588824) (lf 11611185285) (lf 11611185285)) (node (lf 8412634141899923931268) (lf 9298167914032467279916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1621357445551784008) (lf 1130494776001740822) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3244303) (lf 9445777882225291624468) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1188989885655097350) (lf 3391829) (lf 1071957873766367280) (lf 1188989885655097350)) (node (lf 1071961176664260750) (lf 783713199668314140) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16175079633) (lf 7896107289032050409536) (lf 16175079633) (lf 16175079633)) (node (lf 62129722695729) (lf 1130538758749208632) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161191059) (lf 878307490654584856) (lf 9003074085033454960744) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 1144026463994478620) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826971) (lf 8855446078252865290324) (lf 1826971) (lf 1826971)) (node (lf 16577650871) (lf 6789077433839769534472) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893321) (lf 1008913530592428078) (lf 10268893321) (lf 10268893321)) (node (lf 16980091061) (lf 9371909846634584522782) (lf 16980091061) (lf 16980091061)) (node (lf 1990819) (lf 1130533258238197772) (lf 1990819) (lf 1990819)) (node (lf 70926889525313) (lf 738668407435853838) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 15503646887) (lf 6420241640352802766872) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874309) (lf 7527136368864564609070) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 747687708499165220) (lf 15906726059) (lf 15906726059)) (node (lf 3326241) (lf 7674728322658879438870) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 286725) (lf 3309861) (lf 8707800033984021921814) (lf 286725)) (node (lf 15637733541) (lf 94568200896536) (lf 15637733541) (lf 15637733541)) (node (lf 128107132035269) (lf 7896125293534955274286) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722712141) (lf 882795697320525860) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10268778631) (lf 3424599) (lf 1153029265336860720) (lf 10268778631)) (node (lf 62126769446957) (lf 963857187447488540) (lf 62126769446957) (lf 62126769446957)) (node (lf 8929188018558074372242) (lf 7896125303430559924288) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129454063665) (lf 1044942876092203076) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 15944596496403) (lf 1008895936929988632) (lf 9445840978799563292776) (lf 15944596496403)) (node (lf 31339772813337) (lf 16912449564) (lf 31339772813337) (lf 31339772813337)) (node (lf 1663131) (lf 9298167937122211463254) (lf 1663131) (lf 1663131)) (node (lf 2023669) (lf 738665108900970504) (lf 2023669) (lf 2023669))) (node (node (lf 828746454143238280) (lf 12080930868) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592303) (lf 9372026940224896368670) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 1107970729880502284) (lf 7047258181) (lf 7047258181)) (node (lf 141304359002353) (lf 9002749776382260445198) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 872488965) (lf 3457327) (lf 828752495148138532) (lf 872488965)) (node (lf 7181033515) (lf 9297969744653746339864) (lf 7181033515) (lf 7181033515)) (node (lf 59928820162635) (lf 7822284277342989189172) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091597) (lf 936839992360697894) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7453250302387237781643) (lf 3260777) (lf 8707746009480191049784) (lf 7453250302387237781643)) (node (lf 1482805) (lf 1144008871808172060) (lf 1482805) (lf 1482805)) (node (lf 16443416725) (lf 9371909865326282195008) (lf 16443416725) (lf 16443416725)) (node (lf 1153054011731837160) (lf 1071971070926241872) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7822230218758660702340) (lf 112163272884252) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526453) (lf 7084324430306089467934) (lf 12953526453) (lf 12953526453)) (node (lf 14832804045) (lf 738675560167014408) (lf 14832804045) (lf 14832804045)) (node (lf 1908921) (lf 8781532959386884407304) (lf 1908921) (lf 1908921))) (node (node (lf 999903581552459926) (lf 13423108168) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325151) (lf 9297969755648862617644) (lf 17114325151) (lf 17114325151)) (node (lf 16443547813) (lf 1130538755930636302) (lf 16443547813) (lf 16443547813)) (node (lf 17248952513) (lf 9445804900524521013262) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221601413) (lf 3440955) (lf 8560226089090658467876) (lf 13221601413)) (node (lf 130303739125925) (lf 9371810764144247308312) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323589) (lf 9371900851529957670964) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574767) (lf 138001863180336) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 25840603750407) (lf 3309943) (lf 8560226106682844512324) (lf 25840603750407)) (node (lf 6936804533563976614036) (lf 918834384642424860) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761481) (lf 116561923440716) (lf 1761481) (lf 1761481)) (node (lf 13724936101522781798452) (lf 1130534364192292972) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 100615985488019) (lf 13087522846) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548443) (lf 7379517371482252951582) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 1130534357481406472) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 9076861008551869251592) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 319523) (lf 1144052856904466556) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 7822338316140471222316) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 1062934734143586324) (lf 15638257831) (lf 15638257831)) (node (lf 3211529) (lf 1107966880112836628) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 9076734924254977064998) (lf 10134560903)) (node (lf 91276186993368266130636814) (lf 139648178307096) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1513262256791060552) (lf 116560447045686) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 70926084202605) (lf 882806692436803640) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14026907785) (lf 3473791) (lf 8707908152260916215888) (lf 14026907785)) (node (lf 93696104730989123407855638) (lf 13422362652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778267) (lf 139652204838996) (lf 778267) (lf 778267)) (node (lf 69826975031351) (lf 1153059509825962102) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1677910025) (lf 1080971124496269356) (lf 1677910025) (lf 1677910025)) (node (lf 8389140541) (lf 116558836432926) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 1130494775330652172) (lf 1990885) (lf 1990885)) (node (lf 9445881521099733975230) (lf 8707800028486463782924) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99517413499013) (lf 6346391613663047041048) (lf 99517413499013) (lf 99517413499013)) (node (lf 179226167279622) (lf 98967723868206) (lf 179226167279622) (lf 179226167279622)) (node (lf 16175145189) (lf 1130511268676403222) (lf 16175145189) (lf 16175145189)) (node (lf 3326231) (lf 6125057705276382412822) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 8707908120375079010326) (lf 1204357)) (node (lf 12416491657) (lf 9371720692151699734552) (lf 12416491657) (lf 12416491657)) (node (lf 128106595131529) (lf 123156980039726) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 1130531060825522212) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13490004101) (lf 3318163) (lf 1107999865461932080) (lf 13490004101)) (node (lf 1369155863667154988) (lf 1144001175226662940) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 12544200348022960848916) (lf 116561118134336) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 111225898279995991730552880) (lf 1071964473856475204) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 46732801155093) (lf 1144021517937393688) (lf 9445840980998586548332) (lf 46732801155093)) (node (lf 1405154423445291032) (lf 1135023662652096540) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510321741) (lf 9298240000213807661152) (lf 6510321741) (lf 6510321741)) (node (lf 17249001657) (lf 936823494652854280) (lf 17249001657) (lf 17249001657))) (node (node (lf 1302683) (lf 1135014320695902262) (lf 1302683) (lf 1302683)) (node (lf 8523341879) (lf 95669054717996) (lf 8523341879) (lf 8523341879)) (node (lf 7315693605) (lf 738675560569667598) (lf 7315693605) (lf 7315693605)) (node (lf 17249067233) (lf 1152999578522746894) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1409392645) (lf 3244337) (lf 1062939679261065252) (lf 1409392645)) (node (lf 11745452171) (lf 7527091320773662916632) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 9298023803242437673012) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 1062940781927301158) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 42333143932933) (lf 3195245) (lf 8781587028970692018232) (lf 42333143932933)) (node (lf 31339638464533) (lf 963865983540641820) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 9298239982621621616704) (lf 1761367) (lf 1761367)) (node (lf 1153054011597586640) (lf 1153059507275825232) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 30238650343447) (lf 123156241842204) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515701) (lf 8855211861385427648542) (lf 1515701) (lf 1515701)) (node (lf 1826911) (lf 137997836484616) (lf 1826911) (lf 1826911)) (node (lf 1007723) (lf 8707800026287440527368) (lf 1007723) (lf 1007723))) (node (node (lf 6509813789) (lf 1135017070347386952) (lf 6509813789) (lf 6509813789)) (node (lf 70922862534705) (lf 8264961094718503436332) (lf 70922862534705) (lf 70922862534705)) (node (lf 7449944167) (lf 738675560972320788) (lf 7449944167) (lf 7449944167)) (node (lf 3162371) (lf 6125057704176870785044) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3350935) (lf 9076734923155465437220) (lf 1105927)) (node (lf 1062952877763674276) (lf 8265042148516679974936) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886822541) (lf 9372026952319524274228) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192058031) (lf 138004279394352) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1215997190170861574) (lf 3219847) (lf 9076734940747651481668) (lf 1215997190170861574)) (node (lf 9002857884217955877012) (lf 1135007169977434140) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1745097) (lf 138552156323916) (lf 1745097) (lf 1745097)) (node (lf 16443662517) (lf 1108015261108060268) (lf 16443662517) (lf 16443662517))) (node (node (lf 118208171532423) (lf 1135014319085289502) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564827) (lf 105563719991326) (lf 1564827) (lf 1564827)) (node (lf 17248821471) (lf 1130538755527983112) (lf 17248821471) (lf 17248821471)) (node (lf 9335178535360133824700) (lf 666609713886167052) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1466531) (lf 810731499300290584) (lf 1466531) (lf 1466531)) (node (lf 11953940565911115726917) (lf 117659287601196) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1108016365787996326) (lf 1130537656821645332) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3326217) (lf 8560172037099036901396) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3342663) (lf 9076861025044543668262) (lf 11208417415)) (node (lf 91277957943850287122137102) (lf 8265105198911463276568) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396716473473078755400) (lf 8265096208204882935862) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856913489) (lf 1130531062167699512) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13959807116) (lf 89620398440472) (lf 9445777915210640457808) (lf 13959807116)) (node (lf 101717107859607) (lf 1144024264971190300) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810643) (lf 139652339056726) (lf 1810643) (lf 1810643)) (node (lf 16577880279) (lf 8559928836122088685576) (lf 16577880279) (lf 16577880279))) (node (node (lf 3825410069) (lf 878307492130979886) (lf 3825410069) (lf 3825410069)) (node (lf 4094009373) (lf 138549069316126) (lf 4094009373) (lf 4094009373)) (node (lf 1990887) (lf 882790748511567884) (lf 1990887) (lf 1990887)) (node (lf 70927023841393) (lf 8781713105571002810380) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1368103) (lf 7526983234382605828120) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 9371756733043346669614) (lf 1646665) (lf 1646665)) (node (lf 16175145161) (lf 1062934734277804054) (lf 16175145161) (lf 16175145161)) (node (lf 3473693) (lf 7674584207470803320854) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204359) (lf 3375405) (lf 9076861016248450646038) (lf 1204359)) (node (lf 101166211170440) (lf 8264925054926368129048) (lf 101166211170440) (lf 101166211170440)) (node (lf 1044949476249731208) (lf 8265096203806836424750) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507057873101) (lf 1130537657895387172) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13490135177) (lf 3514795) (lf 1108013059601662000) (lf 13490135177)) (node (lf 7717969971) (lf 864785690750451740) (lf 7717969971) (lf 7717969971)) (node (lf 16443416787) (lf 138551351017536) (lf 16443416787) (lf 16443416787)) (node (lf 132507192107217) (lf 1107993270875504708) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 83418980840616371454885892) (lf 95668450738204) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101717107974297) (lf 1135024762163740700) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389369941) (lf 129752774959212) (lf 8389369941) (lf 8389369941)) (node (lf 17248985321) (lf 1152996279987863560) (lf 17248985321) (lf 17248985321))) (node (node (lf 85837127663780156267462668) (lf 13087801408) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575599) (lf 9371729710346070769708) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 882790748645785614) (lf 15906709733) (lf 15906709733)) (node (lf 141304358772929) (lf 9076734911060837531662) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 1153011673150652452) (lf 4630683653)) (node (lf 26941055082509) (lf 7379562404179991855128) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 8855337974269622157364) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368016167084) (lf 1130537658029604902) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9887797121270128132100) (lf 3457393) (lf 9076843020541638803512) (lf 9887797121270128132100)) (node (lf 93091568025198314593337364) (lf 1144009971319816220) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134423) (lf 8855355999663247949896) (lf 14430134423) (lf 14430134423)) (node (lf 16577880275) (lf 1130534363923857512) (lf 16577880275) (lf 16577880275))) (node (node (lf 84022336846697872777953286) (lf 139651063988252) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953526425) (lf 8264925058224903012382) (lf 12953526425) (lf 12953526425)) (node (lf 8523604055) (lf 1130511267736879112) (lf 8523604055) (lf 8523604055)) (node (lf 2056427) (lf 9445669789237164769288) (lf 2056427) (lf 2056427))) (node (node (lf 4362313753) (lf 1008918479804039244) (lf 4362313753) (lf 4362313753)) (node (lf 141300197728441) (lf 7822284272944942678060) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986864231) (lf 137998641790996) (lf 7986864231) (lf 7986864231)) (node (lf 3285391) (lf 8560027921910960783380) (lf 3285391) (lf 3285391)))) (node (node (node (lf 73735) (lf 3506497) (lf 9076843009546522525732) (lf 73735)) (node (lf 1062952877763625100) (lf 7896125281440327368728) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898132620) (lf 7822284278442500816950) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144046262788374758) (lf 138004682096688) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 11745222791) (lf 3441021) (lf 9003056050843736145988) (lf 11745222791)) (node (lf 31339772796951) (lf 12885426204) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843353) (lf 9371954907919625748556) (lf 1843353) (lf 1843353)) (node (lf 16980549813) (lf 1153059509154873452) (lf 16980549813) (lf 16980549813))) (node (node (lf 7896026205551489900690) (lf 810742501865848876) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056371) (lf 9298023791147809767454) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942032) (lf 1130481581190922252) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 115457138711704186634747966) (lf 7674584201973245181964) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10773348927598900822020) (lf 918817891967795224) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289221) (lf 8265096202707324796972) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282160193960349040712) (lf 738675561106538518) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3293453) (lf 8707908119275567382548) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188963496369373188) (lf 3539277) (lf 936849882931986480) (lf 1188963496369373188)) (node (lf 855780147877691534) (lf 9372026936926361485336) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16174948557) (lf 9298167919530025418806) (lf 16174948557) (lf 16174948557)) (node (lf 62129856716849) (lf 1130533261190987832) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1543675923) (lf 878296495538143256) (lf 9445804936808404729936) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 1008918473160097820) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827027) (lf 138554572243056) (lf 1827027) (lf 1827027)) (node (lf 17114783927) (lf 7674512142180183867400) (lf 17114783927) (lf 17114783927))) (node (node (lf 101715094462613) (lf 918841538044854318) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559213) (lf 9298113863140357341214) (lf 12953559213) (lf 12953559213)) (node (lf 1925315) (lf 1044920335097200652) (lf 1925315) (lf 1925315)) (node (lf 70927023743041) (lf 6051198666989325418510) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 12282355879) (lf 8855148807692109463576) (lf 12282355879) (lf 12282355879)) (node (lf 7047094345) (lf 8264961095818015064110) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133265261412394) (lf 1107970730551590934) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490079) (lf 1044917583901753366) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597579) (lf 3522861) (lf 7231871364596804927524) (lf 1597579)) (node (lf 127555698213000) (lf 7527082313574408159256) (lf 127555698213000) (lf 127555698213000)) (node (lf 13758980235) (lf 100067638165556) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 137999849750566) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624254603) (lf 3342691) (lf 1153051255569743920) (lf 13624254603)) (node (lf 12282388627) (lf 963864884028997660) (lf 12282388627) (lf 12282388627)) (node (lf 16443482325) (lf 8855392024062220468288) (lf 16443482325) (lf 16443482325)) (node (lf 141303419347177) (lf 1044949473161969744) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 99516071190661) (lf 107214597963804) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526455) (lf 1144037459110920220) (lf 12953526455) (lf 12953526455)) (node (lf 8389369885) (lf 698139315229851656) (lf 8389369885) (lf 8389369885)) (node (lf 16443580601) (lf 9445561702846107680776) (lf 16443580601) (lf 16443580601))) (node (node (lf 105014031999119) (lf 1008913531800387648) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292319) (lf 98967589650476) (lf 12819292319) (lf 12819292319)) (node (lf 16443613413) (lf 1130531059349127182) (lf 16443613413) (lf 16443613413)) (node (lf 141304224686305) (lf 9445777878926756741134) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 11074084997) (lf 3277113) (lf 8707691955289546227748) (lf 11074084997)) (node (lf 90671650296583557193433100) (lf 7896071238244798824472) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130305886871749) (lf 123157382692916) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007367613317292) (lf 101165472088112) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13758472325) (lf 3162487) (lf 9445795916415010439224) (lf 13758472325)) (node (lf 101716973625493) (lf 1008905279020367900) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101255893) (lf 131954818023496) (lf 15101255893) (lf 15101255893)) (node (lf 68727329415253) (lf 1130538761970434152) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 87421443301511) (lf 878300893987373086) (lf 87421443301511) (lf 87421443301511)) (node (lf 94905178124558540946620442) (lf 8264952079822667284510) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321375) (lf 1130531058946473992) (lf 15101321375) (lf 15101321375)) (node (lf 114852675792889672658288700) (lf 9076842994153359736840) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1297071879068287000) (lf 16913031292) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 140750441922748) (lf 9371810775139363586092) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986798631) (lf 936833944576983060) (lf 7986798631) (lf 7986798631)) (node (lf 3482023) (lf 882786895388868628) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617434119) (lf 3195205) (lf 1153012772662280230) (lf 2617434119)) (node (lf 61026184060943) (lf 117657945423896) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750395977) (lf 9298023804341949300790) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144046262788341934) (lf 138005219033136) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 783713206178758790) (lf 3359103) (lf 9076861041537218084932) (lf 783713206178758790)) (node (lf 65424767508503) (lf 1080969471201902620) (lf 65424767508503) (lf 65424767508503)) (node (lf 761939) (lf 117661971955796) (lf 761939) (lf 761939)) (node (lf 139104664330421) (lf 1153052356893474926) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1253401) (lf 918841537910636588) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 112160789856286) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 1130485979237498892) (lf 876647) (lf 876647)) (node (lf 141304358953199) (lf 1152998479011119116) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15369347237) (lf 1008889885857382424) (lf 15369347237) (lf 15369347237)) (node (lf 8412670170696942895236) (lf 9371954890327439704108) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175145191) (lf 85222217875478) (lf 16175145191) (lf 16175145191)) (node (lf 3195157) (lf 9076861015148939018260) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1188989885655097348) (lf 3424597) (lf 936856480001851440) (lf 1188989885655097348)) (node (lf 1071961176664227982) (lf 810734797835190300) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1080987069898653896) (lf 8265042170506912530496) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 70926084186161) (lf 1153022670079524920) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 12013723795) (lf 900827138058944536) (lf 9076861061328427384936) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 14227767324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 9298167936022699835476) (lf 1728715) (lf 1728715)) (node (lf 140204310421687) (lf 7231799291609604079624) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12416393367) (lf 1080971124630487086) (lf 12416393367) (lf 12416393367)) (node (lf 16980091053) (lf 8855446048566051340318) (lf 16980091053) (lf 16980091053)) (node (lf 8929278100447367282850) (lf 1071941932861472780) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 70926889394241) (lf 6789140487533087719438) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 15503515783) (lf 6641602569237720039448) (lf 15503515783) (lf 15503515783)) (node (lf 44535120437257) (lf 105564793733166) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 90170355744804) (lf 16040943819) (lf 16040943819)) (node (lf 3178789) (lf 8560172038198548529174) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p31961 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5e48158127075e19fc0219261051d49ce24484a507a64102938c67f075e0a32372c05724de01e43e6888f10261f3c427886f038e1704388904f248a07d47f782d305ba1b940bf903aa4df0094016802924dd1b9682785c1038e382c3e387cf0f9a233c427888f113621bc40983eb03ea07cc25786e504b2055c2b085f30bea412c2e1865b0cc21a641d385450ecd49be7da9041094a0f142cd926d88160f7a8f2c1c702d60b6c8f2807ca4d712948d1526981f23ed2933c25b03e5499612c80dea4c721b492c81f2a4c308ec7ab525f874e49762a281a6a46f22a42ec51a585b60acc8d29236a4b7002c00d85a509460f7a92cc88f1025495e2c185d8a4ab1f3c427886f07d1494e2e487010aea198225cc4b9096e1422928c5d9236e2282927c25d03e51ace35985a50afd49362d284a3238144a61e29128a49716c4924c6b109661baa923c2e5246d49162de84b307d5490e9158057115201ec17fc88f0f990bf617e834b05fd469e0e291a6a46f071c91b524184b2197291fc1c705ba07d48e885da8193071c12d81f3019248f640787dd91861f7291dc00f0016054a91cc00b02a948de2da805f03e948d60e380f702ca0b6c0fa87e382722044168c8b10fc50b361688343059948ce9198c2f06e22e62919c36706c20d8c5d3415b89e613b41d0876682af056c00b81568f6f1bdc3db463f81f2048231dc63f0aca18ea918c79f0aad48be1a483410f121da2916c8d9103722e440d481f90b6207a915c5b30bb148a6112826ca44f16a40f6449b893614220d4c347068214fc0d45225873e0e8c1005223873a0bda2bec57d0045488607c8154a24b09b43969124a30346041895217909e22aa40cd2171031487e90285dca43b48142ec41d5838a00c411e81d4a43703e40935219a11642343329088a37f0cfc8df88d0a42f2354471513b831e44ec28452158396484e2e68200a4230e5c21c520f866a0f02906c345069a0efa905c8eb109b0cfc42d884ca4130b9c903c8e51073232c41c52059142480e8db83e8a4030cd41dc448389061aea8ffc8cf117547f63af8656a3f707341158022a3930fa48e4807ca3f3015c8e551f785ba07d28fac397077147ce12c865aa3e300642bf51ef8b820fa28f6c06307d547ae1a38359049947a60258122a3cf072c2e5857ea3cb07d48f1c65f0f89478608084b7090d477e03280eea3bb12548e051db80f2200640091d9919e1f1a8ebc8a523ab230c41751d38bae07cc8e8c65f1141473e466882aa39b46dc43c51cb87d201e48e4c867119a1f128e3c22904ed471673d82af1b9d470e46b887f919621fa8e0c3c5081a01041ef51bf91c2210a8dec387076946ee288873ca3731ffc8dbc8cd10cd46d627a850708a546ce0e281d4a36305b40b381731f5146be13b865a8e7b1cac39e51ad9b8605b40b08d3d00ce37aa6d5cdab1a46058468f4dab82da059c6d546b58e6a1ad28d5c58707fa0f428d4c7d510051ad635a8508a34f0abc2c4803503ad4696187880b119a20ea36fc6df0e95468e07c8122a34315141d38768a2570e7c895519f87361ccc37687910ecd46761b886110e81069e0c781a6a32f14f48cb4439845209f221ac43509c210e28cdc50d0a95466639885290daa1d3a88fc51b0c16447a8cbc7330f2e32a61cd87688e9b1d346568ca90ede32aa3a6c74d1a221dcc687474d8eee1df468943c38a561d32095c7310e961d34359859f0afd0496092800f02550f061e1834107811ed602583da8f6700243da87b2a32b17fc21051938e661bb43b384f70d75464688c8890a31f166c1ec518d8ce216bc2ed518b8b1207523dbc3a10ec91ec641d883f0f621edc45f88a70dd6156c2ec5177800245da8c4c04b024d461e8bc883ca30b2334450518381f205623b5c7330ed54606453917f916220fa8bec3c50392013401147df919e1f7a6d1cda51b4614228bdc5a9009a0f72431c88f10c545e64678800901303e402482c5024d1eee3dd8808814f064c05351778b0e17648ad83d2a2eb17e432b51738e6608042e585cd0ed545c60e58200a2df03e40a9516d90c21f5646187d4a2d70de41df47e191621f828b4c52308a5459e1be91658e621d328b1c8cf10bd220e47088829113235440c4887912e22223dec7bd110d4586431888f100d457e29584588ecb1ccc3b2515d8002161c1e885d922b7217c46788a2a2b345348abc5f90c6d237e46f868ca2ab20cc46588d6a2a7172432b5151845209e28a7c56f0aea195a8a6c5630aca195a8a5c7c111b5237e46f88e1116522de89a860d11b21a343dfc7bf116d44d61b79134a2934464468514786ee0ee28a2c3330771450e1949112a28307340e7835ca27f08a4129513d8e620dfc319874ea25b0e1489647eb91aa1faa89dc101034d44e61e383c90a11447624084b48d23447434851378c1a090a89ac51f0c1a1d02899c22906f60d72898c8d310a544be136833d05cd44b614982e6a257063c0a081a6a25316941ef51278ffe197e466880a8cbb19742b6865e90b323ac1da87c38f86216244cc7b111321582892c75b11ce209e45c882690432384410512381f2008a890c18f035108760f0821ca23f1a343a0911d916a234e46a88d28feb23843fa511b91d21fde44b87f6a233238446f511786860be288ac32722270dd41dc511186f6093a3e0c7c10fe1) (ReplayFast.packedGroup 6 0x16cc2ec88a1114a229c46688c31162219c417883f248a413c2e6870d209641441d7831105a6484c12c828c943b1f34034902b054602242d98a1d0bb10a8e3e680890b02161c1514a1d811203e43e681810b66228445388cd1162219c41f83eb095e0564169927a82731ac425982e5027120f6044928907e6410441e8a1d204216cc3e6902b011249348268585030a071c7da8725066a414434285d51142233440581f304b63e0c0708f57076606544e951d3838e097433891d2a51320f48c0c7cd2056061404c8725066a41441d98a36943b20f445dc2090f9920f681d8fb5011216cc3e68a1d07e64104926904d05661b240be8fef01ee1f9c8278089207616cc3e68089249a41342c2883d20551f9e35882df096604e609c86eb25121f9a364cfb520761f3404483f32082493482682b3059a022481d87cd07e64104926904d0b0a16cc81586c9209e20f638690510d0a0ebc8c085d48d931f3404483f3208240ac81d924d209a16142e886e30d621ca41d68a1b06261e9c41e8a25119e19f445d90490d92168424491c0a3a347442ec52cb8b0e4b262d9921c943b4b1450e52c7839648940d14a1d8f9a026481d902b075a287451b871907814b1604a87cc90fb235443e44a98d6a14240808486893712a424d47cd8f9a40aa961c1c703e94a4e0e385b525254b062d983e8a4c7071c2ae826524c54afe03781cb05ea484a95ec6850bb5493e0e3924ea5771c3482852b98b6a1ba295bc5870b5e19c42eb51fd8b0a48aa825c0890cc619f43428671209241448258f098bf247f23e6cf090112174410d82210e4a1c54390832306724144827904d0d0a16c42c285d5114222a4466888f10ce1f3404485b107f6015c1f59245095e3fbc037815901f23ed495ac02902da01ea959c02d256322a4957c88f0f9a01e2956c7450c69485e3e792170bad4aae90b87cea53319f42eb526fa3c601da91ac4990a11411e02f923491930ebc1884841911e2102457c8cf115d022682387272076411c391871d01123c2481590470e3a413439190510e22413c464926f204123261d786b10b7a018c16e85bf102a202c42788cd119220ec375830d062212cc15382b302be3fbc7da803d0c7d49be106904681134134828903b0112411c02b83f524de41044638fb5056640ac0b883af062620fc45887cb00ed1f6646687d88beb08ec2c684330be91f8e02b816301ee1f8a940d281034214228e7d1cf05154a062e081c724c207cc169825902a6007406f47e385ca12cc3f19260a4db071c94c52679016233441d927a918f166c46348bd902a1b2442788bc8b17018c2c54c35875a0a32463c4a524d9210e4708843067d156e1cd8795077d0a8e2ad91c12081022682382a30e4e0222374c1c724cd0226463806700d20224810903b1fde0b6c20a87110dd102260338fef011230d2463cf09118e01bc94048c7a076013c7f787110e3a413c82685bd09660b7c92286b1118d4aa62cb85f90d2618e2953c5750cb54a4616d9260a4fb1bac9448814945b1bf417e46e985fa05a451642a385463c24823821520761c8c388871d20a2413c82685bd0d6217b42f1820d204240ac03182dd0b7e2054405884f119a232441592910dd2412c3a8927d0cba412412c9270943b3ed481d904d059a0acc50e4c35a0761c4438e84c90302413c82682cd1f6a12cc1598c34a54b0f141ef52a382de3ed22c5d2610b7e0b4c2c5904ea5430fa494fc0cd0fba21aa94ec5650cb54a6e81d902b075a28dc88a89d50c7e06547da529983e60a348e7d1cf10154a5e1cb83b9252b0d1413b529385b607d2372c3c5008e1b92463c86d118e1baa2adc4a5094e156c82052918e461c4438e9051209e41343a986b10dd116fe0e385be8beb17d430945738ae215cc011528b85d60d7293bc2e5248a498492cd25910d91b9622783dc8b1712ec0ac455d8b720fa2151d0470dca15742ac8711209e0a8c810858b0e4e40ea2c5c05505ba07d440588cd0f8a49bc03c42a3854649da2adc59120990a8e02b85c703961c44827858b209216042ad85591c1649bc391871d00f2414482687cf0f9a164493e884f111e410443788c910620f141f592450dd212bc7f782d3040217b412c902b075e0a3433a904b0bf209cc32b857f0ece464c151928aa51f195c946c6ed0afd162e2c5871d20994a2e2a2815ca513213c464489b919e226c2b048c7911e231a363c8bb0d8d4a1e00e80c2a3ef071c02a85bf8b7e47da03fc5f90c7101f603e800100fd4a1601683d28dcb411c3729281a5024082941c5f90cb54a0602b926f0e221c9c03c904f20761f3416e888f1026498293fc177230549a634985c30cb51b96372904724ee171c0e580570b2e382c93787230e221c7403c9051209e41343e387cf0f9a16f435888cf109e223c45d886f119220c492283eb1fde12bc93e86e905a608042f6825920560ebc144828d046a19d482585f904e6195c31b87670e721514363815d056649a293ec7510ea6412c3499174a4f70eb4188526d878a49b293cc6930cb549de105903aa3b3476442f5275838e16fc17281f48dcb41243729046a4db012c9365261838e17040fa46e580ae49bc03c87cd111e20c43e7884f10de1f1c46788bb0dca4084388904f248a3fbc105903b0e461c74828904d0d621cec36286c709120a9c1598fb501f2)) (q (ReplayFast.packedGroup 6 0xc0c7db82cd02de40ea467c30300ce0864467809520564084820816f149541061008fb11eee32a47d7502b86061c8c1e08fb9949631ec0de8cbc919f0c0c10c808900ce0254077902b2042233a7d9c7ab0781233e1008303119e3ecc7bb816f20953ece1f883032082412c0b78faf1f66170412d86e524da1a047dc504b9f0628ea824c8e311a6216a820c3031f6240a40b7924d059a40cc81dc2b3144140ae81583030e460f044678c92a0570c0c23287230bda0f044678c94a04303e491081591fdf0e7c7dac53f22413e0e3d483c09eaf292c63d81b715cd382e29e878f0a46155a704c0cd247a07ca654c7b50b82096c40ac86f102a07ca61ac68124d928761f491b71142176a470cf7d205a017433d85b307d240bc8db86e5114240a446ac5872455233e1d883ad119b1c8c81b48cb83320b4c0ab48c5948227d40d689de918727840dd8a428277016409d44a9a27212a2064c05b019123062da923e917f0fec92148bb8e56447a45bc72b116d22e62da91d29163160c94c48ad8b6a4af244fc18f258d22762dc9262912f072c8b9489586e244da0cfc3c5033d223e02892b88beb19ac2fa488d80aa1ba2359c3c50d65222e03192769103018c948487b838a462a43ac72b23391b7e39886de8e871cac3a141d9838a07620e9c1c503a5075e0e281d6832f062c0cb4873860a44b20cec18d033907c60e381f083e7071c0f947578e5a1d5a3aec72d0eb91d6639687588eab1cb43aa485b8e5644d239fc72b0e7d1d0639587408eb71cb43ad47f390b61fca436c8971129219e44b8880909f225c43a47fd909e1ff23e7c84f0f9d1ee644787b890bf223c43647d7911e1f5a425c8b910e520ce46588329083235442047af91aa1eba2fbc8e10bed13ae47084ea906f238441b484991622312423c8c310f51fee46187fa8fa7233c3e94009919a00222fbc8ad0bed158644f8560908b22742b044eb911613aa420c88d09d50cfe423833e907f212419f47af908a0cfa004c7af00111ee63dc80088abb01742ae483d80c64982417c1cb2449202e0e4922689071cd424141d58b1e07521e4c3c923c11ed603191ee8f6314f49174769878e46521e1c73107851d9e1e287b48ec70e5c8a3474f8e6632a235dc3c5231d040e0c8810284671cd435d41cd839a08ca3a5c7330ec51d2639987668e8f1ccc3b44421878e10820f6c1c903d90f6e1e283da87c30f141f046038e6e180a364c7310e95131e3988748854b1cc43a341cf839e0a92243c3c9090d06960c781a48347063c0d143e38e621d3a1eec3c507b90f661e283d885e71ccc8d042a3878a45ea12bc52b2279080602e80631ef5067e22483dc82970d4c1a682f88113067c26387cd0546018c8108209258a072c02e8f8304ae019c04680e107c602240a580f922de034406c80230ae208020a5cf570f9a0a8c0319021041240ec9628fb502de06544ea40898f9a0a8c0319021041202341f1902b207601747c183ad01c23d5c0cf84af04ae4b1404485b300ce382470582d305ea0bcc0a5815103ee413c94d80df0f6205bc051830d1f6a12e415384a1024d0f8e962825701120fcc820926b0d91067e3e682a300c64084104903b258a01747c1825700ce026404680e11eae0f8c0ac815701f2067c7da816f0d924a6a1f1c2a300ba3e0c3e680e11eae023404c8063204240ac104903b04ae4b141d6800101120b4c179883d07c64a6c915816f1146229c7da88cf116203e442f883f24e622ea1f1c7cd258a0a8c0319021041240ec04483f307c61b24820886714bd1b267da92c5207605bc36447e78b6649441f247e5827a008a2c5c0d1004507d62da81c723a207d212bcfef00c20a8a09dc19b075a04ec18888410fc90946128834504ad127604d80cc87bf17e431a430f8b661f9c8c2922a854740ac2c58715209e1c9482887cd0112212c1f9904100820f141f7883d0546071c187815f0b66382c70486850baa228445288cd1186202c417924703e63fbc12d80671f0603847ab83b3051e08ec82485a123ba0f7c1ee849d087e4a02372c5a10dc9212e41e92c90111162e18780892076162c1f9904125461f34425903a8b170a8c81d830f0b164a8a151c30f01121f3481082a307e64104104903b2546219e3e6884b82be010425291a3117d1fc63f8833f112e212a151c8671f6a02242d982a3243922fe0b48fee91770c34455c2a7024d219e81088bb061e05bc81d483d8f9a02242c28587209a49348204815909e20523f3c1c71016219c0fa83eb05a61b1e2578158861f20f43e68181143a02241f99041094a47042b585a1186a3fbc8248563249a413415185b3117e4084187903b0e4a1c54828904f0e7612cc17286b102721bac07a88c12312233c15386c6861f02242d98a1d07e6410425287cd249a41348e0856b0ac6168445f9021030230d47f79049054600f416d9293102a202c42788cd115620ec2ea830f0cf20a9c82881270e1a03d43f3904e986b00f48d148bfa0920a8c3e68181007a02240348209207640ac33e85d51142229445388cd118622c445f882f107e468c7f78c3504b20804169924b0622413c1d792ba986b022433e8c34943b2874810858b230240ea2c5c2a30f9a060404485b30bb22284466880b25263fbc03380f90b1528763e68209205640ec50e8fef0f9a01a40e582a30112) (ReplayFast.packedGroup 6 0xacc826905aa3c312bc1f651dd80be0b6c96151d1a1be493488649ff800241bc4ff83f721e6018c2da909d01ca039c7d18f712077026c70449ff93fe437c926910d0b0a000483780630b6a42742ec81f51142229416d865f0ff6405c8c081f302fa019c1878fa304b2007407c80e101be3f7c7b88199032a0eb40b781be93ff000483780630b6a161c1f9921c8003083487f903b040a416c00082b1055e44347ef924d007a060425390df024e03e480b83f300c24b2a000c20d21fe081482d858913fe00047ef49ff840a416c84e820d21fe162481d91a7100a45e48bf88a323a227fc87991d38d0e16cc2ea49ffa0b642740738f7104a208dc0b789fea07740ec8e991d78e3a43fa8e9d03b249a437c1539195040a416a8e8d09d02be0eb418951958b0e465281dc2a706064434102905b059a164c000c06920b6427410690ff2076060401e8ed31d9e465486f84a523820f6c2b1800107ee43cc07380e508ea10ec2228f7104a23e8c26d84b9046e405c44f81690336279a000c5b32456228c4509179236e00028cac03907e646540eb503b87de103486f922b007240ec45151ab8516475c2ed51a18426416a2e9d1790ba546568bc88a32455463e45485daa317026c11b803100b2071407b8195016a00243e8518790ca1eec0eb5185842a43fa8b6d17f062500060eb800107d144f615791a7230e0c4a89bc05b04b616d49365135889243ca896d0f321be166c0cf511f8d0e43ca88bc377077241461a68252a09f482c3ab504d83ae00c47b8503ba2f2075a81cc7e110094096253812688b700e41e981d7091222aa22ac45509e2116a40ac5c100c6097440a502384ea172c8b8458b81f2162c910501f8b0230d2250c4a124694076365857e9fe70c741dc4fed903620fa7f5c05d0aba097c94f4fe7846215fa2e9c8a30ba53ee60cd84b316d1287650e83e89f6f12ac1f04faf8ada18d265dccbb22e53e261cc83be9f0f177461a4f818b1a026c019823b016e45b41e844678f6a47342334f7fa29e1c027bdc52505490bae17581589ef3017c9494f778646055a65dc8a1195346dc3da40cf8132033a5a5c3a711c3151489046b38b0e1762235c52308a104de2fc86b2819f04dc04a80cf08d62d2a09bc137041a238250ed1cd08d12386044846b012a033c4708a1c98c716142ec4c358066413a50ec05d14392d7634385da826f11ac09b80cf012a2d2e4708f78968f16441e94137812a11ac0678137042a463c5a38215203a05a45254b4780ba32a48c2902691c3292c65d81330262318c8c58b5a826f04dc7bd821908d6033c7bc888b0e2a3e2209dc715206904de067809508d602248c780590336292c09b81a320960e647dc413784322d740999117168e408c80d831b0b661a1c5a583e9037a44b2067c0cf011244dc39380cf011202542358f79226e23844638f77249a3e1c7bf82cd026d033e067820d019e01a404a846b0412022489a913d207241340778fb70dca0fdc0cd81690276415c2e6870d113e1abc4fb413b82d20b7c259813a919f0104168c59b07b904de0b2903a819f02242359195042a02540778c35019e40741f88169203e49344639025059a40ec7d740cfa32a085423580cf204e3e0446740cf811211ac8ca821501de30d416d8059033604dc067825b07e240a2067d051019d04de0cd816905b6016446385c11102447c4088fb105a203dc09b4c359fd63fb47f38fe900ba1704372825b075a30d47f9519d89f2155a8cac089232a11ac81c91350b82066c88f519587ee408a704c25b1c113fc61cc81a2943b3fc450e8fe8a31f3f9c02d8ca91fd1462e1cf81a2a30b0b6c88b51298e460f027f6c3f11fd9177642388608bb717742ac85daa09714fc0d2503d895644a281cc3f71fe13e060cd8fea901f10bc1e8446b80ce203c235803d0082003c0be815502b20e7c89084f709da14fc26d871d095923861f88f80919f170488f480f901e019c235800f02b205541cf80890082413452591210a7e412a407c08b08d516068ad917288d702244678581041a0854813901d1efe170402d825b03e632a488f880f07e21f744239039019a166c04d83dd1eaa108c227903f0d0211ac93645818112233c8c2858101dd21e604f84410ed1160604a887904123dfc81e902700ba1a1c2d983e910d646dc42388a108d2175c8b984230b020f7481c48798432238443c8547066a3ee2470d02d203616cc3da91b7114223842ed5185919e02240be913d041202240778fb7226a44dc1fb805d2046170412d911f24da06c47c2c1ad13b111ae0da846a90f321e47c28f7b0d0e232e89687b490f3232c2368879236e46143da9022a30b0804960518180b64ae28bdc5b503e5232e34390230b82447c4659116a2e7161c2eb513d87ee40f289bc3f71f09410e45085d49f6f44d43438fb707e21b94821513587ee40b2896d1cd08d9447e02d825b03e648f406751178f6a496441e5055a22e0eea828d23d03e1413e21791aaa09b0fdc1f89042a05701746544815902a1ed2810c5a107b928762d9868714393ede343868120a53ece2f487110e3a08cc2bf47b381ea1eca467c0670112233c106902b012a41348108303149605bc7d88fb7075a1a1c63d8fb3197d4136525904b997a06e457350418f4e0f02815c8cf041a02240be83f707e2410c926926b20aa))) (q (q (ReplayFast.packedGroup 6 0x3d1c1fd91ca84e712bc81e905b00023d1c89a922f202e09cc101846684e70004837821f107a0b4c93f8272a45f00047a3816b026642f441e820320dd44d6001806d00d641bc80b813310793b462c4802b0f8e1f148bc865f10f6075c8bd8369044a3b4281ed0ff207a3dc40008f4700ae0fec84e911f8056476c967503d80023d1c02b90ff00064274071911f25893e8e02980789da316d402a917b25860a4c1c5883f84da209c41f4ecd8b6a162434385d6968f14f43a4488f89162d1a233c173217909ce9488fde84c732a43e240518b6a1762001c26300023d1c7d180510006437c01680790f8a46dc13987b520dd098e0008f47245e000e91e827320de00047a38fa300a23b34768903d1ee2231c25290ff0006416c015826300f20fbc20191350ecd098e2c4802b0b6a01443e387c522f2197c43d81d7111e45ec961829306d2098413180cb9086205c121400384e641bc91e804b118e43fc2da84a5207a3dc40008f471f4601442d492cd254a108c22483ef21e61ed4435886f23f2119c3ee87cf0006032c0d9807ca07b493c87f923d00964b5481e910d0b0a09cc83785b500023d1c7d184a5254a16a482d92d7101a4ae296bc0011e8e009c8bc922503ae42f4153818302494b561f792d4a54f15bc95352d584e641bc0008f471f46493c87f85b522121f1432f92b9911a4272927c8c7247b09cc83785c104e641bc0008f47247a42f47ef80291f4601440b880770f8a197c374909c83a70abc0e9523d9fbe1c9c87f923d213948fe2d492b8a47b09cc83780011e8e00a47d180512302204c17f91d787f601e250ec593056a01dc40081d684e7287487f92d723ae287487f80011e8e3e8c84e8051247e416c015923d0f8e45e4912910d04e6405c0b592d5054e0abc7ef84a7024909ce0008f4702e609ca22dc59508b509ce91f905b1f463edc2e5909d143a43fc96a82af1fbe03e403780011e8e00ac028923d0f8e45e4912910d0f9645fc8eb8717221e2324169917122de05641398543224148fe50e820721fd475e50e90ff1f4642740af91d721be082c85e924f25aa0abc91f51d7943a43fc0008f471f4601448eb910d25ae00047a3802d247a1f1c8bc9225249d475e50e91d6a5af082c85e52d580023d1c015805100ee1f1c8bc9225221a1f2c8bf8717221e0ebc18952d3808604a2968c04707b528760008f47213a3e8c1fd85b325a6437c96a802b004e416c7b8820325a242f4224911f14394b562d980011e8e0fec8fc52d38b6600047a383fb24a128760008f4700a24b1482d804d0b5216cc1fd92d108464b4c9528405143a43ca969c0011e8e128c252910d1fbe16140148171117d4b460008f47259a12947ef802923f14b3e2c4921ca59b16a402683e0a5930e548a152c7813e1da28c7c2ff231d4b162d983fb0056162494f41cd839a0d72300c60103994af6016807aa537142407e8486a3df0fec9155109804e014403c4fb7a5363edc7b8910923de43fc2d7800123423d1a95dc02700f14ae602692a4a547009c2d7866f253f485c03c529b80023d1c8f783fb21fd3ede8f790ff00023d1c1fd8fb6822b04540eb529988460f4291bc2ff246d4a4e00080791e8d4a46000816d1e8d4a061f080c103d93ede88491ef21fe16bc0008f4700ae0fa48fc886b004a00ac0168029108e416c86f8fdf250216a4879866f243e11a42c284231f6e4432944c4a50ecd4a060008f47005600b482d90df24f716a42029258a43f16bc337921ea4c7166c2039258a3df427488480011e8e015c931904d07ea3dc486f8027118e3f7c93b87c70f8a45e432f924b20de081c82d8237243a074c2c982af23dd49de4638fdf00023d1c7b8802724e705b403b5263a2124274931881520dd498e88485b900023d1c103905b005647e2930c04b20794966023819ea4a300b48fc524f840e416a925c5bb249d490e016802921be48fe4638fdea44b0ac4912523d80023d1c03c807702e23f7c91ac8c7245f0fd486f52278b2a0f428e5c00123963d1a8b6c5bb004e45b2912c59303ad203e2ca880ea3df443438f90bca3a316e48d0c02723f1461620e8602a0730a6417d4115a0720452826c0011e8e41341fa804721bd45b6132912d80f2478c0f9504d80023d1c1f783f907ea44b2000c001217a46148268001217a427410480e701c241bc8798fa307ee40aa826cf71000242f484e820f042a082482d90ff20de16242da921d0ffe45e432f88a323023e8c07290f320771a1c1fb85d693ff016c81d4001800241bc2e089ff22da416a4ffd1a1209a27fc87f909d23a243cc8f7880d22f248740738f70a43b00c411b91b2a3df4274000906f00c61ba40728fa2a3a342743448723221d46868b6905b0b2616548e8516d93fe084c87f504d93fe43fc000906f209a405c8ee880d22f246844ff90ff23de437c92688c7221a3f7c159916ca3df27fc87f803903ae0ac438e910ca09b27fc87f909d000241bc0be8063209a3e8c374880d22f247bc86f821320b6484c01c8fdf03ae00f407c82a70562049c253910ca42700dc15781d6a3df27fc87f924d118e44347ef82130566416c8b6c03503ad41364ff90ff213a47bc92688c7209a0eb48868fdf100a0acc0b7916ca3df437c20a80e101ca3dc422a90f3085e0fc42f68cb6a09b27fc87f924d118e44347ef821301c2) (ReplayFast.packedGroup 6 0x4abc9a5934d84723582957c193032245f46b785af07e608142eb8d19115200b402b92aea6970fcc23d895a8dbf14a41be86de8c4707dc190821e8c2f185c311857e829f1cdc2ff8508829305240a78022908314cc396818b0a2621029a4c22f04f94d1e1e283c708a14d1631086150afd4d0e36886dd0afd05461cf854302a2069a9a0c5310a66329a99fc39f0282068a99ec5430286069299dc5430286069a99cc39f029a068a99bd0c707ea3cb203fc69700fd2b4e0da88f293ab2d6c4ea81b115a6292a248c5170d861d0c8e18481092127564ea8c7a95a727545ad84d715a54bf604a92fca65f0d8c140932ea66b025407944e98b4e07b2212c4e9084a123a999c3a504ff1bd42a0874884f709fc1a6827aa663025411048758a1e4ae443a532f844a090a996c0a901d54cae3138450a64b19449925329818a03aa993c53d0f1e4c961d28746a647149429e87890aad4c86071827ca63f1db47ef531d8f4e3f7a1dec3370f3a0ef298dc3972289446e29d83930dce446a98cc37506520ef298bc283044a183c0598242a5ef403c0cd8f9891af4bdc46b53158c8e4c4e1c9853b0eb54c461cd878b077927565ad89d515ce06bc65e52d988c6237a4ead2d913a94c0e1cb91428fe70dbc81e86c30fe62374981530f872a0ee2986c51b0e811ade35b8486a5af0a0c96b5207a40e1d7288dc1350eba446c0ce4a4f86560ef24eacb5b1f6e4c344ea81af149d4c360d581b315d54c2e37b874889cb0ab40cb4437886e13942a5530983ee09e23afc34506820d0c0fb82790ebe0be2983c82104d94c16112828304854c0e308851b0e854c0628d8874a5ff1b0c63f52fd86724bee2f68220a5f31e6c87952f790fe12423acc3890eb13fce1ca8ff2a21b1e9c886473f86da1b0c39f44b59da612d297ac79d07811e7e1bf879ea5e302f497852f38c8e1d6a978c0b900454bbe0ed8216a5db13e422b52eb88a64ba62d092a4a5cf0dfc3cd85250d914b96903875898ff0db48aa873e8f3f14943cf92d495a731fc56981b515d51a46348873ca5c7118c2a552e18c0a1d0296fc745049d4b760ed82c8a5b70ddc84e41c388fa070a917c51f245d4b663d48fdea5af191c46f48018ace200296ac62922c94ae646d886d0a954a4e19a9040a5231db4907528187361e441df48df91be1d6a7bfc5c91efd49de1ca831f077131fe0d781ad18fd49763b7860d10b648b4120524f904e09a285ec72d0dce0a4c85e5243872a48f618f83bca46b0de484e50178746405a917c29306da1b0c08882b7106a20cc3e088d7032e1d0c054860504a5070e3d481c306ee3e241e0922f066e298a917cb6d03562c128aad155056d484e1a9824ea3970e6c3cb83bea2271ea488641c38f52070a887c6111641070e0e1910d86560f02879c6d70d913d1e0598f468387070c1bc87a30a4a1b2439083c0a1bf1b5436450bda4161d7284ec397077d41be1cb827ca0b7125c28441c388ea070c666504d8dce1d62425c2931085070e5e9847508f2117465f8c4119ee0da428d86110996338c1e686c30e86236442581c308693d1e1e6903d1e8e10d281ec3690a2a02cc812c111032d405e06c8fb49fbf0ccc1e04fb78f52483a7b8c0d904f93d1e42587ee9da7221c4744879909e236a400c5750c6912ae1ca83152225126e18f83c088b70c7c7c14273872606743ac812d0dc60bea131c1f704ed070e5e98ccd01662c120d0c595243905de0ba9220823b05c4909880100f9000e07c817900864092000c11d00061704837820b213a05dc0004003a46a48f413991ca8003000c0008f4704e648d491e910d04c6405c84e84671ee202740e8811d1f6e42f410b816b00da09d403d80df0f92066407187fb21e612ac1d681c30d32152488741779f6e000c81e905b0f8a197c91787c722f2458c8268fdf01f201ac886923504c6074491e8273023a00047a38ed31d9e119c7b8809d0086037c0d0849b21be116c0bb81412046085a24dc0430b3621e424d510da09a3f7c131903d0b2a164c86f92612219416e82d9235a09a3f7c08e8001246a3d1a82dd23d04e64a4a826c263247a04740008f470e461c9c38e910f217a44341578171244a20148bf83b10625098e139811d00023d1c82d8211217a42749218fdf02e2098c82683f521be49dc3e587230e3a45fc887910d075e0acc1894263823a416c103906f247a09cc1319292a487000c08e820720de170410890bd247a09cc0008f472486437c1fa92930f8a197c8db883d11020fac1699017095e01ac07c817902b1490e463811ca47b047400092431e8d448e03591228937126c952522f84e6000c7db825904ea41bc87fc5c103e540f62f8811c895709d4811865d01be0e8492e4467a3b64872139c00100ae3d1a08ec0011e8e015c87f80011e8e16cc1fd8467004a00b4014802721be3f7c7b88273023a060c81e4273a1fe16cc0008f4707f6119c012802d21be00a47ef80271ee212ac1f588a11152197c17f827300f940f681e905b00023d1c87f83fb0b66047425282bf024912ae81e905b00023d1c87f83fb0b6621bc42f87cf1152047415f84ab094a0492255c0011e8e057c03e411da07a416c87f80030002318c88682c50956049410f806d023944d617f88a918c5047604e85a9078a0724011811b023a4a02811c06d2045119e87f85b30002)) (q (ReplayFast.packedGroup 6 0x17bc05780251302015c3ea88311b3a4dac12c82751c5617040f9912d101a0fd48bc8e8703aa0134706483180ae19f42c183fb0b664a7a3eac0570476009404d8dcd10623a1c026804b1c1a370c0e281d50ffe200c40380090faa0bfc05a810700ed20c61fa88309b9b19f42c183fb0b66485c8844be180e603ca5e5c55508fd2f1e33f873b17c12e961d78bbc930317bc11d80af068e0d641298191032626048d5917d00920784108871d1749134654c811102162f1c2688a04974b13d42838459068e140c1f184ad174a2e7454c8bcb178e1b0c0888dcc974b10cc9b08e671d2636ec34d82b3174a182c5d351ab80e63e0639382169dbf0f446ebd1d900f126062f7895b12d7064c0c7827501bd256e03980e8906310cc7c045f589160ad45d045ef8bde09640578831004a256c33585f51a32010401f8d6f269a35842c6828b236625768bc882c8beb19ac11d828b105a22bc8bc85f503aa257402680411a4d257669a803f1c0d256e0468d4490630d641a785ef04f20964057802510624d344ad858f2366200c8ea828b0cfa19ac33f8eb50e463b7a418c359069e17bc13c80af0092064c0c8917d04b200940c7805712ba19ac4b5897f04760a2c4168831115e0bfc2fa80771b76057c0b181711bca399c177923a92ff0fd46b7496b8cd6064c0c8917d00f21f1c3e4916323aa0a2c11d8d6f1ab216344478d83255e1c746bb495d84b235fc747823b040e3ad433e84012355256e012934d1ac23854335828b105a20c445782ff0bea381c0258daf12b6015c03b495b8322063c0af817102c6380c6eb82ef02a525561fa8e068bdf17bc352c193031e037c07445ef811a02be1a3835904a6141c0c8834f09ea064c4c080af039207448be9367004611649b186a504764d3c6bf8d6f1aca255413c866b04ba35dc4bf82130bde34641fa89728d4b13d4283845906b20d3c6bd8ec51d161a9413c8e2f04ba25dc05989188d4b16e40198205040e350475883f500ae01e433892ab22e502be4c0834706b2094c0c884fd069e13d40c9936926a64d344ae936f04f2072c01183c5015e4d844ad8d7f0cd6259c9a58d770d4a362c3a3916512d625a43a9873b1b0e1c146c1495b922a063c49d843326da11f40d78964815f4d3448a8d7b1c2202bc4ad536fa69a254c0c9818f01be06440c98da30396258a9b6c3c512ce19ac747534da6da4d346bd5353a6d226041a3835904a6141c0c8834f09ea064c22c83c50046072c13c936b1b46254c9b693531af54db611b823b1c21368e6d1825f04b638ca6d1c50709fa13d42818d9104ba368a9b5c193031e037a9b4c981068e0d64129850703220d3c27a8193031e39446b48e551bfe4da411e8459078a008c0e582791c3a254c132935d81be36524c0c34706b2094c283819109ea064c4c08e511ad24d9c6ff823d26d24d7422c53699bfe08f40c8819312ba10c42198e491c8a0f1401181cb0ad60f74204840704354d9e6b48e510a0e064427a8193039245f401184591c8a10cc2c6803326aa26941e8809910ca34b43e79356a6ab0fcc1fa8e4d042634b29a9cd651aaa358412d823912a526069aa834706b2094c9a98507032213d40c99363047208ec6b081c922fa008c22c898126c226d29b2c0990bde105a4c0c23b0326064411c8d6122fa35bc27a850708b235941ac834f26ca09dc6aa898104b618444bb536580c617040728d19005a0fd489649818aee15c46b28359068e0d3c27a82771aaa196c12d869d22ca2602896c193031e037c12c912ca6c70d1c1ac825326bd25760c8819312ba257c0115361a6c210c42168d6ea6c335cc2198e82a6bf06440c9896112c7258c011535d878a25840115355868e0d641298191032635ec9aa80230392384411b8960a6ab0d1c1ac825326a638bc6bd8193031e0f1474580330b82018c9aa8e11046e16548d9935d0ffd4d5671780630b820f1474580330ad2064c0c781ed26aa3ac41098d4107ea01e43e2935d8cbe1ba40f992651b414d5671780630b820f1474583f30b0e4d549ae885f07d14d762e088131152460481d8da101ca3a8a9aac3c51d160fcc2e88e2f00c600cc6a0821f057e0b0403c8dc71d921f1c8b1888ea6a706440c981cb00460f149a98d7b1d1600cc9aa8e11040a081c6a08eb108024d6e02b85b30b0e48de91b8078a6ab0f147458033046e256e4ad8eb1078a3a2c2ca8033041a35041fa935492b70f1474583f310f6256c403809905fe35049abc05700f14d4e27a8507078a11649a782390b1e257c9a98d6f00724d5c6bb93598cfa16cc1f985d310f54d5e27a8507078a116411c895f26a635bc2168d73068e1a6c4b3867f0c164d5c6c5535384720f141a384f5006210cc2188e8326a63a1c34d89670cfe182c74d935792d21c5c1f1535580ae119a9a9c2390b1e19f42d9887b26a345e445185d4a69f0f149a7823b12be10cc2188e831c0e08141038d351d0e0fec33e895b08f6259a9a7c1911ade35842c68203040a081c6b68d191aee00b420080570cfa16cc2eb88a31152458c17f83d300f612240af8171024635629a5c34706b2094c6bd85d11ad235fc354934b12ab35fc6bd8583068e0d641298d6903220d3c0c98d6504f209744a982391ac245f46b7806307e622e24a9c191032625544a98022a697160c33181910326072c01183c51ade) (q (ReplayFast.packedGroup 6 0x12bc0844db59b6a018c02e8d2904ea346a6dac191031e49141f58d23095e0554311815c90d300cc2c3886910be458c8bc88a907a24b3c8fe84231a4e35242d192ac9b171a542e48f08988f02bc2fc8d19178e34d4019858700220d1c27a8d510d0a311c69c86970b6645cc45188a122c645e432f83d1259e108c69385a30c6a1b2438385b309fa0d3c3a486570cba172c12c8d2900c607ca627c7490cad311e34287d58b0e30d48b188a30fa92f1e68c80110322064c8be8d27259e45e44518193032245f469385892455292634285da9307111c03f49819302172c2e48e3893033b6c2e68e329237015c1f548d58bf2479a432c1c9039608623ddc18f11e223cc0d688fc8e3f391472485b78b4217ba008c0111c9a16dc38f87bb07f634b23ddc04107e6391238fc0111c9a16dc48d80251ad2141c27a871f008200fc01e857d1c8a37fc6da8e4908a630d421788650f76075c8d38e3f030a2354085809315c923560498a488e3f004472685b712360094696805700f21c7c46a8e3e9237161c2c48e45009a37fa46ac8d50e2a397246ac2ff115221862d885d88e3f0bfc45487c722f21c7c46a8e448e3f01340258dff234e36d22dbc5b70022393405786731c8a0fcc2be8d2d00ae161c6b480330e3e12246eb83d28e3f16dc0088e4d015e19cc7228d690e3e39641f9857d1a5a015c2d98033226a01e238fce4d0ce639142c38d69006606441f987211c7e15f469688bf02be05c40918db48afb063c20989d48af706440c9857b0af919ce2d084050bdf111c1ee45b7815e00447268193032216dc011856b0af20d1c1ac81c9049a072c70e85b50bde39241fb81c90396086c0c7840d13a917be7248d690a0e13d4722845307fa407c33186388b6f39240088e4d1ad202bc28384f5031e0f142b485771c8a114c61a83fd085e16cc8b18927128a228c2db86630d0618d4730874518c639622dbcc3510c2211c21783fd035e11ba008cd690a0e064427a8193002216dc01183c51c8a17bc7248453085e0fc44d2841501e517be0c98191002216dc01180af0d420f1472285770b2e0d641a3834f09ea0d54208871d0e461c4439386c91cba38fc31b824d040e4d5470e82f905ba262a2dbc0af0b2e0d641a384f5039215e412685b70d4218dc0ecc71d03b116de00880af0b2e35a428384f51c9216dc7228453085e26ca2dbc1c91bfe0d1c1aa88c7081636d495284a31cb20b3c15a8195123515ce16e89828ac306440c9857283a715b431e401183a639146b48359069e00442e185c71caa387413c85611a5a00f4339456180c6064c0c783f522da4d72008c1d31c8a00940088013015e0d54281871f009237fc0e285950bde395438e87110e4e3ecc72c8e5d1c7e17cc35885b7244a1eec2b0471f815e17bc0e986739caa36d4722834709fa0d3c27a83550a061c7439187110e4e39642568e610e8e397471f82cb09161d4c1598c4683a702bc1ac8347009a0104025824d03a6134472485ef0bda39546da8dff068e13f41a783550e3a396416787230e220ad473087471cba19cc3a98c4e8bdf004400983550a0617162fc8fb289a30d1c27a86a1088e1c7431d81d98e461b220e9cdb51a5a063c2d685c70b8a387472e80550fc6377c08484af042e05fc91d82d3107a204c42f83ec821306441a78355031e05540ae817f05f102be05781091ca235a40e98e45009a010401281d91c9a37fc0ea880705fe34b402b91d683b301346b4804b068e0d641298dff1ca208f46da834709ea0d5438e872307c639641678e61056a1cec5d341d3821235a472880af0b1a10cc0e9823d1bfe00fc696802507ea0f4442e88650cbe1f3c0248db5007e34b40c7807d02be058c0b88ddf1c7e48ec10182d3107a38720e9c4f50a0e0f2c22c81091ad2394421980af068e0d6412981d3007e012469681d903c22e720eccdb509a20fd45e041d389ea141c1e58459021235a47288433015e00941a3835904a6074c6968dff086616340ea880710c60fd41e841d3953200f40ca8db4821302bc1a3835904a6141c27a85ef1af6074c22c8e8b0e3e350401f934d011e04246d080e51d4610bc1f88bc0821300fc7088595038a00f46e38025013601740ca80b501161f443eb89cb0012201c08481d892b7063c4ea471f8bde02bc0e98e8b1af6009438f8e1100922604758895b0802064c0c780570b6601e417f80df225a22a471792b704ea3b124c0ce8b07ea3a2c6e393570f8e458c447871d1d911c7e0d0880705fe015c1fa807883a70094026804100964d347088d411b8e074c012805724e5014e029816300ed074e6bd87c722f246cc96781d30b263ac4739871f1d9117d604d80b68bdf02bc04680f30bde0d1c1ac8253015e17d411d850709ea26041e5843308b2063c5948a99068e0d3c0d781ad17922ecc2aa83be93030d1c1ac8253015e17bc04685f51a6a012c68f823b032a2a6a2fac0251a32010401f803d1ade4d346b089811aee1c746ac8d611ade0d1c27a83550a06360c16784ad0be926062c693588fab16cc2eb45ef8faa17bc0578025068e0d6412984f5106235dc4c083f507f235bc6b9804d0d364d3438e872307c6360c5e38d8a930300944188d7700ae01e43e3916322f237346b0858f130137360128191032645f40248d6f1ab2223c38e8d8293034d348d98d608fab) (ReplayFast.packedGroup 6 0x2e3e7038d971c4608dc12d8b8e97d3244c1a383591272093447a804b002202bc5f486a5197636fc6c883f71baf0fc47434dbf8322064c020802312ae364604c895a92af0d1c1aa83ef07ee4ba470684a3094a08dc75c8dc3059e0ad44ab4cbb815e0d1c1ac8939049a2622352c359069e1a925f4c191068e0d540c98d651ac232ec8da804100462fa46bb88c7249a35646c182cf056a261a5f4c5c100c6064c0c783f717d23b3265dc191068e13d40c98cbb1ade168402083dd07c2008c1f78579102a18f431c8d7f0d2a437a65dc5c100c6064c0c783f1102a35fc9548d770d0e45cc5f4c8a10cbe49940f94913868e0d6449c824d11ea0044057850709ea0f142b4857708a618e433189131ade35941f885c1102a35fc9548cbb1aed244e1a383591272093428384f5078a114c00988f5009600449af8913174f08dc7034b9d84b625ea49cc8f5032606448be850709ea114c0258011031e24e46b783f1134b02644ea493b921224c40d5894a9273064c0c881c9007e008c8be8913041e0d1c1a7818f0772399c1d68941124602540d587ba922710bc1f88099134923d60258191032623d48be8e83031e2e7247acd73009600441ac8191068e064c0c7824d011208dc046809511ea008c49d8915035623da47ac18f1272244c0d588f4974b093431c4b9d8426026474f8a4987e627524ffc5c123f126262cb85f90d26076431b497f80f21f1c8b1897e8097012c07944698cee11a24bfc3d112d715648fc480f8d961b22055c3ff01551ace365823287ab01e48f1924a82130154937924a815706848b0880e80971acc1ea8d3d002235dc08480af06b206441a3834f032602ac13c81cb00963ad42dc8d3d004e3a1c1fa91f892ab064402482bf03060482055c6b307aa34f40848eb51aee00444aa81cb01563a1c1fa8c4726d63672055c0111aee02bc1ac8191068e064c025c3c50b4245f42238023049a012c0558107880a375a055cdc31c1a08dc0e28057004e0d1c1aa8eb9059e164c15a8a1d243a2e7454981070ffe02ac004495582121acc1ea8eb50b7234f402b80111aee009c0c881931c5609740f9881305fe01e41fa8e8722fa086a3f1cd651c66311c6c846bf87ea399a1eac3d501d11a9613c936a89a3009c0168d6e87ab0d1c1ac83d5049a04240c98359069e063c06f820704f10f5608480af09a20f5435f85f100220d641a7818f0d4a09e4103820b0fc61c8c23a89d5031e25fc4aa823710c622665dd8a97035e2c9a431c3ad076639fa3f1c347069e0ee235fc0af0d4217ce0ec863a895b16e48fc43d58212351468c801106b20d3c1ea8d2904f216ec9b589ff1a350f560088109015e165c3508d1903b218ec31b85f3032606442bc857700460f546a2820b1a3200441038d27046e1c5c3f1448ba35202da1eacd351a8a122c21185b90416081c6988d490b2200cc1a383551a4e0b240e28237056248745d387ff100e226443186bf07a9122e69a8d490b2235141ac8347069e13d41aa85031a5209e412e936b1a36016c4b580490422347c25682cb091634c24b5cd291a4e4874893924a8917122c1598be88fc734c41a3834f1aa20eec33a8ba4821302bc2fc8697021225ac3f141d9868e13d40ec49838056009c6b0496b8b2e18dc2e1834709fa0d3c27a86570f0a1b2438287488fc702bc08489830d6600446bb8d3d1d0e009c3f18e0d0342165440382ff07ea119c88480551b3a25ac71547e38bf226242d1807f031e11c44ea4109815e1acc0088359068e09345248dbf1aee08d42fc8989004e064c0c8917d1d0e168c02b8e930b5a15842e485cb00923af47158dc30fc601e46f587c5021246dc257891a9d27009c34b85f91d263af42de80570322063c03c87c50f9246dc8ea865b248a246c12c8deb095e0a240aa817f075a39b2749c057004e1a5c2fc834709ea1c343838eb90d92164431a84231dbd36fe38880af0d2e17e427e834f1b7e1c8c3a44e598b7a47e26dfc5c30cad292600886b3015e17e41a38359049a262469e85f112b526260c9819122fa07241a3834f06aa140c5248d3d0b86081c10887230e223ecc6948d3105f20eec6a889891a9929261fa81c9068e0d3c1aa85031d0e170c10382110e461c447d98e231cce0be41dd8e9b1d2e262616e83af13111ace057835903220d1c0c986b31cb236fc524917d049a260a6dfc6b31b7e0fdc69c4dbf87f61aca029c0531b7d396635983fb1cb2004468c8d451a4e19c42d7858926a24b3a72cc6b30322064c8be8a4987f621a61f98d348d6721a400886b31cb2009c0c9819122fa015c03c82ff11523b1491585851d261c645248e9a9d8b21a43598e59004e4d6a72cc193032245f46b7802d1b151ace43486b31ac22f1e0158d8a930716844c146b380222f1c43480270b66015c88f807905fe22a44ad84050d66381a6ebc4a307b12f1e00888691bae35cc3438bc69c7f105c4ea4dd790d237360138d8b8b6647e25e3c19103262f1c2d9805722fa35bc01692b122e52f1e6b08057258921a60088d1910d235146238d1b178e34d46c58d449b6b018c45c4d8b8b5e17440c88193031e4adc45091b707d20f9403084af1a4605540ae862301bd311e04d8fea90d302bc6238bc71a6a346400886950bf217440c9818f0b66362c6a688691b6a037c9418d1b0b96017492283eb1a46))))) (q (q (q (ReplayFast.packedGroup 6 0x2ae4ab8d41004e233c68b81891c2202ac75884030b1225d47178055254601e488f8ed092eb233c6d080a912c301b405740ab9c2202ac745896112e3255c4b1c3f91a8125860c7840b13a902ae4ab8d41004e02ac728495980aa01e24abc8cf1b4202a403280ae919f255c6a0845d0a0e13d4054845712b22584745818f010a275446783f71d61258621783f1010a32d24acc9571a82117428384f50152115c0c8819312c23a2c21789b312b12586054835903220d1c0c9891322fa24a44d98255016625824acc9b515e2008c01e81951b8d255e062845d015201cc07645dd8bba2d3c0d58a3a8bbb06dc0d689f087a317741e8495595e206b45af49538b06175a48bc06d01bd201e7248ea72496389a3ebc51f06e61d02389c1350dce37da2fac3fd07e6365a2a4ce490a9239822bdc95d051507567178def1ce63a8c2e083f923c9024e2bd85ed0022012c68d806d1a5201ac691857b03aa084469882db1a3234b40498d4104760d1c1ac825306aa0d3c17b80d717162ec414283b917550756008804b1a3601b42bd80931a823464694806b1a46349c10b81d50ffe197c41e82e50e263532049c57b0022012c68d806d1a5201ac6968359069e1f5c2fa8d4504f2097433a80930e1635423ebc57b0022012c68d806d1a5217040358d231a3234b4027834f06aa1f5c11b8d27042234c417b82db0bea34a46968359069e351413c825d24da2fe41d7869f1aa11f5e008804b1a3601b46948d2d009e17bc6a285f58af6171400845ef84ba473c92545c58032006c1aa85030b8617122bdc0f30022012c68d806d1a5234b468c85ef04ba351412c8d3d00d6348c0058359068e063c2bd82531a8208ec33e85f513aa21a43eb84770546086a3ebcaa30436087c0ca89551a3d17d60c7847b08f22cbc55181af17b515ee2bd85f90d2e222c32d85c91a9917be68d806d00d6087c06b8715012515ee1fb88690ce634e2049cd231a5213f41a783550a06353418084bd09660b945fa404b818a03a2008c04b013202bc025809300220d641a3834f031e17bc2fa824d03be0774315861f039208142b0857b0afe03943eb45f58bde02bc0258093002206440c985f5039200fc10280230ac20d641a7818f01ca11dc3ebc47504ee4a0c6d1897d0fab24640d7893c8beb17bc02580930022063c3ea89d50bea255c11b80e51b1e026c1f9805d1c1a08346fe85c11c1117d60088423015e012c04983fd1c0e2e9c072803106b20d3c6cb85f50fae201c9678e87041a09dc711825b171d174e01c85950ba606823eac04b0126063c4ea87d501ca35542f780af07fa00441a3834f011a11dc2b092831afe102412f82151ada0ee41d68bfe8fab02bc025809307fa0d641a780e504ee083420445ef809602342f74409881235ba2f7c191032617bc2b5c5690ad6008a2f7c0af0096024c1ac8191068e064c2f780230aee1f54350821317491f563ea8193032217bc0118577015e012c04983fd00220d1c1a7891700fe18e43518953041208141dd8959174e08dc7068e031c320fcc1d7899292b3218c4ac495386b20d3c13c80e51b4624644a980b312ed245e0c981910bde008c2b080af0096024c1fe801106b20d1c1a7824d040a245c4b88e2312c609e44ba8e8e922f0d641a789171c560d641a782791d6a25d612e897a92e30d641a7897104f203946d183f312e525c62b0896386b20d3c48bc69701ca09dc94147d5832606442f780230aee02bc025809307fa0d641a3818f1ade245c12682130fa9245e1fe8d6f031e18e435087d5949235da2f7c0af0096024c1fe801106b20d1c1a781c9039615e4126863900fe1a8413c80e51b46254c4b8891712ea2e9c059840987e635da1fec5a1008210242f742018f3a0efa049c04b0402024c1fe820d1d3d0ff602582010396244c0498e830b0e35cc05789630bf2141c27a845300220d640c88347032608141268089243a45e4451808d004615a431c83f30b66198c8b94093809608040e589130022024c106820507fa3a1c706842f006608dc2ca91b307e2174e8b083d087fb1a1c1fb87d51c0e16cc96785890ba5024e02582010396244c6b78011031e083410482051aee35b46b083fd17d2024c4ea4be98072161c1fe81910b6640ec451916322f20f4c0eb91a709120a9c0948d5892c7012c10081cb122600440c88be9041208146c889631ac235dc6bf8d6f1ada00e42c483fd256e228c8b1917907a6075c8d38489054e356401e812892c7004402582010396244c5f482051b220d1c1ac824d0a0e13d42298dbf12c62e9c1fe8cba92c7012c10081cb068e0d64102824d011a258a6dfce0d1d0e08dc2178bc49b2335cc7418ea71d3e02240d085af0ce2161c9a849638322064c4b14cbb846e10bc7068e151f0e11a25f4c04b041a08025d3cba71add12460878490971f02344a94957811a4d7a49cc5f924d1244e0c88193078a010401148f58f0a1b22100c04b00220d640c8834f0326244c5f48277040235946aa825b12f202340114201869e0d645f482770a0e244c1a38939049a23d40258011015e13d44ab8cbb08a62e3c2178d91040208dc0478bc0840337f41008d8f0b82026c12d92a09b2306440c989b3004532ee1a7835904ee255c0c881930082008c04c89a692af06440c983f1171e01042b080230af2255c93c8da312f1) (ReplayFast.packedGroup 6 0xfa42ac85b923663852256c04b00e212b40058011031e02f405f85f30bd627522f9c5f3009521ee0dd81b513911c4e0c78a2b13da291c3898a3e8f9b06bc4e944ad8016004402381370d42112c0ec80bd0c75058e2568e32826f0fd41fc8e82823b002c00880451f0101c608e83fb023a01c402583ef0dca0fd4743411d82c601c409b80730096064c0c7811d1c1a092c02280c3089638fa08ec057026e3a1c3e680431b86165402b802d00f204743e38e6d22c6223c3908eb88f9b04dc7438595005a064c03c89570f8e08d48b19299018504de025819103260f142d08047089e0f8406182350496383401587cd1c56072c011804f00da01bc03c8d9d1bd61f1c3e29179236e46cc2ae92450b263ad475e8981026d1f36015805500f21f1c8bc91b30b26128c75c449d8186092c10d416380e201cc025818f1b160094016802b0052127422e81630326030c1258e071b5e168425283e0893b01cc0258193093a030c12587cd0ce6381a3ecc87b0e1346e41f4449d8896113c74143d58496030a0b1c9d5089e105a038c04b002201c4036816312fa0f546b291d11c650f56008807100da058c025897d07aa01ac02785b5093a009c6b48d5d0fb235fc6da91e50b0a35b43848d82893b16d48fc43d58022013c7268d771c563ad401383d482c7012c4be8011009e01c4036806b009617e424e81631b9a1f6406b80ae82c735dc7158deb004e170444580791d7a1f140b180ae8fb335dc6ae8d651b0e0fec445449d80961a5c5f040718022013c03883fb0b66127403791a10b660fec6aa9255128d12761fd849d004e35a46aa902b1ac912761fd8d8a80e30044027800b009639346bb8d9d004e25dc03c87c50cbe01c46f5806f1c5617044464071809639346ce8d770022002c4bb8c471d6a17e4027802700f21f148db89830b46006c039812d248a01c475e85cb23ce127412c86ed0cc11276025800b12ee013c01380790f8a1f6424e49839306012c4be8d8b002201cc10d81ff00de013c4c1804b12fa01e43e291b70f8e45e400c8e4d1c1a35dc6ce8deb0342119c62392451d0e164c75a8ebd026f04dc75c497d8022002c1fd897792ee0fe474f497787f60fd43398e8692eb363c2ae8e148b7716ec92581f304ca36524a3c07d2212251a4b8c4470545258e2fc8693251d1f8e3f18e1c92c3010c075494b8e421c94364494782ce3572489cdd71d3d15e64a381ad125515ae2b581ad036a24c22b5c923035e267a283c941122206ec4a5419f83562aaa0c4c191032615aa08ac191032615dc2bc8022815f172432d40ab87de01e2025c04b01563a8c05784111d6102be02580ab1d4602bc2098d40815f012c05785b3022a3a2a0b1c2590a0d04561f79250815f012c05584051d45012e0558ea3015e002c0c48e8b12b6012c6d0806500d635046f783fb1d62498c2cd88c724b635ec9528dc71d92067c013848901ee058c7088593056a04520cfc8c724c60d641a383550422094c165880a8097244c0c48e8b015e002c0558ea30106012c931819f0b52086a025c0af0106012a489c95b03123a2c057804f01563a8c034806f1a8237bc1fd8eb124c6231c92d8d7b1b8e3b240138163040e287470845078cbe07ca0c4c18f13aa06241fa8d40831302bc005806500ce36841f98eb1042637bc0558ea30312039c6bd41899c2206441a383550312371c0c081230242129c39382c88313462c72840af831202ba083c5a5020d06260c48eb101563a8c1ac8191068e064c0c780e71a8227542008e8b22fa011c224896083ab0fd41f4418981563a8c0c48d41031e00449318e8b07ea27520c4c0e7002102ae283818f134a07546d0850701560624708834706aa063c1fb8eb1249a231c76482cf1b8e0ad459d89870336244c0338dee8a0f075422e80f08157062422e84f50a0e11440ea80ab1af603c41ac8347032600ec4b0c24f0185255e2ca8039119f476c8d941d59ca2062470880ab1af611741ac8347049e03846a081d50322064c0c783f913aa233c71781cb00da008c02380431d16105c6e38595023a082c73948cf815635ec22e835903120d1c12780e11a820fe40c789d51c2200ac28384f50326018c2e0912d00f2002c17f80c3115211442058ecd1d61075627a819300264d1c0614189815635ec0c88193031238bc46781d522fa3a2c03185c112ae03846a0802d2259255e0558d7b032601140c881d51ca2072401181891c5e0d641a78da104ee2e720eac1d51bde258472841d5919e0624717812d03aa36844ab8e5083ab39440328d41025a0624717804f119e11740c781d511163b3c4b8896313a925c60b3807c92c7062471788cf12c6170417f88a908163ac438486870bae16147644963809e233c0c4845d031e39444b080831a8207544ea8211082d258646781891c5e01ac8158da092af0d641a780c504b601c413b80851809233e4b183f704263ac20c4c191032606244678d4100d245f41f88e8a919f0fe40c4c189009e01a40378d411bde080c1038e731d6205ac2d991c8831302ac6bd8045039211740c8819322fa008c4d48205040e105a055c0a9119e36844b880ab12c238ba055c0ab12ae35044678da108ba02a40c48eb1015e01540f7806b042207520c4c9571a82009c02a80790f8e458c055845d0a0e13d40548457186a3a2c15184cf2599)) (q (ReplayFast.packedGroup 6 0x16c37445f78e5e17da352c165234915f61c7857c889b0df422646a180c643fa34fc5170e7d17d61bc9310806f00dc447417780ce05da2f9c061248917161cc8fb482eb168c0ba45bb809a202a2dbc399267516560fb92228afb14dc82645618de21bec30b45598a7a0e843a444e78f1a0bca171d1190eb61d5c27382e3108515261a68341049d13f63d0916a84c70e7413144d18712191c14288de895b15141d38748893b05041cf82f6889b1b5c263444b86f20e641de443fa2422752204c37b24264b72203c06d24290f5631983c284170e94328876483b31bcc946419f874e151417987490c9a4a320bac045049607b20b1c43f089a14220aec59f11a904de41781a6823b00ac2c488be822b010c94392d281db01548bd409380ce03e40ba8158810f0ad40eb407380c6487a032c2db03e9014e2238634804b01ac06f40198032012c0c78025010e014c04986e510d22752029c087004a012c03980530106004437280650322064c4d389a9004501961fb83f31d05014e043802500a6012c1fe80e7002201940768e4507e615f2032c065031e17d44ea40ed80ce01a42d9818f13aa0fcc2048e2301da3792043c0530032393469e808701ce00446bb806900ca019c7158d9d1bd604262e080ed8136066c064408780a6006469e80250096020c0c780110dca244c4ea402581320092039c00b00760042012c08700a600640258193012634f4012841700e6011c227849c804b16cc00c809307de012c0c98405089634d40718d1b00ba009406182350496349c3848038804b006404980e31a36161c025844b1a5a0fbc1ac834f004a010c02280bd1a3e349c31d80ed1a92167c3a2807f1aa2351413e868504be3042076c88f056a461a043c47b0032026402980930096105c2d08047089e133c1f040739a7a16cc0e583ef009606440c98417078a1684023844f00460f84061804f094a08d41258d1f1a4e00d43ec40718b82018c32f91f303e5014e2f88019068e13f41a7835500a601c410381d90e3a083410587110e460b246968d491a4e3544698874907760ac41d78c2d18621dbc617407180a6012c27e834f00e217e42e187110e46313a038c08700160064039804f0106006402581930126351469486e5249634d4038880d089645e406182350496349c01cc0390b2a46ca043c011010e00ec08e40878096004437280530b2e006408a81d90e4618d422580ec80e70d641a7827906aa140c6968e551c3a1f8c03980110d4a00ec6ca81150ac209944bc897b1f6501ce0318e55031e01940338d950b76377c1328813166a217c04383ed02622852029c04b0d261a7c350801900a60044372807301db1a940768e491caa38747228d9500c60fc444e40ed8d4a0d641a78279002206441a3819300e2368c01d83bf042a218c4b6896f004501ce1068d2d068e0d3c69c8d511a6a0fc41058d3107760ebc63d405380961a4c350869f0cc600641ac834f00a61b94039806900da34b469c8d451a6a346c13e83f104be3012039c0731c92387472283f10a92232a039c08300e334e46a28d351a520fc440a405380961a8400c91df0125006602583550a0601c4256801907de014c0e585c700e61a8409b83c520424ba430b84a30e2208ca039c04b095a00640388053021216dc2cb807309fa0d3c0ec820b0e221dac07681fb00da01bc07484fd0e22140c25e8347069e1c8c1dd83ef0dca04dc35f844b08fe135c43181730e2503b61f78011022a03b2084c3ef0b2e17e434985c503b20044076c6350dca112c09b4053809601c403980530b8a2624446801080a7012c256801901da16dc0b1825d00a503b61fa83f91c4619cc7134053809600641f7807100e6042409b86e5118e004402780ed00d6057440982ff00a6009c0148d5882bb0fe4403405387f2014c6f44109809612b400c81630b6e01c4203815d07ea388c1ac834f04f204240c7819f1669058e1fa83f91d1e19cc753401980e20064013802902c613444638d5882c7012c0388019005600b40b18e0708161b920b1c04b00e212b400c8029005a015c2db859703220d3c0c981c9049607b410382110186113c6dd8e231cce170481591e51b2e37940359115004605cc0bc87ba82bb00ac0168193080e1344703844b07a900662ac801900ae12b40388163040e057403c87c5236e25d402b80790f8e458c025819323f217cc2dc82350186108c22792271d1d057602b8193031e01b406f80790f8a46dc8fc83e70b7212bc0c8818f0e223b6c9228df103ee05722acc019009601c42cb85f90d26156431a86370846113c11a824b0e3e015c4bf8e068e3f015c03c87c722f225ac8d9455983b201c2233c01b23e10066008804b00e2119c2ac806b00da00642cb85c3003617e42bf869300ae01e43e291b70cbe196c32b825921fe376c92286ed1c7115662e185f90d260d641a791af002200642cb85c3003617e42bf869306aa140c2ac82330d96081c8f586368ab300642cb85c30036258a233c05700f21f148db865f0b6e01c44a3871f23f215642dc8d7f08ce081c4ba4947802201b40b147e38b721704719471f8fc6368c87f416393fe058a2dbc04b0b6e01c4388807108163914016804b095a1c7c72c8e5c8b6f12b438f895a880f101c2db471f87de0fd41fc871e911b1c9c12582168be71f1c3e29179236e) (ReplayFast.packedGroup 6 0x6547b24eb185460f643b385a505993a9e2cc859d05913a8e2cd92a485d30e3c97282e89d3f144c287850d15e53a6e2958450950307245404e97817e008a0e9c56303a53a4e28885130a1e2bea24fc49f20b53a3e28885130a1a2c3a540c1cb042d1f3643d87cd10f627b40dc8a8090f706f443d47cd83661f32745c5a107b10f862d083e0978310cc5e042bd86ca0d8c1b38aa485730af415c429b8536046c0814e878a22143c5b14e83804e20c2447c015111d14e619280950bc6258a0cec539026a067236cc6cd0db1206698288190e11362e04a80f08a5314a46c54e7f965a06ac5054e738e1245244054e6d970606ac58f4e67a2921d02730c2931c0d258e0fe821e825f04bc4b1414b864607dc0a582629cbb01bc8b84e598b7607b42d184509cab0bc41ae49a9865e26a2271c3a7173a09fc0ac42f185e2138a728c6791e5d179e2a283a70bcd36761cd8d9c9c8b18bc412c6d3098d138e07f84e28d730cb40f08091042d138e35c81ce84db0a4c1b5818b044a0e2c136883f1046209427187eb111220e40cb823f055e0b9a28cc36b0a32409271fc18b031a2a2271cc4d913a9216642c857c9c670d9c182869f1c5f44c48de4e2b844a35a2155cbf910b50aa60c582a90556065a3aec38f0eb92c2e0858b0a9c4f059480c4dbf86f20e546df4e2386f236ea70ec26520bd0ade1b082b68b2b37a461f429f853e165270ccbed060a2fda70ac3670e8138468aa87429c1b1bbc37c86169c1312ec380448d89020f342464e07844a0da43d7474386da1d0a701c5630b4634e22cac3230b29334e8ab85f90cb12f6e8a683de92a7254c66a8bdd0c1e343a4a9cbdb0c16254a5edccd317b50f561bf83d4825f04bc530480f86fe203a6fec1df049937de1bf835c9be3040428445e782fa069a2f0c5e70bc137be19c85ed043d37ae1bb928090970e2c4254de9860a31a26f2c38f240e0ba26efc70d0e3208ca63fc6c30a2e043c63f4ddb866a4bd23aec5370eb9375e1918377261d2c2e0878b0a9b9b0db44054dc7a2961a7a6e1c1dd012208826dfc79d247936ee29490de9b6b33d4607864719e119662b186589b5f0e648a24da386ee48026d0c133067536761bb83be9b2f0e141c48c789b2b0c8c17c462d8a5618b2241c2190906087a316c62d1b231b4c15243c38a560f0c364861b0c5a40726c7c34305f5362e36a82a49b0f19043c282f290671e145ce42ab855e0aac7f6823e85530da4154433f90660cfa156c2ad047d360e2f8821e9ae735cc1314d7f87421bdc3c887489af70e543c886f720a935de3ca920e9ae70d4c2ca4d6f863641026b6c78d173909c61ae80a184e202826b4c38b0c8e14dc85e42a98fd21fbc421881b0551120e01f84e885530cf4154823e86770e3c37392090af909be15086cd090509ae137833b04d5359628f811125fd1b6636c857e90c70df4879424186c60902329c65310c535862c481d69abb002c0914d59859601241644879886a21e49804d5586ea47d26a8cd4b0e76350a669c61119a504be099812f16f1313e2ef8c4e9a9b48b41224d498b4618da6a2c1f904f51d76373875c91eb15b431b414d829a051c011489d8e6a2272300c37d0dae23d2050c0a10c0135061d0930a9a7b14dc6744d398432088403491709a6b00f40914d318a56189c1f142e38722208417149a7823e269a696c791173934a62e391709a4f0e44323826c9a470e648904d1f8a4e114268dc39b0f2a0eea68cc5ed0d5d345e1cc9142997719343b24c718a8a44e2627c5cd0e51311e2b885770cad30d62e58658985f1af4164495b890a1bbc367895a985b0bcc3878868980b069c035912097f3234488c857c82a7019c0a945e18bc215fa5e4c2d517912fd6471857c97d3121c28442bb85760d725f0c8370fd12f261c582dd04c2413a5d8c2990dee0be25d3c487029d2e96033815883d307a42044b9d8dee12b25c7c5370e112e2e15f824c8eaf18943ab406d8a8a0e9c0364b3b8a8a0bcc25681a722421904371812d018a44ba524c20504ed28760f782fc93ff0df43cc817e936b0d941b18aa0936718a43cc844c93531b6c0f182cc833f0bcc324819e934f078416649a583de2626062826682ff189c1e1411982fe069a089c5ed0d59001608c80050225261e32882f29307234c970498189da4bb24bfc737045a0d724bec37b03d21b6c16442e385c609a23f2c13f0fc925ee30682250481237e11288de92f31e343db497791a61d024b6c0dd12d925d60e882c691c3151489548978a5a1422036c89700da23824b7c5632539232e1a9834506b2232a4b6c0db004525ae0d3913b02b1258e5198c7102622d224adc29d0465255e0fb82f892a718345e44947853a1b3c8c949138db61ca246fd3070fd1232e8a08fe706b922fe1c3838517ed227614e835c87c3011c1f0488f803a0562446c4ad015e0bca15cc2b906b921a62a283a70ed5218e32a857e90c3206c997480b8c164c32403c64104d11f8e14c86be8fb31bc437d857e8f77076c110475786f607a43a2c229049d192e325864f0afd1cfe1c892d68e5f0dcc92e44d18eee1342039c3f700e513862da8952884b1384212471f87ee487a389c3f325951c261c892f28dd314c488e45938b0a2182043c593010d075602b81d489230db424843bd86f20ef235fc37b25b90bae07f82ea80b7))) (q (q (ReplayFast.packedGroup 6 0x140425e923f249a122425281391cfa38ec6fc8dd10d4a3b8a09cc34906ae0b2c2d9835105ee1b047108de31b7239ec17284b301ee04e4610810b15951b062d986c11bba36cc71b82df09660acc61046c185ba1b046fa8dad0b0a0acc35888bd10791b067bc8811109212cc16e8731208e31cc61086eb0d82373a460cde71c4a39a47238f7905b605a4933485d8b0a175241dc7cd118a20ec0d881ab15b920ee5a981b715111bee72b866d1cc900fe102820f029207c41f786fb107648fc25d84a5007d20ee033835106ae22ac0be84bb10760be48b783f306920d441dc835705f23a647128e691c8e36f416e885c8df70d441ab86fb05f2024c0be8157007e20ec455c3f707e63a1241dc4fb06a20394890403f8b660fbc01f835b06920d5c2d4923f07ba493424482cb03da0304129860507fa0fdc75685831cd632a47148dc11d560b7435892c3056622f237dc5b307de1cd439983f307ee1bec89887011c8e3894169870d0e0e20f474e85830cbe1a1482146fb8df617242b1803f06b60d241ab80930e1a1c1c16581ed046a160c41d8e471c960ff492c8252907716cc37e85d5114a475414783ad1c4239e489a85ee8b07160c2c2842d1d560ff476547b3851620ac8ea865f114a1a842ea85851c6d1bf634286711dc107c60a4820f040a084c1ad834906a20d5c7378e2d1c9e018c2e081f10dfa0b4c16e8ebf0f66172413c8eb704ba492c409885f23c2024c6e2870d0e0e0eec7618ebb05960ebc1598be48f671cd43998e088dfb38b441e880d00ce018c0e38e6f007e13ec1a8835710760be437d86fd22623a241f88ea102fa03940738d9f224235e40aa809b00661eca41dce2d107a20448bf8e4f075a0c44186815f02de0a9c6e2809301f2130409341f184260814716820f1cde37b444082db102245fc7278e6f075a05a418841498292084c41d865f041e39bc1028e2d1c9e07c46f691b70e66018c350883d20b6492c12c82d31b2612bc9298eb683e31cdc399805f23ba0b6c92585ad03e244bc75b4149907646dc32f820f040a0d441ab88c102920bdc8a2914b1bc645544558df8a2ab1ccc03186a120b6492c12c84af24a637ca8a5c5b50e6e1ccc02f91dd248e07cc9258e791cfa09648995145840a052441d91b71bba450e2d9806107d105262d981489b270b4c41d91b7041e0d241a887331b2639f41dc905b0dce05f404c8c8114a206dc5774d939076197c8db820f06920d442df83b9075a416c25780931ba205bc8a141498292480c41d414980c60814107883b118200fc0e4814900ba364c89a834906a20ee41d6809913aa264c068814c829301746c9913506920d441dc83ad0292450e04a8099146d050e4ea8c81146e1b9c0a18c7c8293019c0af816f1b66024c8b78099132603440a4513580c63882654c0631c511cf635e86050e7923066548e1e91570b7441e483b840a084c450883b1c9e387c2da8c631cb617642c3924d1c8d20ee450820f040a084c1a88357118239bc716806310761b8c44582dd0b7e0be46f6881302fa217c82d84af01263714737834906a20ee442ec3ad02de28aa41dc213040a083c45088c11c5a1704031803f03923afc89a81f31026217c82d84af10ba17248988e89228620ea42ece2d102a3ada41dc7370e6a0d4439983570e0215fc16982f7004239bc42e883b06920d44386870702fa0eec7618ebb075e00dc4c9830d1b8a133c45551438426081410788a1118244d475f8e6f1056168c759870d24e23b0a89ac2131d7e081471687370e66096412e8eb72267172433051318e6e1cd40e483c50b5215fa897c2590cc139de4588c631d95230673b88c10b66318c8798e950bb61a1438c8e9ca24f176c331865c918300fc39b873503920f142d4857f0b5a172446088b11c62176c1fe86871c51230603188c11cfa49342c98e7a918322c4631840d249a0f747658ee3088e23043438eaa9cef16cc8c688b11d8e43cc74883fd16ba3aa2735ce7707fa39aa2c6ce8908df0fd469f442d8b0e161474a43d1885a16341e8846e8073170402d912700711e8e1bc87a2a25b0f045da511f807e0862884c239236543fe3b48508a1eb048c98c81288eb31de43ac50f38b0e0fcc9154961807a258286fc1a713a942f61be852525f1417e1bd913312fe196a82dc5c123d941563be876f1931413e85683b121e941361d381a6a0770dd475e83ba9abb005c6ae502586f2131a3d1c7a30d9136861498da0a03f0de43d183bea03b0ddc7f94ec58dae3b127f6c28707693fae3138f869fcf0c141da4e238f3a388a7d9c3a50ec93e263cc83d49f0f1e64294461b8c364612766c72d044a482c38448d78d3e1b0c46b4e4587f63b325d8c31917610e361bf8e44833b0e340ce4d3d8a6634f24d3c32d134d021e01a80869f030ddc7c44f6586b20064302834704a50c3e031830e84e714ec1394f09871e42f22c5c06b0b153b7e2f18fb28273018c09c4bf1871e2fc2479cedf122206e44794edf835e06cc4784edb951e06e44fd41e98b3207a25fdc389070e0e145fd494183662502768c5471da125de1b38976802b005400580c29da315ac4a081bb12212df629985350a622df21f0c44f07c13b3e1f98f189d9b0fd48404ddf87ea429214ec29d1bbd3b2678883f31e193b161be83e29d7b0d2c1a082c89d7303f40914eb59fa2) (ReplayFast.packedGroup 6 0xe1fd800310de1f3c03e400380a23a542d3804d1c8e0fec2d9805700aa379c0a48d71030622a417f807b005236f4162800283071cdc39888b10bb63a34331824a82930fec39a8733004e01f441882ff1d1a22a42ed918d0cc63a4462388d480f31cd439985cd05ea1c0202ac5f30e0e3a62028c3fb0b66015c37d404d807e05240f980511a5601347128401005a1c8471b87151c76164c45188a922c60bfc0f88037091236cc02482bf0306049c07c8fa31bb9013601f80511a56052470f81f30b520134714840524b225c46b38e831c6101363908e370b0a0fec02b9131009a1c7c8e98e35114222a42e491b705fe38ec2f9807900fa3774014815f1b660afc252921a80a3014401f82c11a6e0154450865f029234bc031924b1a8e1a8412c832f04221ccc32e872501da1abc0ba80f28583014401f81491a5e07cc02a88a10cbe460468e80632496351c350825905ee17246a792471a4a01ac19c88a322c6161c1f9830f01f21c8469082c11a950bde39b87330cc10b061f9803684f31cdc39886630d0e19f469d80531a850156028803f00aa34dc2d48d2f03e616d439b873104f2495c2ed8d430cc61a1c31a84471a7509e6028803f00aa34dc0a48d2f03e616d41f782790baa16143908d4a84f31a1c33e8d3b12e2350a02ad0f303e501460a4872103e6015421681f300a2197c45091ee8497092c6a4405583e60fec028865f11420524390805523fa396a02ac14903e6014440982ff0cbe22841fd872100aa4aec23781f3029248ac2ed85850d0e17c40768eaa83e3161c200928480a307cc1fd805081db16ec026835b0692160a028c1f3029209e40f880510e360b0407688ad1d390b0601682c080a307cc13c805111520bfc17b80ed80aa05240f9827903e222a417f88a1236e492c8c085b525860b4c07682591b3213849238de700d6416c257927f00f200a46de44e19d221cdc39991331d310bde016895880a310b402841f18b6a0154723802d0b0e0b0472d85d90b0e228c454916305fe4a1401b81f1091236dc0af8049057e049c07c81671bc10b062c387350e620b042d386e109120f4c8ad805084f307cc0a4827905ee47f472d85a90e6a1cc416084a30dc10bde02a88a1236e4b0213cc05503e616d40a4924b04f21674754868709c20b0415f8ed91b96161401482f70bad138602a924b230236942da92c3231e4aec03e8d8102ea3b1c27088a1236e416c0998df300d601540ba809d1d8e45f427080f91152372c17f92b48b3b09e40f99181226203b412c85b500aa4b0c0a485c90b3a4aec2e785ef08de164c2f8867302ea2d746ba467396ba3a922f8c5a90e6e1cc416081db1d963614227863c8bdf07cc0a485b500aa4b0c8c082792262172407682590b3a173c92392bb05a61ccc45091b720b612bc32e832f0292084433985f10bde355a339c5ef1abd17c6108806b24fe01e437585ef82ea1c9435745cf80aa4aec1698da71d5a3624343807900fa00a40af8dd1057e05d400084e1114246dc82d84af026637e403591828b3b1ccc17f88a9224d09e60f98055249609e445482ff25761674076825902920d6c1a487330cba1a5c93d8253065e16ea2ced27b1b0109e602a924b226201340f98149042211bc13c85c90ce63b1a237c67d09c109e689880ed04b21ccc89385ce83e705241088e2d007e34fc1ad8349065e07cc6f6827908de3a2402685bb07f23a842c1d27b0ce6094a13cc21111161c5475f41f382920c8c1978211007e34fc0f98d3f1d1200b47168e4f0b1a170413c8d9f00b6204c17f895884f300b403589590f8e1f148b191b720b612bc93f8dc5006e1c8475d41f39c5a015472791310b7608d40f9870f0b923b0c75b86750bdd07ce71682352262013402a8e4f06b60d242e781f31af2094c39286731d863a8434483f925761f248ea83b3051d07ce89885ad009a0f140e4824b24f6015472787331d420fe48158d9f00d6027401180f91b8a00a403c87c50e4a197c357924103e5052601f8279043d01de01f807900ee0fbc2c68171029109e62f181c90b3a160c36087370e6a44c42bf83510e621ccc1ab86fd07ea1c4417c82790bda17c44d689af1362262c3b782dd0e4638f213cce3b1cbe0d6c1a885ed0be21a9413c8edd04ba25ca37ec6fd0e223a6237ece2506a21cc439983570dc60b7417c898f132217b4391898d0ede3a722c1c5830d8200fc0e48d3f0b3a178c39b87350afe1bf43888d4e8dfb34ac1a883570dc60b7417c873313221cc44c785ed0e4626343b78d528df7481463146eb804e00a46ad46c18d8239a489885830bc639ba360c03f043e00fc69983f51c4207242ce8e430d82170c37546c19c86388439b87350afe1b04375c8151cf11b062f686a58e66311a2c1c03f0ba2087a17bc055256107c620092bc829348fc2528dc482733a741fa8d52807f0814107814903e200fc09c83ef0d8244c491f86c1094a49341fb858306920d5c16585c90b660d4417b870d0df2134c1dd86a51142197c3758e431c4239e489a924a8dd71bac70f8ddd1b6638dc71e816505660ebc50d46eb80c622046f0924b1be51a9635286fb0ba91b062d983f31bce38947348e471ef2197c450870d0e0e3a7421686850ba91a9639a87330e021c342e486fd0ba904e601f81f102920fbc107820502720fcc460413989f6)) (q (ReplayFast.packedGroup 6 0x311c25887ce8fcf15dc2b487e70c7112c625888c51182311c1cd88a70aee15a40108013078a007c87a88cf0c6e22f4291855101860f9c7b38fd321920654493892d079a16f245ec577188e14f439988bc919f15dc2b892350cb5232626b84e2918b1e4462343e787ce27144b4860f13752306623871f099626f245ec5712272196c1a3909c896312c462348a7988e1f3c62385770ae2229c32d9017115922c633f8ec0915b135c18648a786ee472a44dc7cf188d1f164de853d0f892206001824e90df2754479809701e1211e1e28815a1a20fcc877480987ca08243b147e78a5618da3e7c71f13791f2e06c8b4a8e3f1c7c38d871f0d4a12c62bb857109622d2a38fc71f0f8e1f2c56988fc8f9706f44a047c78f22483a237c46f05e51f163c2873322720d3c1a387490e0e1b223d1c94d035e24ca38fc6a50e3e151c02987598f223f7a38fc5770ae22d2c258871b85e61c344344713878a1c3e99b83f307f63c8237ec7230e2212b2352c6a50df706ec49546eb89c64132362c1bd037623c22f9c18f0be51b061d3827e84030de410046a59aee265a339c5110a1e26ea32cc3a1063e1bdc6c79242862b0c5416246338a26143c49346138dc618261cf8141207117f61e690868be71ccc63845f186fe18a426345ef86fe4b522e7c47708d314ac23445918b22377c78e42718132173a0e7c1cf04e117ae01080130252134c09045db9a460bda2ecc3a72675173e23d84168b5b1b5c1be82ca8b230fec7674583878e0f1431980c122bd15ae2bb85690026007c2e7856b125606542d680c30c7a3dcc2c181b911ee18444864583938618444b2456b8b9e15dc2b4856b126a160c31e89150c223f822b5c5cf0026007c2d68591018606e42b58f508b9f26dc49381b91201160e17b85ad1f0223c42c189308b7b13544ea45ad85ee16b448481b71f02267a2d6c1bb03723e0447e459d8732293a2c8c9650026007c4db80c301663d422c6c5eb0d5d160e0de89228ad702cc47b455f91fe24940dc89aa8abb234c34f450787422ec2270c5330eb112c606c865a894746442a5446f8e1621a2234c3c7078a4caa216c21304a10fae7ef899687d324ac4cb81b712090f9e1f389b90c22259a1f3c60b0c1a257a144c237051206821f2c397238d0f4e80e917086270ec41d9907486230e8c99d430d8bba24aa17bc8f312750a264ae828885eb0ddc2ad42c586ea346a160c37907360802108c47b04210afe1d1912084f3148c9a34259846e00e2125c1db04a108461e29364840f154c2a7913883e71fb443f848e83e31ccc29e9138800b06540b7800483cb06cc0d789e083c717e42fe827c8393158c2b6863880b7016c2af861283070eb489b417b80ae00ac467414982f62e920a1ce451d9103b61b8860d0a221d0203dc42f0ba501e62318cb480ef163c884406188be119466640538ad6141a028c5f90cb218d2026c5250f4500fe39b85c30e66195a01bc5cb0cc100a674483f11d41001e12f8b94800700a40268207007e000c69f85b31a5e014469b8587000e217c4548c630bae352c34287191aa5001e026820306920d441dc81c90e6a1cdc003803f009a080c00182071a7e00a40288d37006e34940298d4f0b0e018403c857f21e6229c8bf8d2f1a661cc439983ad1342266c4c989a309aa133c26c84b10dce267c4cc88fd061a14443b8807680f334dc87988a722fe16cc6978d3306920d44398873303fa172c6a383b9075a4b041f2917722ba12c428a8c990ea61b9c62f8311061a01de0b788d680c312bc3f34053897601e201bc029009a081c01f8003228634fa003c04d040e00fc0018d3f00a234dc2c380290b6634bc1018d330e6a0d241a887310e66158c2d185a703ca078c6a18d4b1cee19f44519163006e348402983eb095e001c69285f31a9e1c3438083bb1aa607dc1d78d5105ee1a9c6574007a2c600dc69091ff00f205e407c8d4f024e1ac424486c5079e0f4c30480071135014e2d9806122ee3494244817924350146014804d040e00fc0018d3f0b6634bc1018d3306920d4439985a9226209e40fe85cd1a9e176c45091b707ca0ee41d68c550dce3262014c04d040e00fc0018d3f04060d241ab83ef07e60fdc69b8d3b00a248fa001c04d0406081c01f834906ae000c01483ef07f2163491f8ea100a3128c25282cb01d900a602682070006393c02b87370e6a014c1e285a923ce3adc03b886b10de211c3e78051004e00a46bc8dc524f6129475092cd084611a203bc053226216b402b83e880a7013410380031c9e080c73780571d1200b402887c70f8a1f2c8b191b722fe01dc75b855d00a6367a03bc0570e6a1ccc2e583e907ce16f42578ebf00f21c043868ded05a63b0c0b588c880a700b47278e6f0e6a0d241a887310e66014c6f6816b0be63afc2e687070e1a3aec1dd8ec30b220ebc46483d306260b4c361870109922912029ce4f1cde0d241a8873302e60ee41d6831105a6408c75b85b9123612bc03c8ebf02861b9c26c8a4680a30134103820300ee39ba001c04d0e6e1cd42d983fb00060f142d491e700a21cdc39892570bb6198c02a807b231a3aa40298ec680f71cdc3988e5300a6392a02ac6870cde395a028c3fb0b66015c902400387f6015c0268203000639a495990f28007015c38980511d2a000c0af817102d636f46f384a71011) (q (ReplayFast.packedGroup 6 0x7d60018e1b0b1207d48bc88a30baa43cc33e8e9d07fa3b5a0fac0031c364b3c0738d8c80e7000c10c40658006386c2c487350e66018c0398ee10b9207d403282d31c1237ea352c7111dcd1a6674e8ed70006386c1ad8505069213cc6c6825508b208f45e0467386a60d1416344398872226455081ad165918f600980bb1d2d18de8d88ef302c23bf2090c961024118ce00985a311a901e6007923880c3018403c8cb68b9f108c22f8079197d160e550860f163510e621c81af036a2a5a21cca7b03762c9a1f4c3e914f606e44f343e9835e06cc4e5401f87aa1c6412b4013803e004c37d89bc87a7036499f401389ae004a186c0d9074610e217bc3a31ee10bbe23284a30e11037e2a182be804314f43a5401380260fa200fc013132d006e27984fb0aad004e7db89bd0e3e004c7db89bd05de006a009c0131f6e008490885cf01b20f4c17b401b861a4c7c319801b1f6e26f494987a30c7a160c44891190c6e1c240d7893680373edc4de92930f46006c00f845d08ca037c43745839f6e26f42c1854a8c6718cc186463d80260ddc7db89bd0c7a24f448c81b91b5e23e231ecfb7137a06643ea463792a21c2449e458380263edc4de85110a26143c4938583126915de2a285768c67004c2f5c3771b5d15c6299870887a7004c1bb931b002615c400d83d28bb73e3c70e90a08b9f0e5c8a8458186ee4c6a2bcc7a11fbd15de3c5874e8027004c186cfb7061a26f22b5c79d089915a61958d548abf0cd497d455d85d60d722adc3911d990f9e19992f480273f7c19980950ad2004c1f39303096307b4234c72304410f9e7ef8723066602542b885690036004c110821f03da4b248b8430d920a06e449542ef8a66270213cc003011208e4725420786b622020f8c7a50aad014e28b8481021e235a010c053137a135c1f382070042014c4de847304f2148c302801903e20bbc18643e7840e008402989bd08e609e434a920e80430084103805308fa26f2010c20700a626f401087ab0aee15c41f392db1b3a19821f3c3e7004215dc2b4863d040e014c4de87ab0d5e1c9c7c143e7840e014c4de80210f5615dc2b88379213a156c3304021932e00842bc82ef80a626f42bb8571202e1982010c053137a135c1038053137a1e4c29e802100361bac186428d851a0ec41d69090851b42cc1d9907680a7014c1f3828d040e1a942bb85710026007c36282ef11e6198406c80ef01e220240614451873213f2177c2ef07cf081c35285770ae219841f3827507d702546f743e7851a362a1e7c32907810f1e85583f321450f1684483f320fd0a3610386a5138214cc1e280530c660a3422e854b0c82224488c83e6878b0f141ba82070d3a1a942bb8571213a19821e2c2070d3a0f141f582070c6e014c1e78673051a117432083c6879f0a3410386970d3a11743208529079e14cc1c4875b037623a4496886d23350f3e35281bb126d0f16146820708ba014c3528641078a06f4480890f0a1e0f1e299838909461d6a1e2c053078a0a34103869d0042004c09085470ad50f1614682070d2e1a7429485eb078a23c4496891d1246043c6df9025123e1c841838fca878b081c34e86a50aee15c433081b9246a23f2146c2070d4a0a344cb877913810bbe49181b911f90a36103869d241d014e10386a500a6173c94884b080a7081c2e78052842322f47954053840e11dc10386a505de11440dd828d078a4d1c22a84ed079e1a640298713037206ec2a380e1012a176c47e4053840e0f1435282ef08a206ec1468455268e0f1c10385470422014c2af43cf85de081c352845103763464146c2070cc615dc2b883c50d2a1a5c34990d1212243bc42385b322e622948ea912f05190f1e1778423040e198c1e28489078e1a5434b869321a243bc42385870b6616041e743c7840e0f1c1e2855c88a30bbc10383c7078a1144234855d88ee347a234c2070d2a1a5c349884704222492228c9350a22081c35289370a660bbc23484510c0a18ac48a837125721d02234c477040d11461e383c508a213b44968935040e1a9449b86410aee15c42ae42ef840e0f1c1e2845d08d20bbc2288d1f08aa1d843e2892a8abb198415f854712223b4417b93132606238c2ae891c8f8b13b410386a50aee15c40dd81b900a623cc3e288fc80a7081c35284ed035e02a42a385770ae219843e78053057f036415f47cf872e4c0c3e7894f129224fc6e385188f9f036489047c58732448406c86608ec3081c22e84690ec21dc44df4761840e18de35289c08b7b399c98942ef85de24aa258c4b1138e1dfc4d144b18ef21dc44d043e78eb60e244cb42ef840e1a541f3845d03761a942bb85710042198406c83a32242068c0788543132e0f0484e8149068a0bbc13b43e7840e1a542a38ed11fbe0bda103c3e7188e1ccc010801b113614f4258818f074e069c10388c88963117499184b104f2135c31b87610b7a249a3b0c45d04f21d842de89448ec3117413c81ab120216f623085bc8c6f24cc4a681ab121517ce3c78556896315dc2b486050c6a148c00c81f087cf311c25883e7115a1f3a1f3cc47074e15141f380210036069c46487ce87cf18dc25888a7188e1d841f385530f9d0f9e39985f32272012c3e283e70f12014a3e2c3c7078a11442aa87ce8c6f311c45385770ad218dc3f3871f0f8922f61f98f408963) (ReplayFast.packedGroup 6 0x1600281210ba201c403940058242174403880030442001427d8351005205f486f4029800a01c41a4835107723d5a003c16f227900161038139005604842e887370a0a13cc39980050aaa1e942658171005230d48e0811d008216841ed805508ae03841fb8006800b0d2403883510772000c1ab834900e200ac38c82c90e1a081c09085d109f60d44280800503f606040e5802901ca448441d4005840e04e4015807102420c042e88029008204740b887310e661eb43318005061e1aa2002c5d100521c640d0870d00061cc4399807b25d21b941588489094a05ac2ea88a30fbe45e49678e05000a36c2187c7370e6600da180c02b0e621ccc3d6871900060d5c1a4807105921a8c001835b0692093c073806517322a4c0dd8ba2840f01c409085d1040d0be624081ff8a2e235a0e5c4a52312136c07c84bc827300ac038812103f20be41ad835104fa0c042e8800304420d5c1a4871905920ee409c818101b20494265883a8273004c1a8807106920ee439a8737039615fc001835700561c6416481210a0a13cc0fd830f099607fc2d0804102720f6a0ffc5d103fd0c3e009802b02421cd439b81cb0afe174439887330f5a1aa42d081fe8603174400180e504410be600987350e6e072c0fc857f03ee408c001802b09f60d44399914d0f4a1e9c89092fd10750b7e269883a85a701041ed42b18b6216bc76e427980262a042f0412182421c8c01541fb800607ec7028e17056636c20fdd1c505620ad46dc4065800601947008d6b047a394a090c071040e04840fd8dc500060d5c1a482c71c9e39bc1a883b9075a05bc04a8a1a83f7048410381811c9e39bc1d6835106920ee401e80031c1e0d6c27d81fb04f2039c0728d79049a448411b8a97140606ac59342799d12393c73783ad06a20d241dc80031c1e0d6c28284f31d4209e40708d79049a114c11b842f176509e627d8351005210fa0fdce4f1cde0eb41a883490772000c7078357023a49841648b9904f208e40fd41218006383c7378207055e37141a483510772060472783ad0006383c1578dc5007a0a9c27d835104f203840738d9f2242048407c8ded02d2066c4f642799c9e0eb40018e0f06b60d246bc824d046e18fc50181691bd9081e001822083ff00a461941fb8dca3aca0fac3e91cfe2a820d0c0030b12161470b4029915600a20b8ce4f07ee392a0b5cd7907ee35d209cc0e108ad001e09c8ea9000e366a02ac0550cfa3a9209cc2791d490196001813900ca384a09cc239046e35f208ec00306b60d2412686e5040d01ee34a8cd280e31c9401540658476358a027ccef181a191c675402b809e00ac38a80651aa60fec0018bc71c350196773802b023a082471e80630056000c70d85890e6e0d6c1a48e65027222e4770807b1d3a019475780e71b1a093434c85d303421a5c21187ff039201c203dc067030a000c70d8589249a3b942c9830f114603e48bc807b1ba904e671e85b30006386c1f983f71d3a3abc92683fd01ce3b5c6c680e5047a19f46d4825b0f65047677380031c360d6c1a484fb06a20d5c2808dfb097a12cc08e8e3d0602222c17283f307ee3a7475783fd1cca093c76b823917590476104802a80f7000c70d80870e423b92027c04f1d8501960018e1b09f60d4403d8d8d01c210fa027c72700573a040328d5303ea3b0c02780031c36162401583fb2456228c8bc81fe809f000c70d81f51d86162409c804f1d0201946a98ee70b620fec08e922b02be05ac0b888a11bf637548db80f90d8e246a0fac6a500263a040018e1b00ca354c015873706ae140438e8ee5244a1ffc32f91f71c7a072c76f4139802607d40e580651d02000c70d873706b61cd41a4835703f63b0c2e3857f0b32166c2cb8ea71dca04e476b8e65049e0ac411c8b9a83ff15840eb41fb8006386c0328d531d0205cc08e41f585a63a040018e1b00ca354c015835106ae38f40ff82f8809f3a040018e1b00ca354c015804f05a607d40fd8e3d03ff20f44069179244a3b9438285611ac23b0a0fdc1fb009d07d61a8835705f201bc17d404f9d0201946a987370e6a13ec280804f00de37ec0b581f51dce12f416f84b318ca07fc09c83fb08ce166c76141f59aa6000c70d87370e6a173423385e9023a3b0a027ce3d0b82013c7738e810006386c0328d5300561cd439987071dca48943ff865f0d4247746fd806b097636a438082650b923b82027ce3d009e3a040018e1b00ca354c01585bf101a204c8bc885f244a3b943da925b02710196740835106ae01941dd81f50e22083417c43bb8006386c158871d1dc907d603280031d020d241ab871d0592004c3888ee70e6e0d5c280820d1dbe15cc71e40658026000c70d8e811cca1cd41a4873306ae3b0c1dd85b30ac2129c38381f5232a0b247578e9d0d0e0fdc0328041186e261471e8c4f0d5e1c0470690208ac3000c70d82b10e0e3b92253c0131d860eec2d980031c3639941a483570e0e07d48ca82c91d5e3a7434383f7008230dc4c286af0ac240821ddcec30006386c740834906a20eec1ab8ee70e52493474e86c505f646540be80031c360a9c1578dd5007a129c90d46c5a49a3a740018e1b1cca0d6c39a83490e621b146ea803d0302129c37582a70dc2049c2cf80f91dae093c6fd823905be2eac1858a008dd7000c8ca8e1a8d8b000c70d82af2329)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c9439182188bb70af4483923284bb09742ed491986ee483412643338666087a15cc2b90499040e1a9810300f52456811821e922308ac05341cd83b60732487c77119b124362b18fae9217486448490e70ce243c2484c66b0cfa43a2330c6ad053e1982483c36d06d62b8245ec8bd19312416015884700a9240e3bf877919f523ee47d87810ef21dfc68a49018efe33da47fcc9511fb1dd464c48fb91f61dc43ba8cae91f732c43bd8cb291f3028c28448f78a26143456c48f38a26143457f48f1a47e0942477c78d0d81235e3c286c091ab18a47c348cf8bfe18c605184208c3f18c430f80548577000c15d48cb87120e445f8440983d60942108c4090421232622f919a918b23145c3877b171123163b88775170923062798a628d270c1c34948bd8ee2325a339c53309e611948c8919a839b19cc96f82cc81f7007407d81cc91730dfc6dd41dd8f0e19440ee932509da082c37986ed111205c46c848ad871a0762444c1d91f650ab64448361070e08941568e0691571e141c682f3095a229e3768300914b1e04675462f8c5e187402a47e386461b5c3f148a38bda0ce46e14895a45a225244dc6470d4122662ff8712911717b439448818ee61df46854879872e0ddc114928b0ec51d0e28b86c30e8521be1cd8791149d1ede50e82668d8b02cc997407186fe01c2300c6050592074412244ef8b924a0c226427d839609f21eac6d70f3a40ea1e1c1db25f90a861bf83d507b23a2c2d284c684df1ca42f286c500a908ce1e187290bca09bc02a415b8dee350427b823302b61edc326864902e2364402a423385421aca04ec7310c0211341be86d709de13b43108615013a07641a582330e9619340b848658df21bbc02a485f845e053242ec6051f0d1dae3f891208dff0e8437f876a908f19240ee4493a386124a409d301050238ba015c64d0055203e1cc82008fe303543f84809a67e1f943f8c0d100451f9e1dd925e8fcb035499c41078f66041c15247df8d561b2c0e547d992ee238a3eac0050a111f3e3cd83d48f8b0b8c40b41f18a4607c23dac60b0fad10261fd83f521b507a62f181db222207a4204822d0d9e01523d9c4471d151eae1b18fec8f47036413d47978f1e00822e6c59f0bf6015206dc5cd01b5085e2e682168027173400945058b9a1412038c5cd00e118f62e6863c878717341e1414d8b9a05321ddc5cd07750c3e2e6830e8603173418042b18b9a0ac20cfc5cd033d07662e681d8839717340e541a18b9a06820b8c5cd02e105ae2e6816a8273173409c412b8b9a04aa090c5cd024104762e6811c80ab173402a40238b9a008a02fc05f24e91e4e0ca8f588f171bd443446a1872244922f0c47101e517362e685e1132917361d486a10b991e2629f852508fa48c2378c2251a4d122e04d848a88e7144495c869e83e314fc23981f0853f1ab42fc86ae81bb1e6c7bd40db81ba036c011814d053d15ee2f680f7a23e087a02cc0f700b2002203bc077047215ea17dc6f105420bea36ac61110f1003e007800b02b1173e3bc8771148912f608882f8820b04140cb42178f0a085c36a84bc8977151425d40618b9e01822cec3750b3919663c886588db30c1c6d0457185061b62279c7750ae107763c381dc828b0c940a24207869a081a221c78f09e510fe221843e8ecb000c6ec476180063802076c77b01d91c7e1c58b3a85530dbc154426584ca2f22389cc0512d50b8e39682e28e0b0da471546fb8a6e3c22375c5971c051b661b8897a83d3165c0f442b980060ae2363c31f1af5081e1ad8206833f1e340cf44fd872a13f2362c2a104651a561cd879104fd01c63c4807084bb09747d3825b20e517563988df6891700c424591b28b9b173434a85d511f50ade1828293056d095e36b82568d4b1dc42be46a38f2612b2167c2cf0e420b1a350c4d7125206dc48146998a7e069a34ac5d511de06ec4834693852631fa329c5330eb5192e39682250c8e0b8a31bcfb11e9e08f47e146338d2640c212ec6410bb6097c12e8f8a8c3708948df46178fe240f2301c0d904ed178619a85e08be740fc83d82371ec1178689488648bab17540de81b91241175649781b71339174e8d8863702d205bc77845cd8672025454045bf8f1e1b022d8c5b107ea0fe47e645b19dea0fc477b4145828a28b210bc6f30dda05c47c341dd8c2a07743a384ed09f245941a2860283bb0d041a6916509e2180a048c09103ba085a2d7ca6308c6294a2c9c399203d162e29f84a68aff08c430d4573874603640d145618a7a17ca2acc281237915061148277227e18cc12644f58a7a1e5c1cd874880e314f4292874900e21d1a04ec6c909da13d43a4914103b1004e04e8043002514161bf880f071a459430e805480e317248b285f900e113ce37b8558897b36ec7c383430682464c3b2864d02e1044e3d2811289771ccc1d3913a894f148c23a855688cf16941f1443f8bf6027c21040138026448a1e1c0130db10536009814c8777004c3f2430f80260f0a180c0130ca50ac6009896c840f004c465419f8026067a0ecc01303b107ee00988d482bb004c0ae41cb8026192a0d0c0130fb105c6009934482d7004c30b413980264d0a095c01325e10486009858a823b004c76f407b802647ea039c01323cd01c6009812a80ab004c2bf40238026008a015c5410dea1d2a014c5b110b9) (ReplayFast.packedGroup 6 0x130c23e84cb09aa1a8c5a5925f08861c54068800f01860f6c21740ff8b921e2480b8a1513b2281c07f8a6481bb184406e930081ff184498080b301bb218446c407194a628ec53180dd14c21cf480b8071142a1cf480b865d121e03fc3bb83b1115a132c4f292e7217a29b43908125145204447e440ff89860a1480b865d121e03fc3cd90a081ff299c52f853712c101c65309017031e1ccc5a5925f074e1e3c22180d500e20bcc25684e30de602bc07f905f045a0d741af8a15050a28c451083050e3e1df4532471fa37a214441088370e3d03765318a3b14a6298439e80dd140e405c50a83670efa202c46c881b0c161e5c99740dd94c6405c3d88a39140a29645098363050e03741c3822514b6191c3bb8921145e0b8c428899d0f55248680b8a1302a20e7c52b8fb50a6e24fa3d8ca3b14ca405c29f852501ba1e6c85e85570996135422e87b10eee26644b48a0f13ca28a43078f468f63405c06e8a07050e24823cbc0b313b11d2632385bc8e7b28ec2e4cf8513e115262a48933148515261428283140503763c7853d0a920d043d887490b921c1c94180dc8a9314943c791650d92072438392830f2d0c9e0ed8327222a152439e8ebc93571e346a049a394621b9c52f49a193a21b9c4ee45e58bca1894357499f9d161aec35748878ee6299a414c8871051267618290bd143d095696682549243248450a499b921e28524ccca3d0eee29b24b6c9d3147a044450d4969946e1ddc52849218cba4284487c64714cd10be83a9077085e3d62456c8ad148e29dc3be8a78915b22b43b78777148922b6521877314e922ae28d89049107179402a487f8eda2e7243cc5111c29217e0de89208fdb1fb455d810f15e51fb6085810d187113be11981b915e112d63ba890e826715f409984b4846706f411942f191560e9c17984ad24be13bc05782f112fd1d2e56f877b15c11b1e3f488830dd119660dc8a8a8beb0dd492145d596461dc4590457b826604c45a240798baa01e2241c1330dce4472119c233124505762f683230d5a1abc14f862103421ca4365815d090515de36b844d0632188430a81a111150f560d0872884e3388c1ea92cd0bda09c426d44258fd21fb421284ea8abf18a468c4233a52206f4119455d850a2a8a1f2c8470f0e17bc2f884ed071a22b4365874b06f3193402a423392d2217c49183e5037215ec29885430466143c6bb894f0a96224c4698b0726022a6a137c463257108ce2a283a7180a497c5a5818f0e660de42bb85f50142157203ccd7f063e1b1c37b89790cb213dc2e5864900f208cc13784db09d202642af485f924637ac2bd474588c633aa2eac3770f22490a2bdc1bd0e890d4e14c839f031e1754115837b12fe21e2165c353068a0b2a06dc32303ee15ec06d826310be35ca212c87f084912d637384b490f30c6436b897d1ab206840a690388e8b1d140dc8b088e8b0f944b48999124614c428781b90e8a2c14231854b112244644cb47458a62063c2878b0508c6152c44888932232234c2798aab057e15cc27d887915364c043a2403b801e223c061896d00751d166df8b0687cb150c0dc8b00840703641bb876324220f948a7914d03f6080c3a24999a526248a4cbc57d1591265644e81ca932714c4677479d8f3a218a4c8c77919f1263e4c787810eea291a4c7ca770ef2290a4c5c60f195d07860f08220909f14cc64c45439316150c15f884e9317262c4c6c96913e1262e4b489588d6706d451d4485890a1aca4c2c9730efe2c92327c64f1a8925ee5978611170925de3bc878119f125ce570877115c525b6074809908fd25ae59287751641255e1a1895692d306e40d98a8492cf118c43a403b81de03c401d80c2909f24ac34a884e886f118c21b881d2609213e4278a530372213c578496590da03cc45dc45d0a95213e45d8a1503722aaa21bc50f10da213c21b48bb9256259445d8967101e24aa45dc8bb12d225644e44969835e22ec4f849679176299c299896194c629944ec8373121122ee6ed8967037225a45848961160a2c1c54d84630c8e22ea4b4c39906ee0ee41958b090a662c145838abd06da24224b3c1b30372151c5458a8f151a118c30587750a6613cc32389091176238c1af893703ea234c88a81db064e46ec1a58c2e92cb4a4c49549618ee22c1a4afc1af13c525764f281af13f525660d789d8894714cc251875492a3183c887494f88c62c124a6ccdb0ef6337237cc08d043515ae36b895b0ad60cac0b885ed0df21ca24a4c3910e5a39824a2cb8526022cba4a0c1750d5124de1b9893682f716241fd817a926f0db453f41eb8c16183c598407b825618bc1298251045a01ec0f5805492131dbc73941e9865e07a2482c77d126d23ee340890885871e1c48242bb85860aea456c78511590f5619583d48de30a0c378474d91f61d32483c361120d02763c2809c80571e34015415b8f0e056a437c37510dd0ae63b18229072e3d941bb82b88e3f0e9c38f42658e5a099249fc0c50d4124f6641845f18f524ee64a8463190524de3058e14926b317c9808baa92670a045064931844a185a497c10d184d163623d858c925b183c268492b924a24a60de8927837627622acc3630ab1204e1b3881291770dc414188ba924b28ec491c1b915ad185e1b7818b0526185a490c1b31699247e3238c94923b43a41f990ca9237)) (q (ReplayFast.packedGroup 6 0x2cfc06c82bf09c613b4022817509d20a92056c051015a03fc6f48095054e4bf42dd83390bda13642c88cbc81970a4419e837d0c02131a056c05100fa03fc04a85ed0c4501f660780ff00a202b403e8ba306fa1e641988dbb09b22f5c5e18eb1079a032c04a85ed02860ebc10840cb862642a203ec0ff00a202b40ad83650a3a062c03e8cf50e5a0e1c140822501661e6461f8331089a181412180cb103a0a443e081050b59056e5508281157e0df43cc83311b7613645758eb1012a17b40a140ad97a20a9c056838701fe014403e8281044a2c0c28e80b3052e1cb40ad82a91046214c2ac876d067208fa14bc0b3031608941408361070e014407f8c7905260c1414b861701962174680429786723902056c0ff00a201f458180ad052d0ab63cc8576852f1e642bb8c3e84db034404a811f030d02b65e882a70a3a0e1c1408225016602b439682a902b6208c42985590eda0c9411fc09525fa17b47ac8def02ea07bc40386a682b70a041b2818b0fd60ab40cb40ad85020894059836509a602b4680407d981e2f4403e815b117e08fc04e8c3e847f089414083630f0e2c0c05983b1035a085c14b826d16e602b681e87ef103602b411f4297969231bc5a582f3207a031432088de84db15145a5925f074e12b4062812d0dc609b2056c1d125f901f63c3815b00fa02b459b8bf71726497c2568ab1025a1b8c10b8c17052e02745f6429790e62f8481e40ad813a056c03e80ad028a2cfa056c78702b601f44da88bf015a2cb40a2cb4b24be01b406883bb011637ba056c281044a02b428e80b3028a214c2ac8e63055105160c582810fd6065c73182ac815b2a2456683050e3d01f6056807d013a06b455f407d82b622fc4da818d03321e1c0d68439159a0a041128305052646f44288e63108501466658c9300fa1d440a287ad0e9a03fc2e48051052e343c5bf851b06220f4c1338d0518ea254c3ec857c852f0a5c1338b6a852f18ec4a9909f050e2f42028c05119e109ae19c81df875a430a028c07d0ea205143d6874d03be182c6078751050a046c028909e83bf1d440ef8c1a84d314ec1c881350dce1d746f288e7067a493a0a2c145192507361c48858828b03fc03e81450b922dac06c81db1b15051667881450b92303c19c877706fe02543a882850c8e09a45b5865d023641f413580d501a231a41828c3f023e0732135c1db01e109a619c877706fe02543a887e30a721324134912b02820e7c32e84ed05f6046c317871907c509a659f8b791512191c142877706fe2e3c47388270f7e09a4062826b03de360c10f89d50ba2118434742698eee2e3c47187eb0a6e03c4074845d0152134428c860523322dca0efc65d023505160ef8cf1028a303c4da8b0318d22f4432382850eee0b520a2c14522564cfc29780c5052e303a0a2c777136a0e2459b8b2d15120a14323860f044a02cc1638819102e14dc4108b7904d207bc0a242d5844a1f14163c60f0d890a5e3bb82850c8e1a841128bd0852b1ddc1c48b37165a2cfc142864706c6089418282e310a2181a0efc1ad03be1ddc58d41df835a2c6c0d6853b033202544da8ab10872160c1428647044a24b440c86a108ba02a499441db89b211fa08dc647050a428203dc32106fe076c14c86bf058e1b4408d807a816317a40ef822080fb324c07f80b100f907a6198809503d102c60588cf484cf15cc06c813d027e04ac2714227963606b45bf40b18162172419c8b6b1696497c470806d01aa034409e85f683d307a43dd407d885e18ec4a9807d1a221d343d68bdf050e427a0e2c3b30389031e063909e80fb01f467841c5876241ea063c3ad217d01f603e80b18b921f2c5b540818102008a03ecc0f00fa190c45f80ff085e18ec4a980b10e560d9c28d877d1c2a236446e8339103642fc5e8930501663b54112884d159a0b5c16c82d52032000495f9070816310bc679407d8c8622fc07f842f12a61db403e8b9318360d8c28d8e1511ba1f0c30383031c3202540568b371696497c03680d107761c8c10e40ad835a2ac203ec76d0c8622fc07f842f0c76254c2f28cf3015a2f4414283670eda146c70a88dd0f8646f446c881b260a15c405980b103821fe43fd91790f92075c91285890d22118403e80951e8a1c5c79c40ad835a2a84142876d0a3606b40c683671c2a23743e191bd11b2206c468822710421cac11293050ae2210c05880ad038a2b3416c8295052e0b54000826904ce1c2c3818645018e00243dc87ff108a48942c490fc8bcb0a141b085e50a36385446e87c31bd246f22f2c8bf18ee0c1419c8e751ce21792321c0ff11c2106a303c7ab076a0a145c945e586c20a148de885311a6202c5ee8e6118ed10be21785e519e917de04880228bcb106c178c78506fe063c17845c9835a2c0a217c42f19e109b6140887304da20e432088550e8e1db42ac44e3812a03a2217c42f08361f2c67a442f81fe106c5818cf50a8a2d2c8958bd1181e031445f80b3050e183c99788171042361c914441b96060d760d68b6a823f046c08f8022844f106c3218607044e17da07fc0711f6e2982038ca3b14a62984038847d01fe1e7c2e487a509aa132c2f2899f033e2994443847d0f4a135426585e5033e130c5338a5d14960f3484383ad21521c5419189a321c903fe53080710b921e2407f83b307620d744438a6486bb) (ReplayFast.packedGroup 6 0x294c9808a0689cb13cc58244d180f606e451d84c78732445224ec151192102be3c2852b015d12361c080a0890711dc3cc8d1880f701ec0dd8abc885f11dc060933487c714cc323860f25b10f3e3138d18871313bc50a407b80f606ec5554365929e2bc21a9c08d01e50aa62998b0880f701ec4948257a4be2d2c06883bb011623840368331043b1bf410e41c189de249a0d0c2810ab901f62988a5e80f701f40e0897705b607040d082a900f606ec29982570992134c1b18e9f160a23a443692e315e10aa60dd825706a613bc2a189d71342278428784630c8e128a0e0c9b3034324a40d0897705b60aa40dd8a9b160a07043078af086c713cc635857d16290aa62958ec50c0a06ec54d81c18a660d8c5828647012a0aa20d0c1a10ef20b6a0d0c92913fe06ec19884d309b23ac454d879905022bc457f85fd15cd01f61d4807d0ef206ec4c2407d838206ec4948b090752151c1e187ad160e0d9c299865d00fa2c144848af080fb068426480c106f6046c03e8c6b162a18142be914910f10cfe4cb8b00864303041bd862b00f907061d481bb03821de44c241c18376070458442db83762c2215ec0d101aa047c19f863d01c204f40c341c183762a6c0dd8929160e0af4264833109a6070214cc4771b15070611282810a2214cc0dd838716022bfc1b288e511ce23a447587bd104e21b43e1854b237a11740e08ac905320c8499f41c1844a0a041c386e70dd20b6c0e0436589c2184c4cb433f88ee4cd2190c9a509390c5e373857d1da61ba2187caa70afa2a520d0c37b0662063c1cf82990c1225f44bf81a085f74ae448242e388ee18ac68c42798c7e010c01e80e884e328cc53986e714dd02860c78733074e0bcc2568b4b0142497a120c53b026a1b9c17440c381e203a423b80c281f7147c39583690166090498088d111b6210c3e084e48093036c191839f031e0254895814125fa13ec0c38049101207b42b280fa84ab1e3432886ac848318440598d4d260108ae3c98fbc83fb206c46c885a83cf00c467941a39e760fcc79341038e2a1c9425640a181423952047d2a712de1b82042c08f010a008a056c0f923d101c618b8ed30eb900c66ed8030808b3a2c12a4031992602b401880451f12011407f8579006201144d9807080fb094412981e7069a08ac1dd81a7034613dc06a811f020501c66498c3f00fa332a028c05504f2258a022c045003e00c2022c0ff07ce0142018c03100e227fc02241c19312362a022c071006201140af81c10f4215ac13841c1808a07041208bba838300c43cc920f008a07f40e08c8883fb0c3c02282e300621e64038837d1b762c0c0fe81b7193907f6059836f03160bec1c7872d00621e6403888630a1613b436b810d032e1fa43f7881b036e0afc600822503fa210a18bc53709050c3e022830182be20ea17dc03100e20ab4634404580621e6403880ff079e332c0228c9285c700c4038809d163e0b8c17d8451036e32b217dc09d1cd90b8e0388031013a335c3cc80ff079e0114656426da67e05043f2831704d90b6623d80f080e300c43cc8071058f189c23b8d1883b314ac3cc8627054a1b2c0bf83410c5a211c0ec8cbb00a905763cc815c80e300c4038931d192601c4018931d02be011466542b781a64d22038cddb00e22eec5058241836e2a82038c071185609045114071992620ec038803105b202b43cc8293070a0da407f89df0a56189c3168feb058e062c152819f14d2285c35e8a730222089415b872d067d0b6651981b715990b56111827682e31854310817110ca1212038c03109fa01c2163c7990a56189c23b862d0fbe0a92120c1b7157d01c6018879902ba11dc03880ad192503be1cf87e50346090407742a9844a0a0c35080c50e7e206422e932c81d70254075426386de4c5a0ebc1d719e909060a3863c846314ac3ce40319bb600c20ebc647181d00c60188c92815f12b417986ed015e134c5d3403199e200c45e841c1836e2bda0bac7cb029703640fb826302961e8c1189152806302b41d4805100620aa420d415b812e11c40754031858e056c16383a900a214ac2e482d902ea26d416a8595181e0df415383a900a214ac53082d506060a1c1128cf50c8e0b8c40b88b31d8a1b5c302932f04821a2c01881d10b123af416481d726760a444018d3d0ff6156c0c581c085ab0a1c16a8851181e33d4171c2870c9631a20bacd97050e26d44fa8e3f17062cdc5a4872d0eee191c0ba82250c960df440b885111660b541818ec50dae0254302932f04821a3405481d108ba0b240758291018a20fa16cc2c714c2106c0ad8c0f225614bc99f80c5050e089444d8cf485ab0ed48de838918390b1e20d883311ae497c2a2818f0752014429582c7027a1e14269862d095a0bcc3768ba703b10b1e1d385450a561cc4389841d0f0a18b40ec84ac855303641d18a6103460a5e09f813d052b18f42714243a54e1bfa11fc3a50f0a18b411f830f0686090c180857f00a9090e3c286cb232508fe2b68655111107f619780ca82eb0a545a4415b8eee33d2056c1b7160501ee3f28299062e01ec0fe849c80fb0114028862901fe1e6445c858d0bde17c4276850b0d7a2c0c0d680ad19c2044463482b7106a219c264807c815b44ac5b5407d997a1234674404580a203fc03e80ad0f32172497e804510c613b415f8b6a808b))) (q (q (ReplayFast.packedGroup 6 0x152c449830f11a609f427e829d194915ae06c8d8b0abb0afc27688630f32076a187c891223215740dd830f153d15765df84fd17711436298843489a313445ac415b82b604142bb44d183762a3a251ca8b03762d521bacb5703762a321b1c421112d04161538105065715a41184085814e0212082c375054e041498d807a820b4c7443782a726060414268832b02b602541b18b6d0a6203b42f088db015225921b1c531165e2ccc1778e3886570a9c195856900f50cae437815b054e4c0c6ed931d09a613442fe8e38853b328c2518c8682b706d40d78ad710de06d40d78ad706ea0a9c195815b23ea08c20add31d0a1a06bc153930309a613440ad8b0d153a2c4429d8b0e82b70a9c98184d1020a0dd42869277095e06bc2ae815b053a2b44468911906c5056e0d785350332150459286131646275407685e1094623440548afd0fea056c062819c8abb2a9c54a8541826a0c5a286cddb083f06d42ac42b188ca2b9a14ecacf01da31aa13eccb101da32ca0b1c49502c508be4d38331074604f40bc82b10596448413e84f70539035e4fc877f13d9034e2bc8582814f08bc069841f0176029a042c471010a03c407980d70c7913a64c2877912e512d648188bc884f173c533437d8a66264a194c4211be107e60fc85e3043d081e469832883971b6c367820703960bda1bdd107096640520f0c08d03c10dbe13d82770b86081a186c3a3031e08a43ab837b132a0c32194c4e914c904e623b837d0c4e34c436e86d1039615fc13d86a90b8e04e2193c0d90746063c114837b061a030444e854084630414268807b06de44341b78ddb046206bc437832913ca27843ba8b8f11c6234c0f489e301da0c9c4e54231865208c488689f6846321bc4fd929106562e3c47188d3139208c44f787b525ea27e2118c9c9065608c44fc856b0fae0304302911686df0ca4359832910f627b217dc77f08c60bea194c1b30f9a0ca488685e486531f3421381b30bd621bc0dc8a8f0ee216545c788e311a60c9c2b642bd8ace158c38041e98a22144c4f14105820a01ec5b481af160104162ae84d100f607a428684230a860ca415e81050d2a376c0d785d50a1e1822082c4230a860ca408282bd8782025439187ba820b376c211854306520dd434a88c5096a0af4082838322290af65978b3116660dcc122c533121104160c588c50a1e0894059836f057a25145c288db0e561f040828244857b0af42f08b88848b4c041b8861104891436211931d0a8512d653d8a8f15160e4415e41e98aba13442868607263a06bc0f4876d26320e6c25a82310ba907a60d7869503d22be457e931511c6234c6ed8e9315f603b41938a9883d3256c0f48ddb09a63a3c0d786088c272c8c21a8b248c13182458244b59bb612d44a645d592d61dec2ea4609960e2c2429d8a9a8c0f14340d989588c032a546358435158917de4608a668a1b1574268807b0a1a17dc98e8b610d2a2d94279877511c6234c6ed8e8716c603b41938b288bef4c744ad81e904621a5446285f68bfb23145c28b890ce62dda2fbc2310d2a0a445b78b710722194c47188d316da03b4595408181160202148c29116e1177e2b68a8a8a1b1574268807b252614320b5c6ab0d5a177c0b5450d8a8608c428686950bca17ac76d877b09e6238c46980ed064e0fa2286c4c10a1917ae4fc81b91519179632c89f68bc30894141889501d90a463238b6c848b234446c884310360a444ba82448b931dfc67645ad922a1ab22bbc577169d165628885131519160e4808c948af31dec3c08c96889b2da40da8c9083d30cc404a81e9089a1eec2e3861e8abb01ec2ae81b50aef06ec542456d94f603b4546456b9392279c42d89f88a1b14442868b768abb01ec2adcb4f0ab306bc56b453b8c1a0dc43a445398182094221bc36f0c1e02cc21b451d89de28fa268c07b09a1142e04b85e089a32cd40d78aaa89471dec4b3444d812a4bba21ac51101da119495c4427846213ba203c1b3037229f2190c28713f909be5488287156505fe1be817e819709bc3da407b80f6032c5f384c717fd0b8692f813d0a8a2d2c399818f0f22467c225874f09a6233c2968be8815f15140c780ae84af497c5a580d10776022c09e8545074e301423b863d01e5032e06587c705c1032e0658c4505c20c842f580cb04ae0b841908abd18822e7c3ba84f311c6234c42d844b18850c86065832087c70ddc1cc9200864328840dc8abc85c3032c03d8c2484af01ec0658c25066a032c03d90411849032e0658257019601ec4378a3b10de248a065c07b09a2131c0658c9885af13cc2be8c5c857b0a0c1f140cb8992032c1368ad70a2631546488c950dce1dd432384a308ca136463d40cb99322b5c15e84d30a161db41c8872d03160cc445e8c8f176a1b5c4ff844d06de089426c8c830c0a31ec49e80b301950af621a8ad709924d0413682d70f320cc426982e1057a0a6216bc43515ae13249a0826d09a60b5c19089b305c3144c62a8c8f1906325c2be848111c623a442088d310da1f5c213854a85af0cc413683910e5a144c0c58c55191e2ed4373857d06de089447188e511d21ebc3de886d0dd2152c17082d708ba431483184071b1510d62648c9081970f3421a887110ee210c40f80ca8a1726cc45e44fd9122224c88c88d30afa24d462944d180f613442638ad689d3) (ReplayFast.packedGroup 6 0x6ec0ad82e11921056e3e588e100da17642a3815b05c22ed45ff843707d632520adc8e124be151c170807b022212040ff818b025a314c5d98bfd19160a4c1c58785095a1b8c37488851c0e05e46e94141822a1f2c2ec80eb1d3e0a5c470854702820b8456b414180f60d840a08a9b15922aac182828110261c7c3c28b06828301ec1b083a915522a64563825705020c1442b8e330e3e21b457d878706ca152a08ac115028206ec0ad8c8f0b6e337a0adc141037604540758e9f19ce331c647818b02b601ec5e68c0b0722089421b80fb19c61144672415b8a62025406c83d301e211742a58891223215f4633414195fe04560758e9f022a06ec0a085b706fa056c0d085b71992073c3a28bcf08a21fcc67641cf8a96224c3f5903d179d06862db81391879056e2db837d0902056c08881ff034209bc0e7846308964c7467b41cf822212040ff81ce84df1cb4088848103fe062c2a58891112613ac3f5887d0a32123c21481cf8896333a0d0c15b022212040ff85b706fa0684449854b19a2118c67c845119f506861cc87eb034240f41de8be28343112c66e415b8b6e0df41cc813900f602542b980d907a604b4078845d02b60c5c60f415b82722ea461d8875077a31420a0c1411932068424e813902b6320c5da88cb0e5a31544988bfe83430c44648415b80f60c446144141828204e461281110e5a1204298818b02b6320c5da84252079056e2a5889319062ed43f5903c828314c409c8c8d177e30c481e87eb1126232426c8c80822b03ac74f8139157a056c0d081cf022a0aa41378b08822b050418e845d012a4cd408a818684df152c4489119263a07a20e7c0eb1d3e056c2db8b0105522c244cb88e910da152c98e836483430aa404a857301b20f4c09680f108ba06842db847308962c5a0d0c39908e6068418b83bd159d06862258b2482b703ac74f81a1039e4cfc062912b0a5e05045848a9b02b62bc422f84d915cd056e2a58891223220840ad86e315560e441128ad705020c943db41cf834204e455e8b091536073c428911909920cfa0e7c36915ae2aac0e78ac884af0da45548ad5158e073e1408305237906860758311012a03641e98b0105523a7c078845d0a96224488c8997161103ae47980ea82b7138456b40eb81d61d6407581a108964c740e7815b19ce16dc1be8ce305de136465c415b839e056c03d85b7022209f489584ed04de0e441be82570902013c3ad88e311a61a7c6764257822207fc12b870919ed09be2db826e84fb0444137837d031609f46758111090207fc67b427d8e12238c469869f19da2f543828c6c84df33ec0ff848119dd095e08888e311d21fac43e884110da146424784190a9602a41e5845d08a5073e0ad8c0b0896056c03d85b70222304c17c8c0c834303ac0ad807b0b6e0e640d081cf0a8a2d2c92f844b180a034409e83bb0c7a022c57f8297160e1a7c4b288da839f056c2db844b263a2c2427288e311a6073c5868a9d01da2c3a0e7cb0909ca239c41388e311a601ec0e7933f018a1a7c55286f11641073e19f88e311a61a7c58341a182b62aaa075c15b00f603ac0d081bb039e176412b8c8e839f056c075807b034206ec5ff81cf191e054412bc1bb0222325c17c8c90839f01ec48381bb0992323c0c581cf061e2ed20e7ccb318c22efc395869f07160a4c30d41a195ae03ac0ad81a1267e2384062829502720e0402441a181d6056c03d81a104ae2c240e78aff160e2a6c56482811c65073e03d8ab5155a1a7c468911904f9068609c838100f6241c0c7826f0e662d2c92f83a7025a04f4555838703422b241498305076a214441b82e70dc621a40e6d2a7039d03ae0ad81cd03760b2c07542d78a623242075c2d701d50c3e62a8c9112922fd216bc627090503ae42780eb267e03145ff8c990722247c3ad88e7104e2ed43788c9481d7213c03d818b17fe03ac99e933b018a0e0c64c891f0eb6238c4738827065503ae64c8bff109e062c16b88e311ce23a43f5882710da0c3c28c80a901d60314195cbb512921bc462e40eb917603aa187cbb71292315a16bc84f05ae1c2467541cd82b60734165c1d924be176409e80ae852f14c458041cd82b604e40e6912b267e13e4062829508ee189c74d85bb25f90a5658481e911ce209c5558b050de22a6a0e6cad702b62c240e68aab05022a6a13ec99709922aba0e6c07b15920d8418281cd09922c02137cad700f62fec58481e911d61f0c13e81a104dd09f61b083b5060a2b220f4c4e51555056e2b980d9052d04e60ad85130a1e09f40f481390a8e20ec153832a83d313bc4eb4139854e09f4118856904fa056c2898511027207a40de8ae082730a9c13e823101b2037c3e5815b0a26137c26e8139029624a456189d315c604cc56d427d82b6134c47941cb81b215cc061c3a3001e223c0618093065e193c0e582cd05962922117c4ef03f324a451d415b82b60414495415b854e056c03d857301b204fc09e829509a60cc40ad82a700f60f4c06c87cb012a0e8c99d81050a8e15ac13e80f108ba11ec75881f906fa152c1878c7b03762bb443a8ae483f315cc0bc8573012a0cc40fc85ed1352072c117821084fb151c0ad82a700f615ac19883d30f960e8c99d810504fa06ec14e836504fa06ec31d85470f5a0df42a5904f061e2544578429d8a8e076a13ec37d1276)) (q (ReplayFast.packedGroup 6 0x29c3f29277028e05341a2863d07ae0bdc8ac845884fb032c117824303160db428881410076011413e8a3b14ce28542fb88e311a603b43a08a070c0a0ddc6eb80c104a628c41118d6884fb05040228a62848701144ec40cb819601146ed8a6481df0364077422f808a249a082c03b008a151c41d8a7f020a08c20a0d293028208460dc81bd15ad081e0d985ea8403011451d4105820a07e606082b882eb08c410881af139d050694980cb808a07e201dc03b008a0ac44ac40b1856228ea03ec9e30376291201dc045056227c40588175008a150c158839900fa08bc01d807b040215a44e78a25143e032c513403b808a150c2a3814101b200ec2b94141808a150c1cc854702820b045a5925f01a2035412182070732063c1bb897f05d60ee2121c52d0a8a1ccc0c7842106c61c4c25d8243090d05060228399101e0502103c2b1063a150c03e827d040e299213ec2b114aa11cc52c420788e621d45044175808a0ac41178207016227c42b980d9008a150c2a3803b84c605d401d42638f96080a103c22f008a150c1588211040e27bc4f989f713d214c413e8e2313f2373446c881b13920dac48489fb0f22367413189e684fb01143e68207845e02c43e380450732388c0a0c27d040e0ac452d89e514f20504148cda3141d081e0228da30562230410388e284fb01141c44261947e06ec4ee4257939a06ec508422fa52602c2108c23100f627aa058c22f008b02c40d780eb003e0ddc19b83b9069a011406082530c0a0e0c1f38759263a4c6c6d780b116de1f5c46891190522194c5b84045803e03ac1bb931d1fbe36bc19b83b9069a1d6498d865d016206bc14884d309b2151c12b89d508fe0114391891c803f007c0d780b082571e642af40cb8a26032a030c91f1931007e075801f04ce0a8200fc21100c20a84075827d1696497c2ec82f101a2035409e83bb0256022c079845d05f60b5c14e84d30a16098464782d70162044400f834305f231f2130ccaf08e6327a030c0eb00c20304108850b09920df417d8bff193202c42898c7b05de3252030c2110162098426c84c90a8e11fc030837d05f602c4075827d06d6144c269854b191e224c08887eb032e02a499a4211842203ac0c682a185f62d3a108c0eb085e0b8410882fb09b202c4264893d109e144c2a588912232326464b8c910d4a3152108c2fb012a1e6407586290b1a235415085ed042231ea170c2e105f6136442780eb127a2d3c2698c97191e11cc13e42fb837602c2170c0b101d61e642f784ed225609860dd8b4e84af2d7c22f8b5a848b247c5ff4025877600920f4c1af094506360cf8b4b24be03540688625027a0eec0958408816313640c6931d01d602544518339016217b421783dd15ce2b5c0e7c591075a050a0c6cb05031a07a417082a701d6073c1bb8daf0eb2095c122853504c20db44848b08848b2a3454789370489063617082a703d203ac0e7901d06ee0cdc6d7875904ae0bec0c68ad1158e2b3c32380c10a220db488b86050b79063607581cf03d20b84153833706ee36bc3ac825705f60984288836d061e191c0c685bd0c0a445c06084c915e90c3e3ac8b0884c307a4583418d8c8e0a4c0c68d690482098488d42fb951a16545418a8f126e030427991171306238a12bc25715550b8655e80eb039e0ddc19b83b906963f7c04a86bf0e2e1eea12bc0eb0b02073a0f4c3e7039f2b5c12b8ad7160a03ac0e788e104ce09f40f482f1160e2aac45588dd0f860a141708ac883d32384075826704fa07a4554830f158e0a1471984d315e5073e58282a903d2073c17d8af0839f0c3c0f4850f05520d942a580eb04ce073c448434388ca11ca0f4cad704ae108c18781e911c2134c56b80eb04fa099c5828aab050a2bfc7198ac8867f1dbc29d41e583ca179217dc51b05f50cae3bd8434808b4b44022411b8eee046a099c53702650bc61f282f085c30d84170431d8b5e03fa18bc6ef090908c615382308467108c11942b182be13ba083c405020d07a658282b109a603ac13e8267061e07a418b42b189b20ac218bc2a9061e14442a541e99122224c88c88d303d21a7c588430f861e06ec641801f8376007c64b430f95e22c1c00fc01f01d50b2e0da837484fb099c03d40eb89a603ac13e81af153509f616580eb899209f498e80ea84e70c0c3ca83c081d70c3c13e80eb062e0c743ac8273035e136429a832b160909ce0d783371d1e2c9459084d907260e5429a8aed08ca0bbc2a58ab5112247d43fa911906860d141398653018a1904837431d84fa03ac26c8759063a06bc29a860106562c8c586854116290cae21a89d4863b06bc58b8acf164a1504587431784fa1d640758e3901d60c5c5be831d16dd0c5e075813909b20c5a18ec31d086a2dec25e8b74863b2a2c21a8a8c862f2cf45a18b410a1a2ce2187cddb04f90b9e308898a85c30e147f3429185222cd20b5c78d08ee194410586ed02d50a5e14b933485b3025431142cb81d62caa04bc09705b10a5e97e85ed12810a560d78b4e84fb03ac137c55b04af06d42bb415b842e056a0ffc293060a0cea0e7d11903d22c220d0cfd304723f020adc78505e622342fc852881f708940c580fa828302cc67c85e1182903ae26980ea822b06ec64c40eb81d604542ec814102b606ec2a382e1191d056e57f8141822a176407585470282) (q (ReplayFast.packedGroup 6 0x4aa01dc04501ae01ea00fc145252601ec0dc8045142a00ec022807b037200ac06580eb14be054400f817503162304471808f146a2524506408f8076011403d81b9011e03ac0ba8373031605c450340eb828a0f8c01dc145008a00ec94981e48077011403d81af037227a40a2801f005600ec04784f311c6234c3eb885b0c0a06d41f4401f808a01ec0dc801f148e4a4c00f804500f606e44ae8a47073228640ba808f06e6062c53b81710521023e03d80450372023c0a283e3101e03aa047c5471076376c0ad407b82ba011456b807b011e2af4015803b03f204e2047c07b13b2041406f8b010056014c04786d91592007c9498203055200ac01d873901de0a742388b0d153a0cac574410593b206cc4c640ed868a49da03dc511005627640d980ed00f60412076d293155627640df808f02820db415885110056139447188d30d3e1d0430281b51602130458680ed15390506015814100a62aac00f82a90a2200ac1778ae7099e2bfa0dfc36d13b206cc15884072526007c54785330a221ce40158a8b0e12238c46987410bbe18140dac0c1066a445a022c02b008905765838ddb028b00ac02289248257037c52f408f803e2c2203ec78d0dee051200fc01f036a1f2c03d401f803e1f1c108401f8f8e00ac0da85451696007c15f80cb04ae098437a88ef0f16235c0a8812b204601f4260808f03760a144e88e3313b5023e515829313a601f4153802b02ba28f4092808f0d8635947f282dd1f75007e3e3802b003d06d63e3826e824f03f4093417f86361d7c93b41718056032c39580ed044a23444258a5f02a228c2075c02b01d629920a2c3a112f2141c4a386490bda244c0394115894a136a069c32307a902be0338154813b04d4515402ba52202bc015809d12ed02be01588ff013b02743b685470d8220ec264809d813a00ac45280d2805700ac3b680af022a150c23b83cf084e06e42744115899202be04e802b01a61de40dd8b1880571db4015809d26660774057402b813a1db408a814503b200ac28e81bd04c1051608a876d0a8e0514360883a828b02740574115813a1db40a28115089a00ae015827f06960d0418b8171104a0b0a08ac145022a1dfc1654115828a156a069c09d192102be2e48c90813b1db490780af013a1e0447e409d813a02bc4c88c94815f02bc3b68115246a0274069817f036a1dec0dc8a64836b06e4531417f8eda3f7c08ac0af0f96034c08a87810529045605787cb01a602740f440d3815e1db404e80d30f021dec0bf8115246a2c1a08ac9d3022a08fc158417f8eda3f7c069878115ad056e103895f0bd502be94880ae81a7027458240af815e034c04e84af0eda151c41d812b0f021dd40bf81b9131e28441788b9d095a0bcc5a5925f02b6280c2a48a2b0dc61904062812d147a0e2c0df417f8e62274c57182b1173a151417983a7111a14ac44c412b918606e40de8ade815f0274057878103762c12057c559169e04ac3ba80d3015e0bc464c40af813a04ac3ba80d30eda3264257925f09a604f4057807b054e08cc56b412b813a3252069c09d01a504563a587810efe2c8206bc1af13190276948809c81631924441409d81ae02c42578547055a26cc04e8231039620ea04ec0b10eda035c0bf809d025604543bc81af169e0a9c2a3856b00f504ae095877915ad04ae3b680d701621b7c0bf82b1013a2b8c58889e515fa0cc426c8eb115de117c1e68331054e151c0da83b109a2428c2ae807a816302c43bc809d05b502c609580d703823fac05841f392da028449741c181ae070423d812b0eda0f3c05841c1895e151c09584da82bb25b405081b9157104ae269876d01ae0b1c26c80d70eda2b5c0d7812b07d617b40ae838d06fe17c431485ef11461b2c35384ed00e608b412980b901c615dc1dd81a482bb23dc6478c7b176a0704641412b81ae1db40958095067205742f685ad1b15070624083cd184a04440f9903c82d7408c14b40d7813a12d2050c10b021e2b6204ec09d014206643e640a1813a080405081d903810286100877f013a1db40b58231042e08bc1718381014206dc06b422f840202743bf822e842f278c5468217056108be1588a648403027410081d90161080604e816b04621db410082e307022d3c050c2e30141080604e80b082d71db44c3816b0402035a10bc2e30919027620f809d045e085c1f281dd0eda0ecc0dd83ab0aee12b41798b4b24be1b8c32080c5025a2bfc54d8aab037f1ba44149228813b1d44331822f0e721e0c47687fd042e07641f2809d02be1db40df823399062d3c5da8c8f184a12b492f903d0dc604b4363422f845e06d42ac822f8eda08bc4c38232845f1db41178233969e1dfc5b7422f80f60634153848c828b35b40a242018466217a0a0c141019606e458240cb808a032c03d8a2100760c9c09c40cb84021f2c0658243045e12f40228a5c845f00ec293822f04020e9c2a28733028212bc0228a3b04c634b410042638e2610743c8888c840308bc065836d0e721cac0a0853100760114121818b097a09f4150820104c60ae416a8a07058228c216ac04514da283c28684cf14a10b065fc80ec85730504131873900760114077829d08e228242868a4c854315cc09680d90746290c53b8a6b053a28d4149838f0afa1b9c17488e303de0b543d7429d84c60afc27c84ed0ae6) (ReplayFast.packedGroup 6 0x2ee33184d7023202ec32e8573027e04f41ee42d19fc63dd4121c195037502ee05d8d17012a090a05dc09509ae046433180bb04861974188808a8487046433184d70486075c1d180d90ae64d2407880e9077602fc23f42438232135c33180310f5a1d340b88f4d04860fd487142438232135c33180310f5a1d348508f4d02e2090c88184030cfa43dc885844708fd090e08c84d70cc600c43d6874d2142166c4638fe305a203a47ba819504c6098408d80d904850b46372925922161a0487b40bb89ae04643318171017611fc1eb80f301e203640eb865d1e620fd41fd90cb21d2011c16840bb87320e9c05f80c101760eec7f881a701c613b427c8e5904390e9e331817109ae046407480d903ae19747ef872303460cdc269923f0441087619b84691fbd068e0d183fb07ea435208cc4d70bb204643ac808a82332d2c06887e70a8a0e9c08c85e70f962384036821c87bb03642718d8b0c7a11fa1ebc46106390ef61f180fe82e305c41de8ae7036e292a0b8c1711f6e31ea1dec4d702e104ce79d816d1fb1014e74588f0809f132c80b8c0b07ba164c1eb858b0cc63e0431d901702660ef426b80ff07ce1d44029876f0cba442c261804e87d3038c7b943e787ba0f5c7c0858b0266405c1f3859d07d20fac2df8aaf17221fcc5f543eb956e2e5c3f98bee87d330242df8c0687cf405c09983d70b160f747c083bd09ae03fc2488c1510de2f9a1ebc7a907b904ce80b83dd0b26304a029c3dd202e164c029876f1825014e1eb848102660f742c9901718262fcc0298be70f5217d21f1c4751c150f761ee84d7202e0f8c50a43e58a7e14943cd855687c706dc55543dda02e2ffa1ebd017181509be018826e87ab11f45de43d18c162f121e7c36d0b790f2e2b188f4877b18343058b8c82cb401485581651fa10ed67ee901502ca42e21d5cfe11c4e42fa1d0ca990c1a2bea0f5c1eb165218345b1439592f62d821c9caa312a22be21c8c67d11610e3618382930d8638421c5cfc302da3c4a1c4c59d02890e1e0958231060e05121b2c3650c76422a1c2c59b0b421aba1c1c22f057206b419342dd91f6242c33b868721f508b611683cd05b90e06131877304c10df637686cf11150da62078041254909c61ff8368803f007c1384375803e2c2a1b6c01f1b69075e00f81d68063007c01840ff803e03fa1b4c01f07a104be00f812e86cb007c4a94363803e282a1b0c01f17250d7600f8b368687007c50b4331803e306a195c01f19a90c9e00f8b1c863b007c6654317803e11b2187c01f17ed0bee00f8acc85f3007c61142f1803e316a177c01f18ed0bae00f8c7885c7007c53442e1803e327216ec01f19fd0b6e00f8d0085af007c5ec42d5803e33a2165c01f16250b1e00f8ca08587007c68342c1803e290215cc01f19550ac600f8c88855b007c5d142a9803e288a153c01f18550a8600f8c4a853b007c6264299803e29ba14bc01f14650a5600f8a728523007c4ef427f803e29c213ec01f175d09be00f8bdc84d7007c5964267803e2eea131c01f15b9098600f8b1e84af007c55f4243803e2ac211fc01f183108ce00f8c008463007c530422f803e2e02116c01f1989089e00f8cac842f007c5c14211803e335a103c01f1a25080600f8c1c83f3007c5ef41e9865e1eea0f3cfcd07e63f420f2cadf03622a2a0efcc97036206dc54641dda02e22320ecc3db25a2010477441cd96ae1dbc5aa41cb994a1dbc65141bd8f1e06f40e0415b8a4a056a0e0c3a5168d06f6453932681970d0482840918be608e411d8f54811700ac012c01f004a135c20d4049803e06b459b40258196135c024925f0f962d2c068802511c201b4331808b06720242045c01f24be1f2c5a580d1004a022c09e88e100da0e9c0c7873300620e040e6846f185a087a0dcc01f175e1b9c5ec41b3803e2de45c18b8f166d032e00f84d70092198c01887ad0e9a032c0c6c01f0835032e00f80cb031a30fc00f86630062099c2b980d9012a04b409e813f01d218f44a9863b213e0a1c0dc8bde831b007c33181d70cba09ac85040cb803e198c19283d303ae19740ef90a08093007c26b8b03037a007c02484d70062032c0b5c01f19e1032e3c6818d0919012600f84d70062032c0b58b1d1a1e335402481ad1701012600f8031009105ae00f80cb09a6135c01881c102d62c6c6828c490e9a12f467e416b803e135c018816b0366335c024c42f070201220d9c4d70ee606cc00f809506724bf42f684d9247e073c66184bd198105ae00f84d7187d0126217847707d601240b582988383007c26b822709a6025419c92fd0bda136491f81be8197007c26984d7006207046878b1b1a0a31243a68d1119fa1cac28d818b0a6e032a0e0c4d709a6007c211809506724bf42f692cd09b2073c65e41bf839e27520dec01f09ae0d720ddc01f160506e600f8bd903fe2eba0dac01f03cd06ce00f84d71605032e08884810d3e234446d84eb0f82032c28c41af8c1e2d320bac44925a105c600f8cbc82bb40440cd8f9a82b71e6c2824145803e30fa0a0c01f19c104e600f8bd08257007c6344105803e2daa075c77d0ee62e1a06bd2930055032e28b86c3085210ac2498742811f18343058bb280f7007c6794045803e303a01dc01f19e900ae649801f803e06ec0de804513b1007e00f8045005601ec0dc803b0196))))) (q (q (q (ReplayFast.packedGroup 6 0x15548b2861d0a9a11d411180e71eca03943988fb5034a0e7c0be84c30452223c194422980ce2e947f78154844708a41118031028a11d4185837f0e6215542a691650d92181430e80190146142424f86b50792121c07e81870ba603fa114c4c3006108963cd803084470c2c1bf894a814710fc21080a301d107fe24f86b50791056e142806081b303640b8414586fe0c2c4a580310f3622e43e7837f02b61e7c018879b0616178c90790bd0f36135c26a80ff024a05c4155814483ef11840b841cf839e1a143419076839f42ac3449078828b05143f6814b0142118440a83c5075e0f1a0bac5b102e1050e0a1868503ed050e7fc866d1fed04360168587080248da085c14302e1037e2d091c08143057c05040db821604345d040d9844a0fc41fc8f1881870a5c18282a8812f0e149524085a02e001c0b59293202e00ac80b800702d60364042809702e2025407480f10446030c0ba85ed039d030e2698085a02e001c0b58085061a037c06c85730186405c00380db02d5021680b800702d6036c1148573025a037c06c8b4b202e06d404282a905820a5414b82990ee607fa114c0df202e022a042d0170056405c06c8b4b006208a40db80848453405c0af80d90ae604b406f8b4b04ad088e19780df0ae6405c003816b01b608a406c812d169600c412b8223010a03c423b80ed81da03fa12bc25704c20aa41608295052e07fc14c4261836e089e15382c705f2089a12bc25704c6098417d81ff059508a606f9017065a022a111d01700620e8c06c80df16960254003816b01b60cbc10481b50f46180c320822304520d9c042818b05c61dcc0db829485c70a9c16382270df60bc20f1c41703c605c2148d07504a70f340b841e7a2ce0492036c06d0dd6087c05386ae828b094c0f34111828a0a44154811105c5094e1fb83f11f9d08765a881ab15b5076e23e81b48347001c41d40b9a63a0cdc8a3839b06ee47d41b6865d1fbe087404a8399069a1c8c19980b903b611c4060825312e2068c4ea40b981e603c405c8916843b025410e436786ce0dc4133436580561dcc01d431ba52605aa0a2c37502890be636c82f083ef19d4808417f82ce3bea07bc49b02fe0c6c0fb82f909560e5c1dc8763068a4c24385821901ee07b4949914c863f424c33490948617149401842f9863e0be2184c2a10c1a310217cc39d12ae47d2050c1f301422ae217bd07702de3f020a5cc410216052a15cc2b91e8619b47a442b98cca19e47a642ab87b23a2c2334225a1460fd478d419786120c2c17c4119854e0ae4170869305e102161c08326800f001c0dd81b7010a08c205dc6630f5a1d341b6865d0231021626c80ba800f00ac018807b0376001c1cc8da30271001e042812b000e1dbc43f803a810b0e641b9818b0e560214022819711a2007c42d4197844a212c88a8144810b037c3e582d500761dbc155400790b6236c3e0851f06e60bdc02284ab0f9615cc1e98145000e051c118810b010a065c059831c85ef054416a885b11a244645c78d2d00750b464cd8a62857f16e42d99102855f04f4015427995e206ac0db8b4c848b177454281b115ad02b625280ac83c7078c1fb870e8457275423081e583ca06dc0d58b54840732146298c8d00e2321a0fdc0eb1709078e38783f107f23c8a030c24500c2300a0ebc7f1209506e6278919c8343148c253898109f24baa063c1c5018d052e620810f161903be3cd8dba81db06dc01540a781ca2d2a00fc03100f61df4948802a800f00c4003803b0ede01ea003c3a707320ea41ee80bb02e2198c0eb80d90406037c2b982790456007c0a580a7066a0ee41a2906f04ee45348a781fb041a081407680ef011208e40d090e7000e42b2077c0bb07ba198c1d381d70406037c0a580ed014e03641cc833507720d1413b820520de453c8a681fb003e039c1c3809081db0ab40fc836305ae1b6413e40a783ae0f741d380d90cc602ec06f85730296003c1cc8203241e1c941dc8663068a0edc837914d0961007e0b880bb07ba0e9c0eb822b01b215cc15f84f909da198c1018399006203bc23f80a7003e1f940a3814d0c7a03a4020845903c60f2c32b80ed05ed007e1d381d7003e190417b8345066a47d200fc17101760f741d381d704560afc29780df0cc6080c018801f0ba21a3c45988b52232234c0dc820704c222dc0fc41b98eb61d541c781b905de216c17d40ef81b215cc13c82bf09f213b406f820300620d940778fc1001e396419a808920ee05bc15782a88457037c22e83d701de08c401d814505aa1b64095401f874e075c2b9866302e20f7406c80df017609e41018031045642341b280ef1f823dfc847801f066a05bc83b422b81b20e6406f83e30ae609e415f84f909da080c018847f01ce029c115845903c60f2c32b82d08457039c0dd83fd008216ec0a6822b1efe0b4620182d0845708ac31b8fc7037207e2115c1951eba007c19a816f04550f8e078814301d2112423f41d7874e0f7405d817107c60fac331865d03ae0e642018da307cf0f9c0224403875242541f983f707f642148468f1507fa039407387251fe2445c83e82790b763f14003903087d71c8c1f143e7850604e21f1d20f074d0f7626383a781760c4208dc1b704610466850811902350c46015813f846204f60db81ba82370d840fc811b04cd046614182870465) (ReplayFast.packedGroup 6 0x7c07f853906c608dc19384491ed5007e00f91011e7205cc39290b4864f3ce418fc2fb21a507d6829909301ce3dac128823703e90c6618c82f905c6439a18cd0d3060a432218bd0e305f63d3217fc66b05fd0c1e1838f3085ff0bfc83f413b82764342048d0711f4a3dcc82e825b075a0a248704039a0c2429c81f907b1f22024401c430988ea03fa172c2e521910c1e17d90ca85ff0bec78742e7806215547bd42e585f63cba170c2cd0d0219a4842831f1e290b761719084859b0b8c1858f248577134c07f421d84a64342087cbb9190e326c62c8c971852043c28a8611071906c610e81b1036e2a1a121c243199e183c5ea41af84f2183c54d81b7035606ba15cd055192e1ddc67d42b3860a3be2158c1f703aa06c45af427f8eee2e2213acf9305f63bba136cfff05f63c0a131c2e306163caa02fc05f1e660bec86642619e920bec87042438c1a0f420d7cb27035e2d5202fc05f06163ca202fc31f00bd01c662e8061193e328c0388cb081df14fc0c785250f3603bc8b286c903921b2c2e684a883b33d0c0b990ba83ab07dc641417f81f208a20a5c15f0489036e1c98a9b0c1e0e82047cc97011e036c5de4107820e05b40b08f04820f05fc7d640db8c1a0b9c666405382da07543f6815f0222014c0fb87a50295014e08382d31d160f642d480891e5e076411e805301b62a6a0eac7ed1d160b4c08381d50486267c0a5424383ee0c347288f3683ab041c16992d11d161aec3f6816d03a9041e1ec85a505a64b4474585a90d76057c088816d04863ce47758f0b1e7a0ad42aa8f410e76057c0888555032a2b042a88106848705b416992d11d160f642d483db0d76057c088855508fa052c15c896f01d209d437c41d586ce3ce20e3cb67035606c456c418da5a20b4c079417185f63c7a0a8c2e104a60ac208dc1bb02a2046c0c64151837606dc118802502a2063208dc26d023501f6015819702e2071c03e8024838f0cdc0b54171907635b40b8407d863201f20c2d0ab05f2428a061c0071ade05aa031c0c300c60b020b8c1a302d5052684382fb1e2d04ee17d8f3682533edc11841158596055a086c54904c22842067ca6701570ef4118409f86824a52031c0c305e20c1c1534029813e00a202fc2e31e65015e39d8c96805b00b4647402f857604a2016c253190500a621e8420804f00b48168029004e104c78384052052015c2d9810c804f00a426a8027005a078c04c8028804f00a4016840d044200a42068f0700ae00b481685b30112133c3908725206640dc2c28683052a0c5c35788a907c20bfc7a98027015500a6016902d03aa00a426b805f205200bc223902f08920944014802d205a0c347838185030249340b8405f805a0be4816402f805a40b41218029005e3c1c26982d2805f00b4186902c805300b48168029061a3c1a014c0cf204e00a4104901a805300a4257802d205a16d406790270e2a1c8481a90330d62017c26084c304c600b481682f9205204541694029838e098c0679027005a40b417c8063205249341fe9033205e04ec7f480e701ca3d4c7be809b0e2a40d419187250126052481b8fb101ea19e40178009114200a209dc02d205a0be4814924d206616d4067902704fe20f44088849249204ea13fc0cf204e0b9409d4263805a0754816405f9fd2017c172927c819f00b481680cf03ab0c1404440cf805a40b41218263019e0ff4224902f04a204547f4816906c600c423b827f0c1a05aa08ac445087611243b08dff097204540ea4263805a098c81640cf805a40b4067808908ea098e07f816f1f624a24121c2f92051033e0168305205900b60168f07082a0dc4121808905c640a446382dd249a3ec426684bf2066033c0708f53042a065481382cd02de0acc4e7424386e2155481b82430e4e409c1e083b1147600b47838727204e090c1b8816902de3fa47d880f9007a039411484bf2345090e26b837082e3409c7d89033059a0acc156803108ee0c22016c171005a022420882fb2052498c7a988c704863ec20eac0311ea63ec40ca844708ee40bc128816b064e183454d4171805a022420882fb2052231c7d8816d08ea098a016c30b09aa0db4185840b2052198c0168171205e16e431941718cc60c2c0b891cd03a90dc639190370bda0a521b6c29511990a660db8af084d3191c13441cb86da072c3bb829886db34344408ca686d30e148a643679e5a10c47754353835a06ea19bc00703190cce16d877305c10ca618282f921990c860428104862f0fbc2eb417187de0c5a03ac07502e10c7e1ff8170861b0fec0b8430b87f205c2182c3f702e10bee1fa817085f30fcc0b842e387e205c2138c78d06f9099e1ea826684c7102c1314053a5a2014a016c02d04e100961d4802482f302f41a940ad82f202b216ec59b06d10b2e7db8006809f013c00342c7a17a00c203cc79100f10aae0b0816f1ff50aa60a2863885332204684419789861a5414c84c91075030e0cb80c28533001c477816a852f48fc0f14295803e05aa145c4cb0aa2153494d405b8472163c12d828b105a20ac457865f00b5098e07f84cd0d7507ae0f5839484c31524190422385ba242c111831e83fb07f42b84223921619bc33d909a828b00c426b8144810702340418022828b00c40a2847501fe088c6ed824484af05bc0b48faa84470c2c1bf81450062)) (q (ReplayFast.packedGroup 6 0xce404a821f044207bc0e8802b00921d6405c83e700c601e414a816b000e02841ae823f06c20c3c1008241067a1cba050c079052a05ac00381fd04d609f40fc826905ad018e03c816b000e00c411782ef040e0b0c05082690661012601583390122025411081d1011607a4058807902d606ec14a8007009100ae0dd802b02560b540488339012a087c0f78759260602cc8fa8345072e02e403c829502d6001c031821703f20a7442d88d111b61fd43e0819d018a138c054851909a60b6a059c079052a001c018822f05de081c16182a105260902031c079052a05ac00380310afa14dc47188e911a61fdc42d826b01660ab4031819c81a3132411840c98e3a0b22059c00704d609f409a82d68163001c0188382814301e40b5803104de0a0c19840918e4e44a40154049887207f4024407980f204fc06b4081800e0412015c007020a0d4c0154079804a02542f692fd09a6136414b4007800e05ac9498311099201e4003816b012202040454091804a362c06a80d1012a0214196811f030e0eec35c8d2903c10206003831a80db3a8c01cc08d0071018e062836b03160a4c19d86e70afa0ba447181ef04ca234c13b833110b60d82022c657044500ee131813a8073011c079402588fa4a4c0ed802506ca11f4949802b08ee00e407f847d027900e623e8038804b11f4018807b00c611f4012802b007611f423b8045063a037405981ba807711dc23e806d004a021418082ba804b11f4040832108fa009409c808108fa02840da80910c2200ec3ca839b03760414059854505e6448434b83e8807706d408281bb00760e3c02280fb0f4e0e22040c47d08ee06ec0d58080814311f46b7812a812311f423b831c80db11f423b806d0639020698e80fe80db117423d802508fa06d40dd81410272094c05986d480c711f4012813880930124119405185f2421a01cc4d300d90096012869d241e11f401c83c3021100969498025012a00e623b80ff08fa0aba012d29308fa009403684e705bd00962f680250eda1a9c30c862500c64a4c23e803108ee11ec06480390646034c02880910d9a05440408773014100e62f681bb03d206d401c80b1055e03fc97e84d30492091c9178332819311f40dd929308ee11ec15192fd01d900962f681e908ee11f423d929300c6009407f80310222032408c84c1044d044609e80fe804b17b497e83c306720a8c04884d3099200940a840638bda4a4c23e83030f76018c084c4c90115018e18187bb00c6032603c883a818705c485440b1853a1dcc15340a1845a0caa040c2db04a6084203cc0c3023600aa036c0b108ee11ec3c6807901923ac4162806d0056043c04a810880db01e406482c50056044408480a1016211dc23d878d00f20324758806d025e19441d282b7264a082c27b8711053602040df411180f2032408480b108f611dc758878d014201b40be8111021e04bc1058711037d04be0a08139008a0c741408290822301e406482c50055043e1d683b102910426058847b032e136a058c079021203243c682710d561abc32680b08213042403c831500f90426064807904e21e342f682550d5a0a7c375837881930cbc03cc19700da03243ca8fdf0222049419a80788193065c036808b107501e603c812f02ae09cc7d440a180da028417a883a814302e40cb83c3011501b63c680850a8a067c4d585ed020601b204fd0db05f63d0204cc2cd05c9024678c830d2149012e78682f91e2100e6178877305d5007e00f869b00960a54073821301ca1c9c10680388097024400f821301ce039423a8095042a083407f87230b861a6c2f484cb09861c741738fb7007e412c02580990cae453c32e85ff06de35cc04f834b05160b3c1d581c5039602842bd8fac81331a6c2e185e91f6e00fc0de92a70cb617fc38884cb032e110c23a8251009600045a3834b06821c74173828b059e0eac2ed81c50142043c2598fac8123007c34d8091007e11d4072804b012a130c2a685510452007408090fe8123007c10680e70d36084c0728295042a00e601c87230122427a00fc0990212039400f818301920be47cc40c9833208dc07380c9041e0be47b5825920a5066617c9092819303940be8267046e07d403380e704b60be47b590b5013617041d6816f019249b41448fd70332414c01e92210346130c0f6423785f241a20f6c66308fd068e23b847502d6001c11b896f0cba068c88b839b222a07b2133c0ff08ea08c211bc09f23ea20ea0c1c17d01ce03948418f951ec64194869809b0b66096c8c080c9101a45e49679045041e429c1d681830d0a43842aa823706864a5c1604237835606ea00fc10902fa039c07282050412007c17c90831f2a3d8c82290a70b124b3c11b83ad1006122c8ea8423051e198c3428bcb21c1007e12890931ed6007c829855522020ecc11b912c821304242e5809904ce0be48078095040a007c1848169041242d2133c06901ca227c07390831f2a3d8c800819b012a08148228251046e279c1048169214d042607380e50132042417c90931ed63e6497b90690136170406441f585f201747cc4109a1063e547b190010212419200fd0532126007c07280e703ea3e647b58251000e021411b816b06c2096c12f906921f61a7410483c1018e099a00fc31f003e05aa18fcf3908ee03fc0b68fd725120c7a00fd09320a6) (q (ReplayFast.packedGroup 6 0x66c5aa4131813e0be41868f2a800f001c05f80bb000a483a091c5750552200207bc0b100c6140c28081710792174a003c0bb0046038c0128007028a200406d81a501620f2206dc053011d0346281850101ee06940ff86c8817b125c25440078046140405d80250c76038c05d802500a6018c00d824501ee001c0d2408f804a091400d402380060064302800300320d1c1a7818f0176009405983bf22ca008c05e80db03d606b404740238162000c0c981910046039c01280530036048c6d580d100de0d3c1aa818f00c61c446ca815681a302fc0018347069e02cc1df818f01ce009400d91ad02b60792014c0bb017e496496882a3008e1b942b280d10052037424a8131000714241a4800282630d1c1ac81310311056e0ad838b061a19e478b415b8cfa1a1400c87d48263093c00a4121804a0214179815b009d047e08f806316021b9c564411f96121b8c08f84ad0295046e80182e32019015e058815f0306015c0648111823a0912064c18d022207dc0649091038e013c1428c8e82230a6464140c983ee087202bc15f00ae0b2c0a8815680af057c05880570572050412240578cc6032408881210236055c0c684ad020604c438d86fd0e0e073c2fc80ab06320ec402b41838596126c0ab417985c20c1c04c82e105fd02be0bd87f1015d024e0bb8093007a051e1cf81470ed502ae05582e3060a435a0b2d07f060a42020a6c1871fa104de1828ffe81d70be483f40ab865243aa03cd0ed05f2433a002c0c501660012033c323001d0016112863b02f2060c39181e30e1a03ac05587250162014c03182250c76243403c876d000a059431a814d00ce04e40828341069a03846fe40678b4603ac055872501621db40028067026e246a0a6c0ff04f206c40e3818b04a6433c85184b302de3ff48d18fcc826f159c3028019010a04dc41786eb0792448447c814c831708ac13c416581fe181400c85750bf614241e48eb902ca0b8c1828257214905960b282ab030f0be47e6418380724082077cc9f04a63332003c0ef000d05fe7bd800682f708a400341718516001a0b5d169000d058e235800682a3116c003414187ca001a09fc1d7000d04f60d08006827706e400341398d32001a09ac1bd000d04c60ee8006825f0704003412ba226001a094c561000d00860108006824f07c400341138226001a090c443000d047e27a8006823b162c003411b894e001a026c04d000d04662e2800682234c8c003410d9f6a001a084c1c3000d0416825800681f73e0c00340f78352001a076d197000d03ae2a7800681bb153400340d7897e001a06ac4c5000d03462908006819314f400340c58f4a001a060c53f000d02fe23c8006817711d400340b98f1e001a059c555000d02ae2a980068153154400340a38a46001a04ac1d51929006e00d8a6281231744186804a80fb07240a2890c80eb17ec0514045800e0c0c0b9816905ee3c3c7fa803d024205fa00dc00709aa001c07f84750252006c07980c10152281c51d8095050e42241868f0e803701cc00380a901fe11d4331801b008a174403e8e4905f2020483f853f010a00e403a82230156197203ac16325d101160598605012202040038129015203fc23a85230cc602140278075021a0a1422a853913a601141098eb48123001c05480ff08ea024484440b3800e04a405480ff08ea01f484590890e7a001c07f84750b160214385893910d202ca03ec129010201f402740b393364232022c007007a198c20688c7094a470497485630aca158402240a9800e03fc04a80a908ea078c00380ff08ea025405480f3089e088c22080bf01e2148c3318081010a1fc425d865c815301cc00380ff08ea02a401c80950cc604a439e808501624704974896f044502c626580068153001c09480ff08ea148c331873d010a013c03e85610cba0b4416e40a18252277451f81ad13e5025600380ff0123022c39e87230b15022e7db8006810304a439e407d850a28ea03cc7a9000d01d633180ff01820432032c305061a3cd2029c4d7000d000e00384fb06a21554039800509ae000c01280e5077e3ed425387310e6603fc0f2905503bd000e003847d000e019426b84cb024a01cc2aa80030e6e0d6c27d83510e621ccc1ab8501023a129c110821b01fe0c8c029890d0c763a2c5ed8235049a4c8472e808080a7014c03a816d1b9237144188db680a73484029807c80e713540034065800e1554001873706b61cd427d83510e621ccc1ab84d70986132c26a8a4f059e0014253847d251203fc0e5808b00f234d407380e501f2093419781a50c760b2410c803100ca1b6c039813102862f4a03cc07900f9022e00183570e4e032203cc173065e01e2040c07d02ce1d940bd826c80fb34fc17c8d3680f7142425081268037001c002876d003501e669982fb1cd1018e261800680933ff417c9004806300c40e68b58806303ac13f81fa8057019c07440078376001c0d58080800f024403c816b006200ac118800700fa132402482d9017501260458091012a07a2003c3250376024403c829502d600c407b84c90eb202e40038207040207e40fe81d12661001e018807b01721d6407b8079052a05ac00380490366412413540498a3e3fcc1af80b90eb203dc03c829502d601241b0860d079d012603c816b067e04e2015c0d1046206ec048807902d6) (ReplayFast.packedGroup 6 0x1c9c11d84330782430c1d6842d1765003601180bf0176002c1ec8005001a19d487087270782031c016400d817e02ec00583d9000a001c86e8f6f05f63d0c0728fa1041a084c836825920b10026006804b212500160028043017e02ec00583d9004602cc018800d0012027c193400d8096440433a90fa8013039401880b301ba02a405f80bb00160f6400280430046001c00f8029072219fc7b690db1f3e08ec21980330136017405b87d10012000c0a78769001a0074052803d202a066c4a18b2900b20944065802f1fb9002600380b31eda03947cf809b016e1f4405d84ff00a240540cd89431652002448880f5010500c605980bf0176002c1ec80050086008c003909921263d6c840810b006210cc07280291f1a0184028804e80c3010c0728f8d004602cc84c8005212600c401480071eb602fc05d800b07b242042198e4d01ba02a40018769007a013e7fb819b16bd00f600e80b3017600940be81530036126c13c4005808602fc05d800b07b2008c0128605000a013400c803d2132420408580e5015203747c6804f00a2000c2fd82a90c6901460be84b7020205ea027c143020a066c5b3825316bd00f630280190016013402180bf01760f640118025007a19d41d990d505f63cec05480dd01ca013c0a288010c6a17ec00183c902ba04145b3825316c62d343b780ed16c9013e011803d0cea010c005804d017e02ec1ec90d505f63cec07280dd01520ecc3028019000a009431c863b0aea17ec00180d1079205745b38253241e2d3201ec0bf0176002c1ec86050032013401280050086001c8818f6d0262039415f8f9f0152037404d825f00ba03343ed87dd0fa621ac1f684af007a18e42ba85fb00060f24243837b00a603f400d8715076900f60038043017e02ec0028f6d01ca3e7c04d80dd0152002c1ec90db006600943028019046a051405a8635032a17ec7ee8003030200f475c4043817e02ec00583d90046010c3028005009a01c40288671009d013605d802507be051403f4043804602fc021804d003e02cc04886850261013601180bf0cf219f405980508087008c02180b30095010e01180b3005700ac8858671213d00ae342866d2135002e01180070176009405f802b229a002c05985e90096010c026806f00e20182037c04b220201bc87d404d8b46167c02689190c75010e01180250056453405985e90096002c05d80bf008601c4037909521f61ecc86a83b3005901c6342866d21361ecc17c908480df19d484b90930ea61ecc8408cd104a6339a021c023004a00ac8a680b30bd2012c00580bb017e01848819099220e440409087b3026203940218f9f01fe03540be8fb92029018601180250056453405985e9009602fc0308671213e1ecc028406180460094015914d016617a402580bf22161ecc027c2f921c5012e018804b0cca19f4850404b8062440c33590988063199c33f86792129002e05980dd00160d040158063057a00c42b28567000e02ec0d3814707920032018c02b00c60af40a880da8017037405480070016004401885650ace02ec1df80db021a069c31883c90005010e01180bb017e09e40e3825321c6421c33890da801700c41df80070016036a018c02b00a6018c38a82bd07820e7c047402b805602e417980ed01b500ae012896f010a014c059920f011d00a60128085014e1972007c053001d005e12983128017002c00b813f0fe200aa011c109004a0086029807b0035003606e80a9001a002c21080110005003e0f2801a800f0374054800701764b1c0738075005202fc007810b000e02fc0738029016602ec03a92c7001e04c4010809f021200c2010c0e70176001c03a92c7001e02cc01480bf04c2008401186750212039c00380b3017601d401480bf04c24b1c0078021004619d4018c3b3004a3252011c0912125008687d82f921b9003e059802901ce009405f871d0116018c02980b10e4e1c44152801b0042003c1308001018e07643a98c98801f00a407380e30176009405f804b010a0434018839f009e325c038860b0405001e0118007001e00a40738025017e02cc02987270e221c7400d83c1054a03dc2b78575025e195c0218031062e013c64b806102e63d0c39d8f4a80c342ec39d90c0809f0c5c08783b320f900c61e0802901ce009405f8061036e00c45824043810a052a018c0c7021e199c0614015905e0432007c06301660094029801b000e008c01480e701c602fc018810100860a9400a800f009602145a5810d0cba0e7c0ac806f009e009403dcc95036e2c12027c04f013e097404886672129012e05d802504f2079430581de802b038c05d83c10212046408a82ed02aa0efc1bb80148087140c28080bc801f039c0598007005202fc13080230062040401280530036140c28080e3008604341cf80b1001e1adc254872900960cbc03d404b81c62d2c01280850cba039c1c583b3192a01843428132808702cc011803100a6055c281850101620f2425485670aea034a018c0b3004a014c00d80070046140c280802901ce038c05f81050096098408380430932079c07e807b0d6e121c095812f02b600c2025c0bf01ce00a402580e3020a009404f810903c9027e33f867d013d012e025809102ce3fda097c021025e4a9a0adc1830336056c136418384ea056e04882f9061a0ecc3428eed1dfe)))) (q (q (ReplayFast.packedGroup 5 0x647cb402182de05a47ea80ad2015007e1049067211e19f402d401d8022000c252801d01ae122400b815f02c205bc182924d008242c487c900b0412083c8338089015e423c15a8035010e03d43ff88050cbe1f848c081171f2e06540708f68803b0c147ea40178022000c032401180223cfc17d90d902ce05b480980ad1fb50046008800321da0b8c86c804101624ba2008c0112026000c87682e321b2010400090970d02005c7ed84a5251248fc211905702d242dc104906b00b63e7400cc0e1123604f200bc01102c2404a008c00321da0b8c86c924d220a0104000815f212e1a049358fdb212e00040b790b70412083c8359057047200d404380771006096c8ea8f9d051e03840db82511535003e010805300360444029801b00c6000c02b80b1031a003c00b8011003219d4342867f003a00b4863401d80a6006c0018727003e05a4803900900fa007200fd0af215a170c00ec597250604d48ba401980c6014c0018045002a1c9c83b401180060a341d987270021005e00180b101910056001801181d64222007c0530036018c0018057016207dc04a82b101921ddc3be814124be3372006c00d023a003a006c00d0da605fa006c00501c217a400685a700221c8410c40118ac601a400a800e801b000c00280e10bd202c49688319229a16ac055800d040a09ec12e8c10801b1cec67b4005800602c409d914d000a166c2cc872702f200ec04c816302fe017c07d8ccd0e76340c00b8cae800b4534907800480170c341828ef6800b0014029801a800b001403d40099ae644cc6b9803705f9001e1978124800b0024025802a800702c4029800d001601340038003024a357412582c7002202fc006800b009a02ec1ec8023000a090c00f4005804a0014006803f0176001c07488cf01661c44031802702e1000e00680250036001405d80070032007407488cf00d6004405480dd01661c9c388800301ee009e097914e803b0034012801b017e0014045800b009a02ec1ec8023000e007200cc0bf000a0094006808b0016013405d83d90046001c00c801d803e00a41098251035d006639385d2801b003401280bb00fa002c00e80550bf600140458605003202a406e80530e4e006c00180f707920394082808e803b02ec0128122801b02cc00280bf0176002c1ec800d003a427c841872707820714016401d801a008c05f80bb00160f64002801d0cce421439383c120fa0ec4016401d801a02fc05d800b07b200140038149210e3d7c072872708660f04641801d04262f1411e8026803b037400380bb019644844aa400d804602fc05d800b07b20014003800d0cfe19ac18b8f7521c6) (ReplayFast.packedGroup 4 0x3ec0398063005e006c00a80e10226007c062812701420eb414f89ed00120272017c02d0026009c029816b0276031400d402d804e01cc0b4801e8027004c014c72301f600a2012c04905c60092009c00300e6009c00f801300a603fc07d80b102d2012401780c502360ec40168024805f0254015c3ad0029004e0018012802f05bc00c40138026018c00b81770182024a00bc02701f601cc00b802b003d005e02980ff004e03ec03980630162005c17b816f075a00647e6872300ae17b4077401780a603fc01380fb00e6018c0b78019002e1c8c1d680570bda3252015c723005301cc2f6800e8027014c07f802700e6036407980f1002605bc0ba40278006009c060803900520e7c0a381a68053009c03980b1247e01b40108563010a34e2013c0fb00e602c401c8027012e003a013c07301620634051812900724ba4010806d01f6014c062801b229a088c0f24025826e0122008cf03060a3c02005c01100160c2c7e840058dca011c04b8004803300640a6402386160c34802401f803e061200ac003002a0b8c0b2401f85c6007a010c00300724a9200fc3052149007620682d280330c141718fce802f0b8c7df401185663bda000c0110002000c18280788003005c020801d25d200041698423247e000c0088305011200848588209003e)) (q (ReplayFast.packedGroup 3 0x37c8e0801d002e028c22b8129229a088c045800c800300243928053000203fc08e808080030024039801b00061c9438a872700c6014c058808b000e0304081808502820474007866100021abc0e98013002a051c049832f023e00640db81f28027030409c81a5003e0d041a680e117160492003c01300060024393807300a602c4003801f804a058400c401b8006002439381e2802f037c35740158012018c02980668027002403180531eed004601180108013000c014802703c6014c0318073004e007c00480250026023400b80f9015d004e02980fb1476009c039802b003d0026029802d019e1d440968013004e) (q (ReplayFast.packedGroup 2 0x400380cf0ea2001406f91c1002e0da41118a62800b000c004872500a6001c067875100e602c40028000800f000400180090e4e01cc0588007001a0f6c3b3801500150036003800100e6000c00487250162028c09480048017002c0b08010800b03cc0028020800f000400180090e4a04ec39380730162) (ReplayFast.packedGroup 0 0xb100a6002439387250006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31961 : (runProg 6 (evenMask 217) (s31961,get4 s31961 0) p31961).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h35 h39 h72 h78 h80 h84 h88 h103 h108 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s31961 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,Z7357,(R u1 Z3 1)⟩,⟨Z988,Z4954,Z988,Z988⟩,⟨Z1834,Z5537,Z1834,Z1834⟩,⟨(R u113 Z2720 113),(R Z6356 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3713,(R Z7646 u88 88),(R u72 Z172 72)⟩,⟨Z1203,(R Z5062 u78 78),Z1203,Z1203⟩,⟨(R u45 Z2084 45),Z5716,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2856,Z6532,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z447 65),Z4088,Z7836,(R u65 Z447 65)⟩,⟨Z1412,(R (R (R Z5166 u39 39) u78 78) u103 103),Z1412,Z1412⟩,⟨(R u109 Z2323 109),Z5846,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3051,Z6771,Z3051,Z3051⟩⟩,⟨⟨(R u108 Z606 108),Z4416,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1552 u78 78),Z5305,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2522,Z6088,Z2522,Z2522⟩,⟨Z3284,Z7085,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3536,Z7493,(R u65 Z32 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z4983 u39 39) u103 103),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R Z1920 u103 103),Z5592,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2771,Z6408,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z232 65),Z3793,(R Z7684 u88 88),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),(R Z5097 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2175 108),Z5738,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2878,Z6608,Z2878,Z2878⟩⟩,⟨⟨(R Z506 u78 78),(R Z4146 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u84 Z1447 84),(R Z5188 u78 78),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2356 109),Z5964,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6840,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z768,Z4548,Z768,Z768⟩,⟨(R u93 Z1592 93),Z5436,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2554 113),Z6150,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3305,Z7163,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3586,Z7523,(R u65 Z65 65)⟩,⟨Z1117,Z5007,Z1117,Z1117⟩,⟨Z1957,(R (R Z5628 u39 39) u103 103),Z1957,Z1957⟩,⟨Z2787,(R Z6451 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z289 72),Z3852,Z7727,(R u72 Z289 72)⟩,⟨Z1348,(R Z5125 u78 78),Z1348,Z1348⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5769,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z2953,Z6670,Z2953,Z2953⟩⟩,⟨⟨Z544,Z4212,Z544,Z544⟩,⟨(R u93 Z1484 93),Z5243,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2420 109),Z6010,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3182,Z6873,Z3182,Z3182⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R Z4648 u39 39) u103 103),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5464,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z6204,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩,⟨Z3337,(R Z7230 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3635,Z7583,(R u35 (R u1 Z103 1) 35)⟩,⟨Z1160,(R (R Z5031 u39 39) u103 103),Z1160,Z1160⟩,⟨Z2042,Z5662,Z2042,Z2042⟩,⟨(R Z2839 u103 103),(R Z6490 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z380 72),Z3881,Z7762,(R u72 Z380 72)⟩,⟨Z1374,(R Z5146 u78 78),Z1374,Z1374⟩,⟨(R u45 Z2299 45),(R (R Z5818 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2997,Z6700,Z2997,Z2997⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4338 u39 39) u103 103),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1501 29),Z5281,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6046,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3245,Z6987,Z3245,Z3245⟩⟩,⟨⟨(R u84 Z923 84),(R Z4917 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1763,Z5504,Z1763,Z1763⟩,⟨(R u84 Z2661 84),(R Z6248 u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3417,Z7286,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3496,Z7373,(R (R u1 Z18 1) u33 33)⟩,⟨(R u84 Z1023 84),Z4959,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1857,Z5558,Z1857,Z1857⟩,⟨Z2742,Z6370,Z2742,Z2742⟩⟩,⟨⟨Z176,Z3722,(R Z7661 u88 88),Z176⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5068 u78 78),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2136,Z5720,Z2136,Z2136⟩,⟨Z2860,Z6548,Z2860,Z2860⟩⟩,⟨⟨Z462,Z4104,Z7844,Z462⟩,⟨Z1419,(R (R (R Z5171 u39 39) u78 78) u103 103),Z1419,Z1419⟩,⟨(R u109 Z2328 109),Z5858,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3082 124),Z6798,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z618,Z4472,Z618,Z618⟩,⟨(R u29 Z1557 29),Z5312,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2526 49),Z6096,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3293,Z7093,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3542,(R Z7502 u88 88),(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),Z4990,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1931,Z5602,Z1931,Z1931⟩,⟨Z2775,Z6420,Z2775,Z2775⟩⟩,⟨⟨Z247,Z3799,Z7696,Z247⟩,⟨Z1309,(R Z5106 u78 78),Z1309,Z1309⟩,⟨Z2180,Z5743,Z2180,Z2180⟩,⟨(R Z2889 u88 88),Z6616,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4158 u39 39) u78 78) u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1451,Z5213,Z1451,Z1451⟩,⟨(R u109 Z2361 109),Z5978,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3100 124),Z6845,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4560 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1606,Z5442,Z1606,Z1606⟩,⟨(R u113 Z2558 113),Z6168,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u124 Z3309 124),Z7177,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3594,Z7541,(R u65 Z69 65)⟩,⟨Z1139,Z5012,Z1139,Z1139⟩,⟨Z1963,Z5643,Z1963,Z1963⟩,⟨Z2815,(R Z6462 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R Z321 u8 8),Z3857,Z7743,(R Z321 u8 8)⟩,⟨Z1355,(R (R (R Z5130 u39 39) u78 78) u103 103),Z1355,Z1355⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z5790 u39 39) u103 103),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R Z2970 u60 60),Z6678,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z551,Z4228,Z551,Z551⟩,⟨(R u93 Z1488 93),Z5253,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u16 Z2455 16),Z6018,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3206,Z6877,Z3206,Z3206⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4904 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5476,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),Z6216,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3353,Z7244,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,Z7618,(R u65 Z117 65)⟩,⟨Z1170,Z5037,Z1170,Z1170⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5682 u39 39) u103 103),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2843,Z6496,Z2843,Z2843⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3885,Z7804,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1386,(R Z5150 u78 78),Z1386,Z1386⟩,⟨(R u45 Z2306 45),(R (R Z5823 u39 39) u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3021 u60 60),Z6723,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 Z571 16),Z4364,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1505 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),(R Z6054 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3261,Z7014,Z3261,Z3261⟩⟩,⟨⟨Z927,Z4923,Z927,Z927⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u39 39),Z5514,(R (R u35 (R Z1788 u33 33) 35) u39 39),(R (R u35 (R Z1788 u33 33) 35) u39 39)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6262,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,⟨Z3451,(R Z7308 u88 88),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,Z7384,(R u65 Z22 65)⟩,⟨(R u84 Z1030 84),Z4968,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u108 Z1861 108),(R (R Z5562 u39 39) u103 103),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2754,Z6382,Z2754,Z2754⟩⟩,⟨⟨(R u84 Z181 84),Z3758,(R Z7666 u88 88),(R u84 Z181 84)⟩,⟨Z1254,(R Z5088 u78 78),Z1254,Z1254⟩,⟨(R Z2159 u44 44),(R (R Z5726 u39 39) u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2866,Z6556,Z2866,Z2866⟩⟩,⟨⟨Z478,(R Z4124 u78 78),Z478,Z478⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5177 u78 78),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2332 45),Z5865,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z6823 u88 88),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4512,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1568 29),Z5425,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2530 49),Z6118,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u124 Z3297 124),Z7123,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,(R Z7508 u88 88),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),(R (R Z4994 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,Z5607,Z1940,Z1940⟩,⟨Z2779,Z6432,Z2779,Z2779⟩⟩,⟨⟨Z266,Z3823,Z7710,Z266⟩,⟨Z1322,(R Z5110 u78 78),Z1322,Z1322⟩,⟨(R u35 Z2203 35),Z5749,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨(R u49 Z2895 49),Z6654,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z519,(R Z4172 u78 78),Z519,Z519⟩,⟨(R u124 Z1455 124),Z5220,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2383 45),Z5986,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6859,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z783 16),Z4588,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u16 Z1625 16),Z5450,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2577 49),Z6180,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3318,(R Z7203 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,Z7545,(R u1 Z89 1)⟩,⟨(R Z1144 u88 88),Z5020,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1971,Z5652,Z1971,Z1971⟩,⟨Z2822,(R Z6474 u88 88),Z2822,Z2822⟩⟩,⟨⟨(R u72 Z328 72),Z3873,Z7747,(R u72 Z328 72)⟩,⟨Z1359,(R Z5137 u78 78),Z1359,Z1359⟩,⟨(R u108 Z2283 108),(R (R Z5795 u39 39) u103 103),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z2979,Z6683,Z2979,Z2979⟩⟩,⟨⟨Z557,Z4252,Z557,Z557⟩,⟨(R u93 Z1492 93),Z5262,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u108 Z2472 108),Z6026,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3211,Z6916,Z3211,Z3211⟩⟩,⟨⟨Z883,(R Z4909 u78 78),Z883,Z883⟩,⟨(R Z1735 u33 33),(R (R Z5483 u39 39) u103 103),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2628,Z6228,Z2628,Z2628⟩,⟨Z3372,Z7266,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3671,Z7626,(R Z139 u99 99)⟩,⟨Z1190,Z5049,Z1190,Z1190⟩,⟨(R u72 Z2069 72),Z5693,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2847,Z6513,Z2847,Z2847⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R Z4052 u78 78),Z7808,(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1402,(R (R (R Z5157 u39 39) u78 78) u103 103),Z1402,Z1402⟩,⟨(R u109 Z2315 109),(R (R Z5828 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3029 124),Z6748,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z579,Z4382,Z579,Z579⟩,⟨(R u29 Z1509 29),(R (R Z5291 u39 39) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2513 113),Z6064,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3267,Z7029,Z3267,Z3267⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4929 u39 39) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u35 Z1819 35),Z5521,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6278,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩,⟨Z3456,Z7314,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3528,Z7391,(R u65 Z26 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4978,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1871,Z5572,Z1871,Z1871⟩,⟨Z2764,Z6398,Z2764,Z2764⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3765,(R Z7677 u88 88),(R u84 (R u72 Z186 72) 84)⟩,⟨(R u93 Z1281 93),(R Z5093 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2166 108),(R (R Z5731 u39 39) u103 103),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2871,Z6564,Z2871,Z2871⟩⟩,⟨⟨Z485,(R Z4136 u78 78),Z485,Z485⟩,⟨(R u124 Z1443 124),(R Z5182 u78 78),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2336 45),Z5954,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z6829,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z724,Z4528,Z724,Z724⟩,⟨(R u93 Z1582 93),Z5432,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2550 113),Z6132,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u124 Z3301 124),Z7158,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,Z7512,(R u1 Z45 1)⟩,⟨Z1108,Z5003,Z1108,Z1108⟩,⟨Z1950,Z5618,Z1950,Z1950⟩,⟨Z2783,Z6442,Z2783,Z2783⟩⟩,⟨⟨(R u72 Z276 72),Z3830,Z7722,(R u72 Z276 72)⟩,⟨Z1335,(R Z5116 u78 78),Z1335,Z1335⟩,⟨(R u108 Z2222 108),(R (R Z5761 u39 39) u103 103),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u113 Z2934 113),Z6662,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z536,Z4194,Z536,Z536⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5237,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2395 45),Z5998,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3158,Z6869,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z790 16),Z4608,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5458,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z6192,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩,⟨Z3325,Z7210,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3619,Z7557,(R u1 Z99 1)⟩,⟨Z1148,Z5027,Z1148,Z1148⟩,⟨Z1975,Z5657,Z1975,Z1975⟩,⟨Z2835,(R Z6482 u88 88),Z2835,Z2835⟩⟩,⟨⟨(R u72 Z334 72),Z3877,Z7757,(R u72 Z334 72)⟩,⟨Z1364,(R Z5141 u78 78),Z1364,Z1364⟩,⟨(R u124 (R u108 Z2288 108) 124),Z5812,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R u124 Z2986 124),Z6692,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z562,Z4328,Z562,Z562⟩,⟨(R u93 Z1496 93),Z5267,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2490 49),Z6034,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3234,(R Z6971 u88 88),Z3234,Z3234⟩⟩,⟨⟨Z908,(R (R (R Z4913 u39 39) u78 78) u103 103),Z908,Z908⟩,⟨Z1759,Z5494,Z1759,Z1759⟩,⟨(R (R Z2652 u20 20) u60 60),Z6240,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3382,Z7279,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3689,(R Z7637 u88 88),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1196 u88 88),Z5056,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u72 Z2074 72),Z5701,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2851,Z6520,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z434 65),Z4068,Z7815,(R u65 Z434 65)⟩,⟨Z1408,(R Z5161 u78 78),Z1408,Z1408⟩,⟨(R u109 Z2319 109),(R (R Z5834 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3033 124),Z6758,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4390 u39 39) u103 103),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1530 93),Z5298,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2517 113),Z6080,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3274,Z7054,Z3274,Z3274⟩⟩,⟨⟨(R u84 Z969 84),Z4935,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u35 Z1825 35),Z5528,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u113 Z2708 113),Z6288,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3470,(R Z7339 u88 88),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,Z7361,(R u1 Z4 1)⟩,⟨(R u84 Z1017 84),Z4955,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1837,Z5541,Z1837,Z1837⟩,⟨Z2731,Z6358,Z2731,Z2731⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z3716,(R Z7647 u88 88),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1205,(R Z5064 u78 78),Z1205,Z1205⟩,⟨(R u109 Z2115 109),(R (R Z5717 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2857,Z6538,Z2857,Z2857⟩⟩,⟨⟨Z455,(R (R Z4090 u39 39) u103 103),Z7839,Z455⟩,⟨Z1413,(R (R (R Z5167 u39 39) u78 78) u103 103),Z1413,Z1413⟩,⟨(R u109 Z2324 109),Z5848,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3079 124),Z6773,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u108 Z607 108),Z4422,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1553,Z5306,Z1553,Z1553⟩,⟨(R u49 Z2523 49),Z6090,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3286 u60 60),Z7087,(R Z3286 u60 60),(R Z3286 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3538,Z7495,(R u65 Z34 65)⟩,⟨Z1042,Z4986,Z1042,Z1042⟩,⟨Z1924,Z5593,Z1924,Z1924⟩,⟨Z2772,Z6410,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z233 65),Z3794,Z7689,(R u65 Z233 65)⟩,⟨(R u93 Z1299 93),(R Z5098 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2176 108),Z5739,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2880,Z6610,Z2880,Z2880⟩⟩,⟨⟨(R Z507 u78 78),(R Z4148 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z5189 u78 78),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2357 109),Z5966,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z6842,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4552,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1593 93),Z5438,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2555 113),Z6154,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3306,Z7165,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,Z7525,(R u65 Z66 65)⟩,⟨Z1119,Z5008,Z1119,Z1119⟩,⟨Z1960,(R (R Z5630 u39 39) u103 103),Z1960,Z1960⟩,⟨Z2791,(R Z6452 u88 88),Z2791,Z2791⟩⟩,⟨⟨(R Z298 u78 78),Z3854,Z7729,(R Z298 u78 78)⟩,⟨Z1350,(R Z5127 u78 78),Z1350,Z1350⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5774,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z2965,Z6672,Z2965,Z2965⟩⟩,⟨⟨Z545,Z4217,Z545,Z545⟩,⟨(R u93 Z1485 93),Z5245,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2421 109),Z6012,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3183,Z6874,Z3183,Z3183⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4704,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5468,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2602 113),Z6210,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3339,(R Z7233 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3639,Z7587,(R u35 (R u1 Z104 1) 35)⟩,⟨Z1165,(R (R Z5032 u39 39) u103 103),Z1165,Z1165⟩,⟨Z2044,(R (R Z5664 u39 39) u103 103),Z2044,Z2044⟩,⟨Z2840,(R Z6491 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z383 72),Z3882,Z7765,(R u72 Z383 72)⟩,⟨Z1375,(R Z5147 u78 78),Z1375,Z1375⟩,⟨(R u45 Z2300 45),(R (R Z5819 u39 39) u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2999,Z6704,Z2999,Z2999⟩⟩,⟨⟨Z567,(R (R Z4340 u39 39) u103 103),Z567,Z567⟩,⟨(R u29 Z1502 29),Z5283,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2506 113),Z6048,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3258,Z6996,Z3258,Z3258⟩⟩,⟨⟨(R u84 Z924 84),(R Z4919 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u35 Z1774 35),Z5508,(R u35 Z1774 35),(R u35 Z1774 35)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6252,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,⟨Z3427,Z7289,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,Z7375,(R u65 Z19 65)⟩,⟨(R u84 Z1024 84),Z4961,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u108 Z1858 108),(R (R Z5559 u39 39) u103 103),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2748,Z6372,Z2748,Z2748⟩⟩,⟨⟨(R u72 Z178 72),Z3733,(R Z7662 u88 88),(R u72 Z178 72)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5069 u78 78),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2156,Z5723,Z2156,Z2156⟩,⟨Z2862,Z6550,Z2862,Z2862⟩⟩,⟨⟨Z471,Z4108,Z7845,Z471⟩,⟨Z1425,(R Z5173 u78 78),Z1425,Z1425⟩,⟨Z2329,Z5859,Z2329,Z2329⟩,⟨(R u124 Z3083 124),Z6800,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4476,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1564 29),Z5419,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2527 49),Z6098,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3294,Z7106,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R Z7504 u88 88),(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),Z4991,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1934,Z5603,Z1934,Z1934⟩,⟨Z2776,Z6426,Z2776,Z2776⟩⟩,⟨⟨Z256,Z3800,Z7706,Z256⟩,⟨Z1310,(R (R (R Z5107 u39 39) u78 78) u103 103),Z1310,Z1310⟩,⟨Z2182,Z5745,Z2182,Z2182⟩,⟨(R Z2890 u88 88),Z6620,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z511 u78 78),(R (R (R Z4160 u39 39) u78 78) u103 103),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u124 Z1452 124),(R (R Z5214 u39 39) u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2363 109),Z5980,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6847,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z778 16),Z4572,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u16 Z1616 16),Z5443,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2574,Z6170,Z2574,Z2574⟩,⟨Z3310,Z7182,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,Z7542,(R u65 Z70 65)⟩,⟨Z1140,(R (R Z5013 u39 39) u103 103),Z1140,Z1140⟩,⟨Z1966,Z5645,Z1966,Z1966⟩,⟨Z2817,(R Z6464 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3861,Z7744,(R (R Z322 u8 8) u39 39)⟩,⟨Z1356,(R Z5132 u78 78),Z1356,Z1356⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R Z5791 u39 39) u103 103),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 Z2973 124),Z6680,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z554,Z4236,Z554,Z554⟩,⟨(R u93 Z1489 93),Z5258,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2456 u44 44),Z6020,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3207,Z6878,Z3207,Z3207⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4906 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,Z5479,Z1712,Z1712⟩,⟨(R u113 Z2614 113),Z6220,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3355,Z7247,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3645,Z7621,(R u65 Z125 65)⟩,⟨Z1171,Z5038,Z1171,Z1171⟩,⟨(R (R Z2054 u8 8) u39 39),(R (R Z5683 u39 39) u103 103),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2844,Z6504,Z2844,Z2844⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3886,Z7805,(R (R u72 Z401 72) u80 80)⟩,⟨Z1389,(R Z5152 u78 78),Z1389,Z1389⟩,⟨(R u45 Z2312 45),(R (R Z5824 u39 39) u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3023 u60 60),Z6725,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z573,Z4368,Z573,Z573⟩,⟨(R u29 Z1506 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2510 113),(R Z6056 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3263,Z7022,Z3263,Z3263⟩⟩,⟨⟨Z928,Z4924,Z928,Z928⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5515,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u124 Z2671 124),Z6270,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3452,Z7309,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,Z7386,(R u65 Z23 65)⟩,⟨(R u84 Z1031 84),Z4970,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u108 Z1862 108),(R (R Z5564 u39 39) u103 103),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2757,Z6384,Z2757,Z2757⟩⟩,⟨⟨(R u84 Z183 84),Z3759,(R Z7673 u88 88),(R u84 Z183 84)⟩,⟨(R u29 Z1255 29),(R Z5089 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2161,(R (R Z5727 u39 39) u103 103),Z2161,Z2161⟩,⟨Z2867,Z6558,Z2867,Z2867⟩⟩,⟨⟨Z482,(R Z4130 u78 78),Z482,Z482⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5178 u78 78),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2333 45),Z5868,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3087 124),(R Z6824 u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4516,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1569 29),Z5426,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2531 49),Z6120,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3298,Z7131,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,(R Z7509 u88 88),(R u1 Z42 1)⟩,⟨Z1091,Z4997,Z1091,Z1091⟩,⟨Z1943,(R (R Z5609 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2780,Z6434,Z2780,Z2780⟩⟩,⟨⟨Z267,Z3826,Z7711,Z267⟩,⟨Z1323,(R Z5111 u78 78),Z1323,Z1323⟩,⟨(R u35 Z2209 35),Z5752,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R u113 Z2921 113),Z6656,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z522,(R Z4176 u78 78),Z522,Z522⟩,⟨(R u84 Z1456 84),Z5221,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2385 45),Z5988,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6860,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4590 u39 39) u103 103),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u16 Z1626 16),Z5455,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 (R u35 Z2578 35) 49),Z6184,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩,⟨Z3319,Z7205,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,Z7552,(R u1 Z90 1)⟩,⟨(R Z1145 u88 88),(R (R Z5021 u39 39) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1972,Z5654,Z1972,Z1972⟩,⟨Z2828,(R Z6476 u88 88),Z2828,Z2828⟩⟩,⟨⟨(R u72 Z329 72),Z3874,Z7754,(R u72 Z329 72)⟩,⟨Z1360,(R Z5138 u78 78),Z1360,Z1360⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5807,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 Z2983 124),Z6684,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z559,Z4314,Z559,Z559⟩,⟨(R u93 Z1493 93),Z5263,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 Z2473 108),Z6028,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3216,(R Z6947 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R Z904 u20 20),(R Z4910 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1736 u33 33),(R (R Z5484 u39 39) u103 103),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R Z2649 u60 60),Z6231,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3373,Z7267,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z141,Z3675,Z7629,Z141⟩,⟨Z1192,Z5050,Z1192,Z1192⟩,⟨Z2070,Z5696,Z2070,Z2070⟩,⟨Z2848,Z6514,Z2848,Z2848⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4056,Z7810,(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1403,(R Z5158 u78 78),Z1403,Z1403⟩,⟨(R u109 Z2316 109),(R (R Z5830 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3030 124),Z6753,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 Z582 16),Z4384,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1510 29),Z5293,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2514 113),Z6070,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3268,Z7030,Z3268,Z3268⟩⟩,⟨⟨(R Z959 u20 20),Z4931,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u35 Z1821 35),(R (R Z5524 u39 39) u103 103),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2681,Z6280,Z2681,Z2681⟩,⟨Z3458,Z7315,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3531,(R Z7489 u88 88),(R u65 Z27 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4980,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u45 Z1879 45),Z5579,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2768,Z6400,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z195 1),Z3767,(R Z7678 u88 88),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),(R (R (R Z5094 u39 39) u78 78) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,Z5732,Z2171,Z2171⟩,⟨Z2872,Z6566,Z2872,Z2872⟩⟩,⟨⟨Z488,(R Z4138 u78 78),Z488,Z488⟩,⟨(R u84 Z1444 84),(R Z5183 u78 78),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2337 45),Z5958,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3091 124),Z6831,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4532,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1583 93),Z5433,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2551 113),Z6140,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u124 Z3302 124),Z7159,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3581,Z7514,(R u65 Z62 65)⟩,⟨Z1111,(R (R Z5004 u39 39) u103 103),Z1111,Z1111⟩,⟨Z1951,Z5624,Z1951,Z1951⟩,⟨Z2784,Z6444,Z2784,Z2784⟩⟩,⟨⟨(R u72 Z277 72),Z3843,Z7723,(R u72 Z277 72)⟩,⟨Z1341,(R Z5118 u78 78),Z1341,Z1341⟩,⟨(R u108 Z2225 108),(R (R Z5762 u39 39) u103 103),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2942,Z6664,Z2942,Z2942⟩⟩,⟨⟨Z537,Z4196,Z537,Z537⟩,⟨(R u29 Z1474 29),(R (R Z5239 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2398 45),Z6000,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3169,Z6870,Z3169,Z3169⟩⟩,⟨⟨(R u16 Z793 16),Z4616,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1654 u88 88),Z5459,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2588 49),Z6194,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3328,Z7224,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,Z7559,(R u1 Z100 1)⟩,⟨Z1154,Z5028,Z1154,Z1154⟩,⟨Z1976,Z5658,Z1976,Z1976⟩,⟨(R Z2836 u103 103),(R Z6484 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z340,Z3878,Z7758,Z340⟩,⟨Z1368,(R Z5142 u78 78),Z1368,Z1368⟩,⟨(R u108 Z2290 108),Z5813,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u124 Z2987 124),Z6694,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z563,Z4332,Z563,Z563⟩,⟨(R u93 Z1497 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2492 49),Z6036,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3235,(R Z6976 u88 88),Z3235,Z3235⟩⟩,⟨⟨(R u84 Z920 84),(R Z4914 u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1760,Z5499,Z1760,Z1760⟩,⟨(R (R Z2653 u20 20) u60 60),Z6242,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3384,Z7281,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3691,(R Z7638 u88 88),(R Z165 u20 20)⟩,⟨(R Z1197 u88 88),(R Z5058 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u72 Z2075 72),(R (R Z5709 u39 39) u103 103),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2852,Z6524,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z440 65),Z4078,Z7833,(R u65 Z440 65)⟩,⟨Z1409,(R Z5163 u78 78),Z1409,Z1409⟩,⟨(R u109 Z2320 109),(R (R Z5837 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3034 124),Z6759,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z599,(R (R Z4392 u39 39) u103 103),Z599,Z599⟩,⟨(R u93 Z1531 93),Z5299,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2518 113),Z6082,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3278,Z7082,Z3278,Z3278⟩⟩,⟨⟨(R u84 Z970 84),Z4936,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u35 Z1828 35),Z5531,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u113 Z2713 113),Z6292,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3471,Z7345,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,Z7371,(R u1 Z5 1)⟩,⟨(R u84 Z1018 84),Z4957,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u108 Z1855 108),(R (R Z5543 u39 39) u103 103),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2734,Z6360,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z174 72),Z3718,(R Z7648 u88 88),(R u72 Z174 72)⟩,⟨Z1210,(R (R (R Z5065 u39 39) u78 78) u103 103),Z1210,Z1210⟩,⟨(R u109 Z2121 109),Z5718,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2858,Z6540,Z2858,Z2858⟩⟩,⟨⟨Z459,(R (R Z4092 u39 39) u103 103),Z7840,Z459⟩,⟨Z1414,(R (R (R Z5168 u39 39) u78 78) u103 103),Z1414,Z1414⟩,⟨(R u109 Z2325 109),Z5853,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3080 124),Z6774,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u108 Z611 108),Z4430,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1554 29),Z5308,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2524 49),Z6092,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u124 Z3291 124),Z7089,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨Z35,Z3539,Z7498,Z35⟩,⟨(R u29 Z1044 29),Z4987,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1925,(R (R Z5600 u39 39) u103 103),Z1925,Z1925⟩,⟨Z2773,Z6412,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z239 65),Z3795,Z7691,(R u65 Z239 65)⟩,⟨Z1304,(R Z5100 u78 78),Z1304,Z1304⟩,⟨(R u108 Z2177 108),Z5741,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2883,Z6612,Z2883,Z2883⟩⟩,⟨⟨(R Z508 u78 78),(R Z4152 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u124 Z1449 124),(R Z5192 u78 78),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2358 109),Z5968,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z6843,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4556,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1594 93),Z5439,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2556 113),Z6156,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u124 Z3307 124),Z7166,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,Z7526,(R u65 Z67 65)⟩,⟨Z1120,Z5010,Z1120,Z1120⟩,⟨Z1961,(R (R Z5631 u39 39) u103 103),Z1961,Z1961⟩,⟨Z2794,(R Z6454 u88 88),Z2794,Z2794⟩⟩,⟨⟨Z300,Z3855,Z7732,Z300⟩,⟨Z1353,(R Z5128 u78 78),Z1353,Z1353⟩,⟨(R u108 Z2275 108),Z5781,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z2967 u60 60),Z6674,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z548,Z4220,Z548,Z548⟩,⟨(R u93 Z1486 93),Z5247,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2424 109),Z6014,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3195,Z6875,Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4716,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5473 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2603 113),Z6212,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3351,(R Z7234 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,Z7592,(R u65 Z115 65)⟩,⟨Z1167,(R (R Z5034 u39 39) u103 103),Z1167,Z1167⟩,⟨Z2047,Z5666,Z2047,Z2047⟩,⟨Z2841,(R Z6492 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u72 Z386 72),Z3883,Z7768,(R u72 Z386 72)⟩,⟨Z1380,(R Z5148 u78 78),Z1380,Z1380⟩,⟨(R u45 Z2303 45),(R (R Z5821 u39 39) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3015,Z6708,Z3015,Z3015⟩⟩,⟨⟨Z568,Z4352,Z568,Z568⟩,⟨(R u29 Z1503 29),Z5284,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2507 113),Z6050,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3259,Z7010,Z3259,Z3259⟩⟩,⟨⟨(R u84 Z925 84),(R Z4920 u78 78),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u39 39),Z5510,(R (R u35 (R Z1786 u33 33) 35) u39 39),(R (R u35 (R Z1786 u33 33) 35) u39 39)⟩,⟨(R u124 Z2665 124),Z6254,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3428,Z7290,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,Z7376,(R u65 Z20 65)⟩,⟨(R u84 Z1025 84),Z4962,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u108 Z1859 108),(R (R Z5560 u39 39) u103 103),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2749,Z6378,Z2749,Z2749⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z3735,(R Z7663 u88 88),(R u84 (R u72 Z179 72) 84)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5071 u78 78),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R Z2157 u44 44),Z5724,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2864,Z6552,Z2864,Z2864⟩⟩,⟨⟨Z472,Z4116,Z7846,Z472⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5174 u78 78),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u45 Z2330 45),Z5862,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z6819 u88 88),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4500,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1565 29),Z5422,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2528 49),Z6100,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u124 Z3295 124),(R Z7112 u88 88),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,(R Z7506 u88 88),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),Z4992,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,Z5604,Z1936,Z1936⟩,⟨Z2777,Z6428,Z2777,Z2777⟩⟩,⟨⟨Z257,Z3801,Z7707,Z257⟩,⟨Z1315,(R Z5108 u78 78),Z1315,Z1315⟩,⟨Z2187,Z5746,Z2187,Z2187⟩,⟨(R Z2891 u88 88),Z6624,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z512,(R Z4164 u78 78),Z512,Z512⟩,⟨(R u84 Z1453 84),Z5217,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2381 u78 78),(R Z5982 u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6857,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 Z780 16),Z4576,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u16 Z1623 16),Z5448,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2575,Z6172,Z2575,Z2575⟩,⟨Z3314,Z7183,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,Z7543,(R u65 Z71 65)⟩,⟨(R Z1142 u88 88),Z5014,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1967,Z5646,Z1967,Z1967⟩,⟨Z2818,(R Z6470 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3866,Z7745,(R (R Z323 u8 8) u39 39)⟩,⟨Z1357,(R Z5133 u78 78),Z1357,Z1357⟩,⟨(R u108 Z2281 108),(R (R Z5792 u39 39) u103 103),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u124 Z2975 124),Z6681,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z555,Z4240,Z555,Z555⟩,⟨(R u93 Z1490 93),Z5259,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2466 108),Z6022,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3208,Z6880,Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4907 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1723,(R (R Z5481 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2616 113),Z6222,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3357,Z7249,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,Z7623,(R u65 Z126 65)⟩,⟨Z1172,Z5041,Z1172,Z1172⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z5685 u39 39) u103 103),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2845,Z6510,Z2845,Z2845⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3892,Z7806,(R (R u72 Z402 72) u88 88)⟩,⟨Z1392,(R Z5155 u78 78),Z1392,Z1392⟩,⟨(R u109 Z2313 109),(R (R Z5826 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3026 124),Z6738,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 Z576 16),Z4378,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1507 29),(R (R Z5288 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),Z6058,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3264,Z7026,Z3264,Z3264⟩⟩,⟨⟨Z934,Z4926,Z934,Z934⟩,⟨(R (R u35 (R Z1791 u33 33) 35) u39 39),Z5516,(R (R u35 (R Z1791 u33 33) 35) u39 39),(R (R u35 (R Z1791 u33 33) 35) u39 39)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6272,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩,⟨Z3454,Z7310,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z7387,(R u65 Z24 65)⟩,⟨(R u84 Z1035 84),(R (R Z4971 u39 39) u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u108 Z1864 108),(R (R Z5565 u39 39) u103 103),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2762,Z6386,Z2762,Z2762⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z3762,(R Z7674 u88 88),(R u84 (R u72 Z184 72) 84)⟩,⟨(R u29 Z1266 29),(R Z5090 u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u108 Z2164 108),(R (R Z5728 u39 39) u103 103),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2868,Z6560,Z2868,Z2868⟩⟩,⟨⟨Z483,(R Z4132 u78 78),Z483,Z483⟩,⟨Z1440,(R Z5179 u78 78),Z1440,Z1440⟩,⟨(R u45 Z2334 45),Z5871,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z6825 u88 88),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4522 u39 39) u103 103),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1580 93),Z5427,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2532 49),(R Z6122 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3299,Z7132,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3569,(R Z7510 u88 88),(R u1 Z43 1)⟩,⟨Z1095,Z4998,Z1095,Z1095⟩,⟨Z1947,Z5611,Z1947,Z1947⟩,⟨Z2781,Z6436,Z2781,Z2781⟩⟩,⟨⟨(R Z268 u8 8),Z3827,Z7718,(R Z268 u8 8)⟩,⟨Z1327,(R Z5113 u78 78),Z1327,Z1327⟩,⟨(R Z2212 u44 44),(R (R Z5753 u39 39) u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2927 113),Z6658,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z531,(R Z4184 u78 78),Z531,Z531⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5227 u39 39) u103 103),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2386 45),Z5990,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6861,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4592 u39 39) u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1628,(R (R Z5456 u39 39) u103 103),Z1628,Z1628⟩,⟨(R u49 Z2579 49),(R Z6186 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3320,Z7207,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,Z7554,(R u1 Z91 1)⟩,⟨Z1146,Z5022,Z1146,Z1146⟩,⟨Z1973,(R (R Z5655 u39 39) u103 103),Z1973,Z1973⟩,⟨Z2831,(R Z6478 u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z331 72),Z3875,Z7755,(R u72 Z331 72)⟩,⟨Z1362,(R Z5139 u78 78),Z1362,Z1362⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5809,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 Z2984 124),Z6685,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z560,Z4316,Z560,Z560⟩,⟨(R u93 Z1494 93),Z5264,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u108 Z2478 108),Z6030,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3232,Z6948,Z3232,Z3232⟩⟩,⟨⟨(R Z906 u20 20),(R Z4911 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1737 u33 33),(R (R Z5486 u39 39) u103 103),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6232,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3375,Z7270,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z156,Z3677,(R Z7633 u88 88),Z156⟩,⟨Z1193,Z5052,Z1193,Z1193⟩,⟨(R u72 Z2071 72),Z5698,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2849,Z6515,Z2849,Z2849⟩⟩,⟨⟨Z406,Z4062,Z7811,Z406⟩,⟨Z1406,(R Z5159 u78 78),Z1406,Z1406⟩,⟨(R u109 Z2317 109),(R (R Z5831 u39 39) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3031 124),Z6754,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z593,Z4386,Z593,Z593⟩,⟨(R u93 Z1527 93),Z5294,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),Z6072,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3272,Z7033,Z3272,Z3272⟩⟩,⟨⟨(R Z960 u20 20),Z4932,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u35 Z1822 35),Z5526,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u49 Z2682 49),Z6284,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3460,(R Z7335 u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3533,Z7490,(R u65 Z28 65)⟩,⟨(R u84 Z1039 84),Z4981,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z1905 109),Z5580,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,(R Z6402 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z221 65),Z3773,(R Z7680 u88 88),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),(R Z5095 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2173 108),Z5733,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2874,Z6568,Z2874,Z2874⟩⟩,⟨⟨Z489,(R Z4140 u78 78),Z489,Z489⟩,⟨Z1445,(R Z5185 u78 78),Z1445,Z1445⟩,⟨(R u45 Z2338 45),Z5960,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6833,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z750,Z4534,Z750,Z750⟩,⟨(R u93 Z1590 93),Z5434,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2552 113),Z6146,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u124 Z3303 124),Z7161,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3582,Z7516,(R u65 Z63 65)⟩,⟨Z1114,Z5005,Z1114,Z1114⟩,⟨Z1954,(R (R Z5626 u39 39) u103 103),Z1954,Z1954⟩,⟨Z2785,Z6448,Z2785,Z2785⟩⟩,⟨⟨(R u72 Z285 72),Z3849,Z7725,(R u72 Z285 72)⟩,⟨Z1344,(R (R (R Z5119 u39 39) u78 78) u103 103),Z1344,Z1344⟩,⟨(R Z2241 u99 99),(R (R Z5763 u39 39) u103 103),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2946,Z6666,Z2946,Z2946⟩⟩,⟨⟨Z539,Z4200,Z539,Z539⟩,⟨(R u29 Z1477 29),Z5241,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2411 109),Z6006,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3179,Z6871,Z3179,Z3179⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4632 u39 39) u103 103),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1655 u80 80),Z5460,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 (R u35 Z2589 35) 49),Z6196,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩,⟨Z3333,(R Z7227 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3632,Z7560,(R u35 (R u1 Z101 1) 35)⟩,⟨Z1155,(R (R Z5029 u39 39) u103 103),Z1155,Z1155⟩,⟨Z2030,Z5659,Z2030,Z2030⟩,⟨(R Z2837 u103 103),(R Z6486 u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z343,Z3879,Z7759,Z343⟩,⟨Z1369,(R Z5143 u78 78),Z1369,Z1369⟩,⟨(R u45 Z2297 45),Z5816,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2990,Z6696,Z2990,Z2990⟩⟩,⟨⟨Z564,Z4334,Z564,Z564⟩,⟨(R u93 Z1499 93),Z5271,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2494 49),Z6038,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3237,(R Z6980 u88 88),Z3237,Z3237⟩⟩,⟨⟨(R u84 Z921 84),(R Z4915 u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1761,Z5501,Z1761,Z1761⟩,⟨(R (R Z2654 u20 20) u60 60),Z6244,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3385,Z7282,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3708,(R Z7639 u88 88),(R (R Z166 u8 8) u20 20)⟩,⟨(R Z1198 u88 88),(R Z5059 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u72 Z2076 72),Z5711,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2853,Z6528,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z441 65),Z4080,Z7834,(R u65 Z441 65)⟩,⟨Z1410,(R Z5164 u78 78),Z1410,Z1410⟩,⟨(R u109 Z2321 109),Z5843,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3035 124),Z6768,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u108 Z600 108),Z4404,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1533 93),Z5302,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2519 113),Z6084,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3279,(R Z7083 u88 88),Z3279,Z3279⟩⟩,⟨⟨(R u84 Z971 84),Z4952,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1830,Z5533,Z1830,Z1830⟩,⟨(R u113 Z2714 113),Z6350,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3475,Z7354,Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3495,Z7372,(R u1 Z6 1)⟩,⟨(R u84 Z1019 84),(R (R Z4958 u39 39) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1856,Z5553,Z1856,Z1856⟩,⟨Z2737,Z6362,Z2737,Z2737⟩⟩,⟨⟨(R u84 Z175 84),Z3719,(R Z7651 u88 88),(R u84 Z175 84)⟩,⟨Z1216,(R Z5067 u78 78),Z1216,Z1216⟩,⟨Z2133,Z5719,Z2133,Z2133⟩,⟨Z2859,Z6546,Z2859,Z2859⟩⟩,⟨⟨Z460,Z4102,Z7842,Z460⟩,⟨Z1416,(R (R (R Z5170 u39 39) u78 78) u103 103),Z1416,Z1416⟩,⟨(R u109 Z2326 109),Z5855,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z6794 u88 88),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4438 u39 39) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1555 29),Z5309,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2525 49),Z6094,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3292,Z7092,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,(R Z7501 u88 88),(R u1 Z36 1)⟩,⟨(R u29 Z1057 29),Z4989,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1927,Z5601,Z1927,Z1927⟩,⟨Z2774,Z6418,Z2774,Z2774⟩⟩,⟨⟨Z244,Z3797,Z7692,Z244⟩,⟨Z1307,(R Z5101 u78 78),Z1307,Z1307⟩,⟨(R u108 Z2178 108),Z5742,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z2888 u88 88),Z6614,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z509,(R Z4156 u78 78),Z509,Z509⟩,⟨(R u84 Z1450 84),Z5211,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2360 109),Z5974,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6844,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4558 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1595 93),Z5441,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2557 113),Z6164,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u124 Z3308 124),Z7169,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3593,Z7540,(R u65 Z68 65)⟩,⟨Z1128,Z5011,Z1128,Z1128⟩,⟨Z1962,Z5637,Z1962,Z1962⟩,⟨Z2796,(R Z6456 u88 88),Z2796,Z2796⟩⟩,⟨⟨Z317,Z3856,Z7742,Z317⟩,⟨Z1354,(R Z5129 u78 78),Z1354,Z1354⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R Z5789 u39 39) u103 103),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R Z2968 u60 60),Z6676,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z550,(R (R Z4224 u39 39) u103 103),Z550,Z550⟩,⟨(R u93 Z1487 93),Z5248,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,Z6016,Z2435,Z2435⟩,⟨Z3205,Z6876,Z3205,Z3205⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4732,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5474,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),Z6214,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3352,(R Z7236 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,Z7610,(R u65 Z116 65)⟩,⟨Z1169,(R (R Z5035 u39 39) u103 103),Z1169,Z1169⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5680 u39 39) u103 103),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2842,Z6494,Z2842,Z2842⟩⟩,⟨⟨(R u72 Z392 72),Z3884,Z7803,(R u72 Z392 72)⟩,⟨Z1383,(R (R (R Z5149 u39 39) u78 78) u103 103),Z1383,Z1383⟩,⟨(R u45 Z2305 45),(R (R Z5822 u39 39) u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3018,Z6712,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z570 16),Z4356,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1504 29),(R (R Z5285 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2508 113),Z6052,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3260,Z7011,Z3260,Z3260⟩⟩,⟨⟨Z926,Z4922,Z926,Z926⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u39 39),(R (R Z5513 u39 39) u103 103),(R (R u35 (R Z1787 u33 33) 35) u39 39),(R (R u35 (R Z1787 u33 33) 35) u39 39)⟩,⟨(R u84 Z2667 84),Z6256,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3430,Z7307,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,Z7383,(R u65 Z21 65)⟩,⟨(R u84 Z1029 84),Z4965,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1860,(R (R Z5561 u39 39) u103 103),Z1860,Z1860⟩,⟨Z2750,Z6380,Z2750,Z2750⟩⟩,⟨⟨(R u72 Z180 72),Z3756,(R Z7665 u88 88),(R u72 Z180 72)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5072 u78 78),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R Z2158 u44 44),(R (R Z5725 u39 39) u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2865,Z6554,Z2865,Z2865⟩⟩,⟨⟨Z475,Z4120,Z7848,Z475⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5176 u78 78),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2331 45),Z5864,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3085 124),(R Z6821 u88 88),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4508,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z5423 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2529 49),Z6114,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u124 Z3296 124),(R Z7117 u88 88),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,(R Z7507 u88 88),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),Z4993,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,Z5606,Z1937,Z1937⟩,⟨Z2778,Z6430,Z2778,Z2778⟩⟩,⟨⟨Z265,Z3811,Z7708,Z265⟩,⟨Z1321,(R Z5109 u78 78),Z1321,Z1321⟩,⟨Z2189,Z5748,Z2189,Z2189⟩,⟨(R Z2892 u88 88),Z6628,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z518,(R Z4170 u78 78),Z518,Z518⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5218,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2382,(R Z5984 u88 88),Z2382,Z2382⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6858,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u16 Z781 16),Z4584,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1624,Z5449,Z1624,Z1624⟩,⟨(R u49 Z2576 49),Z6178,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3317,Z7202,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3613,Z7544,Z88⟩,⟨(R Z1143 u88 88),Z5016,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1969,Z5649,Z1969,Z1969⟩,⟨Z2820,(R Z6472 u88 88),Z2820,Z2820⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3868,Z7746,(R (R Z325 u8 8) u39 39)⟩,⟨Z1358,(R Z5136 u78 78),Z1358,Z1358⟩,⟨(R u124 (R u108 Z2282 108) 124),(R (R Z5794 u39 39) u103 103),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 Z2976 124),Z6682,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z556,Z4248,Z556,Z556⟩,⟨(R u93 Z1491 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 Z2467 108),Z6024,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3209,(R Z6905 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4908 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1733 u33 33),(R (R Z5482 u39 39) u103 103),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R Z2626 u99 99),Z6224,(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3359,Z7251,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,Z7625,(R u65 Z128 65)⟩,⟨Z1173,Z5042,Z1173,Z1173⟩,⟨(R Z2056 u8 8),Z5688,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2846,Z6512,Z2846,Z2846⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z4050 u78 78),Z7807,(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1394,(R Z5156 u78 78),Z1394,Z1394⟩,⟨(R u109 Z2314 109),(R (R Z5827 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3028 124),Z6742,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z577 16),Z4380,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1508 29),(R (R Z5290 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2512 113),Z6062,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3266,Z7027,Z3266,Z3266⟩⟩,⟨⟨Z936,Z4928,Z936,Z936⟩,⟨Z1818,Z5520,Z1818,Z1818⟩,⟨(R u84 Z2673 84),Z6274,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3455,Z7312,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3527,Z7390,(R u65 Z25 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4974,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R Z1867 u99 99),Z5567,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2763,Z6392,Z2763,Z2763⟩⟩,⟨⟨(R u72 Z185 72),Z3763,(R Z7676 u88 88),(R u72 Z185 72)⟩,⟨(R u29 Z1267 29),(R Z5091 u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u108 Z2165 108),(R (R Z5730 u39 39) u103 103),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2869,Z6562,Z2869,Z2869⟩⟩,⟨⟨Z484,(R Z4134 u78 78),Z484,Z484⟩,⟨Z1442,(R Z5181 u78 78),Z1442,Z1442⟩,⟨(R u45 Z2335 45),Z5935,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3089 124),(R Z6828 u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z696,(R (R Z4524 u39 39) u103 103),Z696,Z696⟩,⟨(R u93 Z1581 93),Z5430,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),Z6130,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3300,Z7150,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R Z7511 u88 88),(R u1 Z44 1)⟩,⟨Z1107,Z5002,Z1107,Z1107⟩,⟨Z1948,Z5613,Z1948,Z1948⟩,⟨Z2782,Z6440,Z2782,Z2782⟩⟩,⟨⟨(R Z270 u8 8),Z3829,Z7721,(R Z270 u8 8)⟩,⟨Z1330,(R Z5114 u78 78),Z1330,Z1330⟩,⟨(R u108 Z2219 108),Z5757,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u113 Z2933 113),Z6660,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z533,(R Z4188 u78 78),Z533,Z533⟩,⟨(R u124 Z1458 124),Z5230,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2394 45),Z5992,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6862,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z789 16),Z4604,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1645,Z5457,Z1645,Z1645⟩,⟨(R u49 Z2586 49),(R Z6188 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3324,Z7209,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3618,Z7555,(R u35 (R u1 Z92 1) 35)⟩,⟨(R Z1147 u88 88),Z5023,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1974,Z5656,Z1974,Z1974⟩,⟨(R Z2834 u103 103),(R Z6480 u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u72 Z332 72),Z3876,Z7756,(R u72 Z332 72)⟩,⟨Z1363,(R (R (R Z5140 u39 39) u78 78) u103 103),Z1363,Z1363⟩,⟨(R u124 (R u108 Z2287 108) 124),Z5810,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R u124 Z2985 124),Z6688,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z561,Z4318,Z561,Z561⟩,⟨(R u93 Z1495 93),Z5266,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2485 u80 80),Z6032,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3233,Z6951,Z3233,Z3233⟩⟩,⟨⟨(R Z907 u20 20),(R Z4912 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1756,Z5489,Z1756,Z1756⟩,⟨(R Z2651 u20 20),Z6238,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3378,Z7278,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3679,(R Z7635 u88 88),(R (R Z162 u8 8) u20 20)⟩,⟨(R Z1195 u88 88),Z5053,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u72 Z2072 72),Z5700,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2850,Z6516,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z408 1),Z4064,Z7814,(R u1 Z408 1)⟩,⟨Z1407,(R Z5160 u78 78),Z1407,Z1407⟩,⟨(R u109 Z2318 109),(R (R Z5833 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3032 124),Z6756,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z594,Z4388,Z594,Z594⟩,⟨(R u93 Z1528 93),Z5296,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2516 113),Z6078,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3273,Z7039,Z3273,Z3273⟩⟩,⟨⟨(R u84 Z967 84),Z4933,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u35 Z1824 35),Z5527,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2705,Z6286,Z2705,Z2705⟩,⟨Z3465,(R Z7337 u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3534,Z7491,(R u65 Z30 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4982,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u109 Z1906 109),(R (R Z5590 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,(R Z6404 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z227 65),Z3774,(R Z7681 u88 88),(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),(R Z5096 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2174 108),Z5734,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2877,Z6606,Z2877,Z2877⟩⟩,⟨⟨Z499,(R Z4144 u78 78),Z499,Z499⟩,⟨(R u124 Z1446 124),(R Z5186 u78 78),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2339 45),Z5962,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3093 124),Z6838,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z767,Z4536,Z767,Z767⟩,⟨(R u93 Z1591 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2553 113),Z6148,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3304,Z7162,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3585,Z7517,(R u65 Z64 65)⟩,⟨Z1116,Z5006,Z1116,Z1116⟩,⟨Z1956,(R (R Z5627 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2786,(R Z6450 u88 88),Z2786,Z2786⟩⟩,⟨⟨(R u72 Z286 72),Z3850,Z7726,(R u72 Z286 72)⟩,⟨Z1347,(R Z5122 u78 78),Z1347,Z1347⟩,⟨(R u108 Z2269 108),(R (R Z5764 u39 39) u103 103),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2952,Z6668,Z2952,Z2952⟩⟩,⟨⟨Z543,Z4204,Z543,Z543⟩,⟨(R u29 Z1483 29),Z5242,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2412 109),Z6008,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3181,Z6872,Z3181,Z3181⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z4644 u39 39) u103 103),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5463,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),Z6202,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3335,(R Z7228 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3633,(R Z7577 u88 88),(R u1 Z102 1)⟩,⟨Z1158,(R (R Z5030 u39 39) u103 103),Z1158,Z1158⟩,⟨Z2041,Z5661,Z2041,Z2041⟩,⟨(R Z2838 u103 103),(R Z6488 u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z352 u103 103),Z3880,Z7761,(R Z352 u103 103)⟩,⟨Z1370,(R Z5144 u78 78),Z1370,Z1370⟩,⟨(R u45 Z2298 45),(R (R Z5817 u39 39) u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2991,Z6698,Z2991,Z2991⟩⟩,⟨⟨Z565,Z4336,Z565,Z565⟩,⟨Z1500,(R (R Z5277 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u49 Z2495 49),Z6040,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3242,(R Z6981 u88 88),Z3242,Z3242⟩⟩,⟨⟨(R u84 Z922 84),(R Z4916 u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1762,Z5502,Z1762,Z1762⟩,⟨(R u124 Z2659 124),(R Z6246 u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3413,Z7285,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3710,(R Z7644 u88 88),(R (R Z167 u8 8) u20 20)⟩,⟨(R Z1199 u88 88),(R Z5060 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2077 u103 103),Z5712,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2855,Z6530,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z446 65),Z4084,Z7835,(R u65 Z446 65)⟩,⟨Z1411,(R (R (R Z5165 u39 39) u78 78) u103 103),Z1411,Z1411⟩,⟨(R u109 Z2322 109),Z5845,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3038,Z6769,Z3038,Z3038⟩⟩,⟨⟨(R u108 Z601 108),Z4408,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1535 93),Z5303,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2521 113),Z6086,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3280,Z7084,Z3280,Z3280⟩⟩,⟨⟨(R u84 Z972 84),Z4953,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1831,(R (R Z5534 u39 39) u103 103),Z1831,Z1831⟩,⟨(R u113 Z2719 113),(R Z6354 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3488,Z7356,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31961 ok31961)
