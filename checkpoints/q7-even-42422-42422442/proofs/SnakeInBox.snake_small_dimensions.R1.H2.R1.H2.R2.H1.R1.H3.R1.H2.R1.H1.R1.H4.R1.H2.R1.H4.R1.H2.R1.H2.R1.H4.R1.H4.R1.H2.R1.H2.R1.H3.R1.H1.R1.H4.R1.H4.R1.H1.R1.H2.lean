import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s32341 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522863) (lf 8560036930209727168534) (lf 57349)) (node (lf 29140480991253) (lf 112161729380396) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400518164) (lf 1008905279020466228) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104127639725) (lf 891820488761327684) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1204243) (lf 3539297) (lf 1107986674543935526) (lf 1204243)) (node (lf 1007677) (lf 123159530176596) (lf 1007677) (lf 1007677)) (node (lf 123709622509769) (lf 8855401035659521736776) (lf 123709622509769) (lf 123709622509769)) (node (lf 16309182643) (lf 90162369511432) (lf 16309182643) (lf 16309182643))) (node (node (lf 999903581552459926) (lf 13087719478) (lf 8781695123058330501190) (lf 999903581552459926)) (node (lf 1663171) (lf 9372062969021915398174) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 138001863180296) (lf 1843297) (lf 1843297)) (node (lf 140204310192311) (lf 130849266335752) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1044936279962468516) (lf 123151745286179) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 630859) (lf 900814488306450476) (lf 630859) (lf 630859)) (node (lf 7986798631) (lf 85222218137622) (lf 7986798631) (lf 7986798631)) (node (lf 17114718431) (lf 891803990382395406) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1335443) (lf 3473729) (lf 8560262110191096102934) (lf 1335443)) (node (lf 103915996881045) (lf 131953073193006) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 1116992771199598646) (lf 1761367) (lf 1761367)) (node (lf 1957999) (lf 1130522267014070342) (lf 1957999) (lf 1957999))) (node (node (lf 5704687637) (lf 3408241) (lf 891820490707484740) (lf 5704687637)) (node (lf 2056383) (lf 139654083887216) (lf 2056383) (lf 2056383)) (node (lf 761883) (lf 8855446073854818779212) (lf 761883) (lf 761883)) (node (lf 136905641320629) (lf 1071938082556772360) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 88255274378863047984037892) (lf 14362894422) (lf 9003056061838852423768) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 819747495453573160) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843843) (lf 138005219033096) (lf 843843) (lf 843843)) (node (lf 1693419988130267224) (lf 738671705165299724) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 11068316684945203691532) (lf 954875276826345507) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1062970472097464516) (lf 8265096202707324796972) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 66527500738633) (lf 137999715794980) (lf 66527500738633) (lf 66527500738633)) (node (lf 139654890127584) (lf 1107994367903711246) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 13221798021) (lf 3391821) (lf 972878685588357156) (lf 13221798021)) (node (lf 11437512784544503480342) (lf 112162400469046) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804116164759) (lf 1008916274136809536) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372026984762366017710) (lf 130852286480464) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47832447049751) (lf 3539321) (lf 135252279214160) (lf 47832447049751)) (node (lf 16980091053) (lf 7379481342685233922078) (lf 16980091053) (lf 16980091053)) (node (lf 2056395) (lf 9371954912317672259668) (lf 2056395) (lf 2056395)) (node (lf 9150688575524852891828) (lf 1071946878649925640) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 30239724199943) (lf 17047249022) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535120453701) (lf 9298059825442386935848) (lf 44535120453701) (lf 44535120453701)) (node (lf 8929278100447367282850) (lf 137999849668622) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 16712016089) (lf 972885277557686284) (lf 16712016089) (lf 16712016089))) (node (node (lf 61026049777679) (lf 92369580261406) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322848423588385046542) (lf 8855256906177794457646) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 136904835899593) (lf 1130512369261789222) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227913) (lf 828752501322055700) (lf 3227913) (lf 3227913)))) (node (node (node (lf 108862792450183) (lf 3490135) (lf 1071946878650286116) (lf 108862792450183)) (node (lf 9076626847213796245654) (lf 17046683712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288983) (lf 1117010363385823296) (lf 6510288983) (lf 6510288983)) (node (lf 16175194349) (lf 1071986464089030764) (lf 16175194349) (lf 16175194349))) (node (node (lf 5972877321) (lf 3539327) (lf 891820483728162884) (lf 5972877321)) (node (lf 12819226783) (lf 9150485867354883948574) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 138004682096667) (lf 1826911) (lf 1826911)) (node (lf 113039213253971786519593014) (lf 130854232637448) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 8486322024707295297670) (lf 1135014319756378152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 8855446054063609479208) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443613413) (lf 747682760227078164) (lf 16443613413) (lf 16443613413)) (node (lf 14020088513050675216444) (lf 738672804676943886) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1974447) (lf 95668786282536) (lf 1974447) (lf 1974447)) (node (lf 16309199059) (lf 9371864819434403758126) (lf 16309199059) (lf 16309199059)) (node (lf 16040943787) (lf 138001998348358) (lf 16040943787) (lf 16040943787)) (node (lf 3178789) (lf 1107986673335975956) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548871) (lf 3359031) (lf 1044936278686892054) (lf 548871)) (node (lf 11363716799950764785684) (lf 131952938975276) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 134704738771141) (lf 8265042163909842763828) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104396091565) (lf 972885282054144068) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5570224147) (lf 3309923) (lf 8560181054193896308774) (lf 5570224147)) (node (lf 1007679) (lf 139652204838996) (lf 1007679) (lf 1007679)) (node (lf 136904298930389) (lf 8855446071655795523656) (lf 136904298930389) (lf 136904298930389)) (node (lf 68727329415253) (lf 108856348885000) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 319523) (lf 1597504) (lf 1062968266563715152) (lf 319523)) (node (lf 97926090784102505085681668) (lf 8264916056523206393896) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457348688) (lf 16844980232) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372063017957968232630) (lf 1071975465952673800) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 7181017131) (lf 139648916504640) (lf 7181017131) (lf 7181017131)) (node (lf 1053954476615417994) (lf 1008900880973955116) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257863) (lf 1130533258909286422) (lf 15638257863) (lf 15638257863)) (node (lf 17114833137) (lf 1098969576328445966) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 872488965) (lf 3178821) (lf 9076861016248450646038) (lf 872488965)) (node (lf 9002857885867424759972) (lf 12080119860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426781003847) (lf 9150485880549023481910) (lf 65426781003847) (lf 65426781003847)) (node (lf 8523751535) (lf 1130533262130511942) (lf 8523751535) (lf 8523751535))) (node (node (lf 116558232961156) (lf 3195253) (lf 1071964475802632260) (lf 116558232961156)) (node (lf 1400987) (lf 6420223629252828135454) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 9150666036628746534988) (lf 1827037) (lf 1827037)) (node (lf 139104933028053) (lf 972859988789870600) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 125906229469349) (lf 15033983072) (lf 9003083083436616695896) (lf 125906229469349)) (node (lf 1630279) (lf 954855485616947240) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 12349300748) (lf 1892581) (lf 1892581)) (node (lf 16712130793) (lf 747687700647411724) (lf 16712130793) (lf 16712130793))) (node (node (lf 11068532865973856010252) (lf 1144026466477916236) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1062970472097464516) (lf 8855446056262632734764) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129453998121) (lf 1062939682415673380) (lf 62129453998121) (lf 62129453998121)) (node (lf 3187075) (lf 130849266335758) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 3408207) (lf 1098979475154960420) (lf 1543577607)) (node (lf 105015777091751) (lf 131953610063926) (lf 105015777091751) (lf 105015777091751)) (node (lf 8191327264458147414166) (lf 963882476215304256) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144045712696983726) (lf 1044953871208480856) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 100615985488007) (lf 3391869) (lf 1098997068683182168) (lf 100615985488007)) (node (lf 4362592303) (lf 9150368773764572102686) (lf 4362592303) (lf 4362592303)) (node (lf 6510321749) (lf 9298167937122211463254) (lf 6510321749) (lf 6510321749)) (node (lf 69827109511283) (lf 891803990382395400) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 88859811120682653817520134) (lf 89620801388574) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852103) (lf 8265060171711282511912) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258181) (lf 108862053597198) (lf 7047258181) (lf 7047258181)) (node (lf 9187586568371679461560) (lf 118753162035212) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11142328850567594852366) (lf 100066161770526) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510223437) (lf 954858784151830574) (lf 6510223437) (lf 6510223437)) (node (lf 9150666052579048063176) (lf 1130522264866586662) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195149) (lf 828753600833699860) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740205152082650513412) (lf 3359067) (lf 8781623046772594769956) (lf 9740205152082650513412)) (node (lf 136901614297269) (lf 131954818023496) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526963769429) (lf 1144037459110920256) (lf 66526963769429) (lf 66526963769429)) (node (lf 16175177961) (lf 1130538762238869612) (lf 16175177961) (lf 16175177961))) (node (node (lf 153937533632520) (lf 13087604776) (lf 1044942872669454404) (lf 153937533632520)) (node (lf 175926223028284) (lf 9150503881753393463326) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510338079) (lf 16844423176) (lf 6510338079) (lf 6510338079)) (node (lf 136905775538359) (lf 107757508788232) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 57727112241161) (lf 1080971124496269356) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877828) (lf 9150666016837537234984) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 137998642053140) (lf 16443547813) (lf 16443547813)) (node (lf 16980549853) (lf 1071939182068416526) (lf 16980549853) (lf 16980549853))) (node (node (lf 1974441) (lf 116559507521576) (lf 1974441) (lf 1974441)) (node (lf 16309182611) (lf 8265105211006091182126) (lf 16309182611) (lf 16309182611)) (node (lf 62129722712141) (lf 138003206307928) (lf 62129722712141) (lf 62129722712141)) (node (lf 3309861) (lf 1071938082557263892) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 8707745990788493377558) (lf 1204357)) (node (lf 99517816152213) (lf 98967723868206) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330671253) (lf 8265096207105371308084) (lf 121510330671253) (lf 121510330671253)) (node (lf 130307497500845) (lf 1130533261996294212) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013723795) (lf 3260777) (lf 1044926379995037734) (lf 12013723795)) (node (lf 1564861) (lf 138552827412566) (lf 1564861) (lf 1564861)) (node (lf 1117015867454570708) (lf 9372026963314640552008) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 66528305913909) (lf 130849265795080) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1368227) (lf 13691543628) (lf 1062977062656868432) (lf 1368227)) (node (lf 125907840344261) (lf 7527055300772736909352) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305049) (lf 138004279394312) (lf 15101305049) (lf 15101305049)) (node (lf 2039929) (lf 1099005860212703240) (lf 2039929) (lf 2039929))) (node (node (lf 11611234443) (lf 954873085252239432) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 7896107278036934131756) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 747687708499165220) (lf 16040911015) (lf 16040911015)) (node (lf 17114734817) (lf 891820483057057806) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 747687703466000420) (lf 1409392645)) (node (lf 9002857885867424645268) (lf 117659824472116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 8855392018564662329398) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826438324271) (lf 1130538759688732742) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 116560313360516) (lf 3162487) (lf 1071965575314260038) (lf 116560313360516)) (node (lf 4362575925) (lf 8264898036627138740254) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 9372081008709192351820) (lf 1810587) (lf 1810587)) (node (lf 136905641074869) (lf 747687700647411720) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8412526040113757855906) (lf 16644333688) (lf 9076870068527682142312) (lf 8412526040113757855906)) (node (lf 118210990497927) (lf 1116985074618204200) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876131) (lf 118757658394636) (lf 1876131) (lf 1876131)) (node (lf 136905775456441) (lf 1044925280483049484) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12684992677) (lf 1135023667417153620) (lf 12684992677) (lf 12684992677)) (node (lf 7449862225) (lf 9150666019036560490540) (lf 7449862225) (lf 7449862225)) (node (lf 108807456308923179341512744) (lf 1098968479434702884) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3318163) (lf 1071984262045827086) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 3244369) (lf 891802891542118436) (lf 2617368583)) (node (lf 135802102669463) (lf 13422362688) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 1135019264605519936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 62129856913489) (lf 1071975468972752984) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 819742003734659206) (lf 3506557) (lf 1099005864776204392) (lf 819742003734659206)) (node (lf 4228309023) (lf 9371765731446508404766) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 9298240000213807661152) (lf 8389369941) (lf 8389369941)) (node (lf 69827109511223) (lf 1062940778772611080) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 127005875314855) (lf 1144003926154002462) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933166964745) (lf 9371864816135868874792) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693605) (lf 138004279394318) (lf 7315693605) (lf 7315693605)) (node (lf 2072827) (lf 1062968266563715084) (lf 2072827) (lf 2072827))) (node (node (lf 12819226791) (lf 116558836432926) (lf 12819226791) (lf 12819226791)) (node (lf 7584096337) (lf 1116988373153087534) (lf 7584096337) (lf 7584096337)) (node (lf 9150666052579047833768) (lf 1130533259983028262) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3162383) (lf 8781397857995132813332) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1207006482449645572) (lf 3539291) (lf 882806693175001126) (lf 1207006482449645572)) (node (lf 1116994424628740264) (lf 116561923440716) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 66526963769417) (lf 8265060189303468556360) (lf 66526963769417) (lf 66526963769417)) (node (lf 1990771) (lf 1130538762373087342) (lf 1990771) (lf 1990771))) (node (node (lf 1269899) (lf 11678277678) (lf 9076861041537218084932) (lf 1269899)) (node (lf 21475369022) (lf 9298122870339612098590) (lf 21475369022) (lf 21475369022)) (node (lf 1040479) (lf 85222217662472) (lf 1040479) (lf 1040479)) (node (lf 136905775440087) (lf 108857020432392) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 128104447402149) (lf 1008901980485435427) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906181) (lf 8264925065921484406828) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944167) (lf 1130533258775068692) (lf 7449944167) (lf 7449944167)) (node (lf 2089087) (lf 891802890870751246) (lf 2089087) (lf 2089087))) (node (node (lf 7717969971) (lf 136350717116456) (lf 7717969971) (lf 7717969971)) (node (lf 64327135158293) (lf 9371909855430677545006) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727060930605) (lf 129754721378412) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309863) (lf 9076861015148939018260) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 972859988790345750) (lf 1204359)) (node (lf 134702859493557) (lf 112161863598126) (lf 134702859493557) (lf 134702859493557)) (node (lf 9003002018649834406036) (lf 9371954894725486215220) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8855504637150434525356) (lf 1130538759554515012) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3556941843) (lf 3244397) (lf 8781623047872106397734) (lf 3556941843)) (node (lf 2056381) (lf 138553498501216) (lf 2056381) (lf 2056381)) (node (lf 778333) (lf 9298113888429124780108) (lf 778333) (lf 778333)) (node (lf 112434676557187077582389332) (lf 882786895388639240) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 29140078370853) (lf 14227767363) (lf 1108015258624950352) (lf 29140078370853)) (node (lf 125908377247941) (lf 9371729708147047514152) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 138004682096648) (lf 843877) (lf 843877)) (node (lf 66528306077785) (lf 108856348885004) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15771984011) (lf 1135017068199903304) (lf 15771984011) (lf 15771984011)) (node (lf 100344827939109294114947140) (lf 8265060173910305767468) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870068535266164902) (lf 882795697320525860) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 16712081633) (lf 972886377069330446) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 4630683653) (lf 3260743) (lf 9002758795676143108132) (lf 4630683653)) (node (lf 65424633159703) (lf 138550545711156) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 9371909859828724056118) (lf 135804250415303) (lf 135804250415303)) (node (lf 140203907735727) (lf 138003205521488) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3691241495) (lf 3342711) (lf 127555697705040) (lf 3691241495)) (node (lf 8389107765) (lf 774706001621647390) (lf 8389107765) (lf 8389107765)) (node (lf 1826971) (lf 9371909876321398472788) (lf 1826971) (lf 1826971)) (node (lf 134705544077493) (lf 90165322481672) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1368103) (lf 16912449603) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 7896107275837910876200) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892515) (lf 138004547862540) (lf 1892515) (lf 1892515)) (node (lf 16712114361) (lf 891803990382395404) (lf 16712114361) (lf 16712114361))) (node (node (lf 1062952877763674276) (lf 1144031964036055126) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6375923727) (lf 8264952088618760306734) (lf 6375923727) (lf 6375923727)) (node (lf 136905372803303) (lf 101166211096614) (lf 136905372803303) (lf 136905372803303)) (node (lf 3547567) (lf 828744804740546580) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3490133) (lf 9002902910864219226148) (lf 4765048839)) (node (lf 135801968320663) (lf 15033172032) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882133) (lf 1117009263874179136) (lf 66526426882133) (lf 66526426882133)) (node (lf 1657386792662138960) (lf 1071984265065775208) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 963870386419851398) (lf 3408255) (lf 1108015263054217324) (lf 963870386419851398)) (node (lf 8523341855) (lf 1116979577060065310) (lf 8523341855) (lf 8523341855)) (node (lf 16980386013) (lf 9372081019704308629600) (lf 16980386013) (lf 16980386013)) (node (lf 65428660084791) (lf 12348686344) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 6715398561535624495238) (lf 918841537642201128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120437257) (lf 9298113868637915480104) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 138005084798990) (lf 15906709733) (lf 15906709733)) (node (lf 2072701) (lf 738671705165299726) (lf 2072701) (lf 2072701))) (node (node (lf 11745468585) (lf 136350046027806) (lf 11745468585) (lf 11745468585)) (node (lf 12396716473473078755400) (lf 8855337970971087274030) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16040960235) (lf 1130538757541249062) (lf 16040960235) (lf 16040960235)) (node (lf 3440927) (lf 972878684514615316) (lf 3440927) (lf 3440927)))) (node (node (node (lf 3154239499) (lf 3440993) (lf 1044936279760633894) (lf 3154239499)) (node (lf 136351858458792) (lf 136353133035596) (lf 136351858458792) (lf 136351858458792)) (node (lf 103972048137830297584173128) (lf 8265096218100487585864) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16443662547) (lf 91262015340552) (lf 16443662547) (lf 16443662547))) (node (node (lf 10551960982613777399822) (lf 12080144436) (lf 8560262136579375169606) (lf 10551960982613777399822)) (node (lf 614467) (lf 9371954882630858309662) (lf 614467) (lf 614467)) (node (lf 17114603743) (lf 137999849668616) (lf 17114603743) (lf 17114603743)) (node (lf 140204310421687) (lf 1098987168514752520) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12416524453) (lf 1144014371850010678) (lf 12416524453) (lf 12416524453)) (node (lf 1044953874296258756) (lf 9297969755648862617644) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7986864231) (lf 738675561106538518) (lf 7986864231) (lf 7986864231)) (node (lf 14093884496544902529086) (lf 1071946878649925646) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 16308953267) (lf 98967589650476) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 9371954891426951331886) (lf 64327135043605) (lf 64327135043605)) (node (lf 110016824881924623630630956) (lf 134152767889524) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3457325) (lf 738672807629848598) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 90117) (lf 3391797) (lf 8707610882799672016918) (lf 90117)) (node (lf 64324987412517) (lf 116559775957036) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530437) (lf 1080962874132135988) (lf 119311307530437) (lf 119311307530437)) (node (lf 130307900154029) (lf 1130512371275055172) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1543675923) (lf 3162467) (lf 8560172046994641551398) (lf 1543675923)) (node (lf 516147) (lf 131955623329876) (lf 516147) (lf 516147)) (node (lf 136904298930391) (lf 9150548940839411433544) (lf 136904298930391) (lf 136904298930391)) (node (lf 9224480056519836713138) (lf 91262015356936) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1843359) (lf 524323) (lf 9003056051943247773766) (lf 1843359)) (node (lf 1728707) (lf 6420241649148895789096) (lf 1728707) (lf 1728707)) (node (lf 12986944728738600517712) (lf 108862053597192) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 135805189939383) (lf 134148203872264) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1400875) (lf 123156241842240) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 918828887084367916) (lf 15772262603) (lf 15772262603)) (node (lf 6912794663) (lf 972862741730230294) (lf 6912794663) (lf 6912794663)) (node (lf 17114718399) (lf 91264834125838) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1597587) (lf 3506497) (lf 8707836062781040951318) (lf 1597587)) (node (lf 134702859460757) (lf 136351119769646) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254343) (lf 1144014369366474806) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826572574827) (lf 1044943975603830854) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117110136283283) (lf 3457393) (lf 972885284000301124) (lf 117110136283283)) (node (lf 1466539) (lf 138555109113976) (lf 1466539) (lf 1466539)) (node (lf 778323) (lf 9150593979034708475980) (lf 778323) (lf 778323)) (node (lf 139104664576213) (lf 747680004065902600) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88255274414891845003001860) (lf 15033172003) (lf 8781713147352444665944) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 7379517376979811090472) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876611) (lf 137998641561612) (lf 876611) (lf 876611)) (node (lf 16712130805) (lf 747678904554258444) (lf 16712130805) (lf 16712130805))) (node (node (lf 11068532865973856059428) (lf 1080976073842098252) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 120960038027460) (lf 9371900847131911159852) (lf 120960038027460) (lf 120960038027460)) (node (lf 57731139051561) (lf 972867689868099620) (lf 57731139051561) (lf 57731139051561)) (node (lf 139654621692128) (lf 118753162035214) (lf 139654621692128) (lf 139654621692128)))) (node (node (node (lf 107763146588293) (lf 3457357) (lf 1044936279626416164) (lf 107763146588293)) (node (lf 93696104730988573316399126) (lf 116560447045686) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122609976533143) (lf 1080973869248479296) (lf 122609976533143) (lf 122609976533143)) (node (lf 1080995317913796782) (lf 138004682096720) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615985488019) (lf 3187075) (lf 1044953873154637912) (lf 100615985488019)) (node (lf 138551150149804) (lf 7895990176750040891422) (lf 138551150149804) (lf 138551150149804)) (node (lf 1663131) (lf 9372062998708729348180) (lf 1663131) (lf 1663131)) (node (lf 9298262528114529304756) (lf 1098968476816801800) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 56628540203047) (lf 756694358199435294) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964805) (lf 9371846801737359360040) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 12349300750) (lf 1876069) (lf 1876069)) (node (lf 16712016057) (lf 108857020432396) (lf 16712016057) (lf 16712016057))) (node (node (lf 11142112669538808283150) (lf 94568603549726) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12322920488879407054862) (lf 9150404811357684154414) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 136904835899561) (lf 91269867634726) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293449) (lf 7231862348601457147924) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2751537157) (lf 3539287) (lf 1098968476817162276) (lf 2751537157)) (node (lf 9076653869361651826838) (lf 116561655005256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882121) (lf 1080987063388209216) (lf 66526426882121) (lf 66526426882121)) (node (lf 16175194345) (lf 1130534364192292972) (lf 16175194345) (lf 16175194345))) (node (node (lf 5972860937) (lf 10940039198) (lf 7969885260326791331908) (lf 5972860937)) (node (lf 17114325167) (lf 9298059819944828796958) (lf 17114325167) (lf 17114325167)) (node (lf 6510338135) (lf 138005084799003) (lf 6510338135) (lf 6510338135)) (node (lf 113038991888536552793096246) (lf 134152767569928) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1384489) (lf 1144006675268616232) (lf 1384489) (lf 1384489)) (node (lf 48933703852041) (lf 9150593959243499175976) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676933) (lf 101165472841748) (lf 15906676933) (lf 15906676933)) (node (lf 14020088513050138345532) (lf 891795194289242126) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1417385) (lf 11274813480) (lf 1417385) (lf 1417385)) (node (lf 14295916691) (lf 8265096203806836424750) (lf 14295916691) (lf 14295916691)) (node (lf 9224444023324234301610) (lf 12349300816) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195173) (lf 972858889278717972) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 1062950677196406806) (lf 77978150488493595035746308)) (node (lf 11363716799950764670996) (lf 136350985551916) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 119311307415701) (lf 9150485879449511854132) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057627309) (lf 1130522266879852612) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10134659219) (lf 3342691) (lf 8781541983078813581350) (lf 10134659219)) (node (lf 417835) (lf 123159664394326) (lf 417835) (lf 417835)) (node (lf 136903762026697) (lf 9150593976835685220424) (lf 136903762026697) (lf 136903762026697)) (node (lf 68727329415221) (lf 5368823816) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 352291) (lf 13423108168) (lf 1071975465952673872) (lf 352291)) (node (lf 97926681079912863791333380) (lf 9150359772062875484200) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 118757658394632) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9150697582724241866934) (lf 1098997064119549960) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3154468875) (lf 918844280247222307) (lf 3154468875) (lf 3154468875)) (node (lf 1679437) (lf 1080958476085624876) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 1071941933532561430) (lf 15638257831) (lf 15638257831)) (node (lf 17114833121) (lf 118759604551694) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 828753601907441700) (lf 1409359877)) (node (lf 9002857885867424759956) (lf 109963242962996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 9298059833138968330294) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826572574767) (lf 1071965573368102982) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 116560313360530) (lf 3228021) (lf 972886383511928902) (lf 116560313360530)) (node (lf 2056347) (lf 756691603112132638) (lf 2056347) (lf 2056347)) (node (lf 1810643) (lf 9372026965513663807564) (lf 1810643) (lf 1810643)) (node (lf 139104933028021) (lf 1044917583901540360) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99517413499013) (lf 16107462768) (lf 9076870059731589120088) (lf 99517413499013)) (node (lf 5839069255) (lf 963862685005905960) (lf 5839069255) (lf 5839069255)) (node (lf 1925349) (lf 16845832204) (lf 1925349) (lf 1925349)) (node (lf 16712130777) (lf 882795691481792524) (lf 16712130777) (lf 16712130777))) (node (node (lf 11611234469) (lf 1144026468625399884) (lf 11611234469) (lf 11611234469)) (node (lf 129757137707204) (lf 9150593961442522431532) (lf 129757137707204) (lf 129757137707204)) (node (lf 66527500509225) (lf 1130533259848810532) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195139) (lf 135247849717774) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 1107986674409717796) (lf 2617319431)) (node (lf 105015777091735) (lf 136351656640566) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571222) (lf 1008918473160097856) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1974385) (lf 1130531064315183192) (lf 1974385) (lf 1974385))) (node (node (lf 118208171532423) (lf 3416479) (lf 1108004267937939544) (lf 118208171532423)) (node (lf 4362592287) (lf 9371729702649489375262) (lf 4362592287) (lf 4362592287)) (node (lf 6510321741) (lf 9371954913417183887446) (lf 6510321741) (lf 6510321741)) (node (lf 66528440377431) (lf 91264834125832) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 88859811120685952352403462) (lf 1008895937332641822) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 8855355982071061905448) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258149) (lf 138001997414414) (lf 7047258149) (lf 7047258149)) (node (lf 2056315) (lf 127550328799244) (lf 2056315) (lf 2056315))) (node (node (lf 11142328850567594819598) (lf 10603724830) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583965261) (lf 963865983540789294) (lf 7583965261) (lf 7583965261)) (node (lf 9150666052579048063144) (lf 1044926383417786406) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3244301) (lf 7231871355800711905300) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006739467) (lf 3391835) (lf 8707908128071660404772) (lf 1006739467)) (node (lf 136901614297257) (lf 136352864600136) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510288981) (lf 1117024657037197376) (lf 6510288981) (lf 6510288981)) (node (lf 16175177961) (lf 1099009161364930670) (lf 16175177961) (lf 16175177961))) (node (node (lf 253979) (lf 11544059948) (lf 8560262135479863541828) (lf 253979)) (node (lf 175926223028284) (lf 9371864810638310735902) (lf 175926223028284) (lf 175926223028284)) (node (lf 778327) (lf 10401988616) (lf 778327) (lf 778327)) (node (lf 140204444672231) (lf 972885277557686280) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 57727112224777) (lf 1135014320024813612) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125765) (lf 9298239969427482083368) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369543845) (lf 972862741596012564) (lf 15369543845) (lf 15369543845)) (node (lf 16980484317) (lf 747687700647411726) (lf 16980484317) (lf 16980484317))) (node (node (lf 131953073684648) (lf 117659019165736) (lf 131953073684648) (lf 131953073684648)) (node (lf 8929188018558074372242) (lf 8855401021365870575662) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68726792478765) (lf 127555698122856) (lf 68726792478765) (lf 68726792478765)) (node (lf 3162407) (lf 8560262109091584475156) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 891795194960723990) (lf 1335429)) (node (lf 134702322573477) (lf 100067235512366) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470204565) (lf 9150539922645040398388) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104127393965) (lf 1071964473856475204) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161207443) (lf 3309929) (lf 1071947978161913894) (lf 14161207443)) (node (lf 1548467) (lf 139652339056726) (lf 1548467) (lf 1548467)) (node (lf 1117012018962530504) (lf 9372062992111659581512) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 68727329300565) (lf 738671705165299720) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1400995) (lf 13690830915) (lf 1071984262045827152) (lf 1400995)) (node (lf 112713432342661) (lf 8264925063722461151272) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101305049) (lf 129752774836232) (lf 15101305049) (lf 15101305049)) (node (lf 66528440393833) (lf 1108015258624950280) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15772000427) (lf 963880277192015907) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 8265042159511796252716) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781959) (lf 1130494776941264932) (lf 16577781959) (lf 16577781959)) (node (lf 16980582641) (lf 107757508788238) (lf 16980582641) (lf 16980582641)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 7969741127546529169444) (lf 2483134469)) (node (lf 1499191) (lf 123157382692916) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 9371900852629469298742) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7449960495) (lf 118753162035227) (lf 7449960495) (lf 7449960495))) (node (node (lf 1237015) (lf 3252619) (lf 1098987173078532166) (lf 1237015)) (node (lf 4362575917) (lf 8855193846986918133790) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 8265105231896812109908) (lf 1827027) (lf 1827027)) (node (lf 139104664461525) (lf 101166075904008) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8412490009117514285188) (lf 16643981379) (lf 9076870070726705397868) (lf 8412490009117514285188)) (node (lf 127007083520135) (lf 1144006672785080360) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925351) (lf 138003205521420) (lf 1925351) (lf 1925351)) (node (lf 136905775325369) (lf 1062939679260966924) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15906218149) (lf 1144030864524427348) (lf 15906218149) (lf 15906218149)) (node (lf 6376005647) (lf 9372026947921477763116) (lf 6376005647) (lf 6376005647)) (node (lf 108807751456828358694338600) (lf 1130537657895387172) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3416479) (lf 1108015258624950286) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764852231) (lf 3293521) (lf 7969885242734605287460) (lf 4764852231)) (node (lf 100617327796375) (lf 13690830912) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 963886874261880896) (lf 1777753) (lf 1777753)) (node (lf 62129722695761) (lf 1130538760896692312) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 963857191810515078) (lf 3539325) (lf 1108013064030961768) (lf 963857191810515078)) (node (lf 8523341879) (lf 900806791725056030) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 9372026976508780085344) (lf 8389369933) (lf 8389369933)) (node (lf 66528440148023) (lf 1071947978161569800) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 100617059360903) (lf 92369916002344) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 8265096200508301541416) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 129752774836238) (lf 7852564549) (lf 7852564549)) (node (lf 2089211) (lf 1071975465952673804) (lf 2089211) (lf 2089211))) (node (node (lf 16040452263) (lf 117658348077086) (lf 16040452263) (lf 16040452263)) (node (lf 62127843418185) (lf 1144009971319963694) (lf 62127843418185) (lf 62127843418185)) (node (lf 9150666052578913616040) (lf 1071947981182058534) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3424537) (lf 882806691967041556) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9887797121270128132100) (lf 3318163) (lf 891813892429758502) (lf 9887797121270128132100)) (node (lf 136351858475188) (lf 117661435084876) (lf 136351858475188) (lf 136351858475188)) (node (lf 6510288969) (lf 8855355999663247949896) (lf 6510288969) (lf 6510288969)) (node (lf 7986913395) (lf 939622408) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302559) (lf 11677491246) (lf 972886377069412422) (lf 1302559)) (node (lf 21475369020) (lf 9371909846634584522782) (lf 21475369020) (lf 21475369020)) (node (lf 778271) (lf 90170355646472) (lf 778271) (lf 778271)) (node (lf 136905775440055) (lf 972886377069330440) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 12416524455) (lf 1144009973803499566) (lf 12416524455) (lf 12416524455)) (node (lf 1044953874296258756) (lf 9150368781461153497132) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7986815079) (lf 1071941933398343700) (lf 7986815079) (lf 7986815079)) (node (lf 69826975227999) (lf 90165322481678) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12282405043) (lf 138549740404776) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610181) (lf 8855446057362144362542) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722466349) (lf 138004548485228) (lf 62129722466349) (lf 62129722466349)) (node (lf 3326247) (lf 6125057705276382412822) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 1044917583902015510) (lf 1335431)) (node (lf 101716973625493) (lf 116559910174766) (lf 101716973625493) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 900819985864589366) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9298240007368015970476) (lf 108862053679174) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5704425491) (lf 3309933) (lf 8707908129171172032550) (lf 5704425491)) (node (lf 1564851) (lf 139653010145376) (lf 1564851) (lf 1564851)) (node (lf 761939) (lf 8265105227498765598796) (lf 761939) (lf 761939)) (node (lf 112434676557187077582389300) (lf 81369229328392) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 29140078338053) (lf 14228676692) (lf 1108019656671526992) (lf 29140078338053)) (node (lf 117111747289221) (lf 810740296198815784) (lf 117111747289221) (lf 117111747289221)) (node (lf 942181) (lf 134150821412872) (lf 942181) (lf 942181)) (node (lf 1693419988264583272) (lf 5368823820) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8633859947400709554314) (lf 1135017065582231619) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947084) (lf 9150503889449974857772) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 891802896575283236) (lf 1908841) (lf 1908841)) (node (lf 1144052860462170336) (lf 1044943972181000206) (lf 1144052860462170336) (lf 1144052860462170336)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 882806693040783396) (lf 4630814725)) (node (lf 11437260579116744491030) (lf 139650057355316) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311441649815) (lf 9371954895824997842998) (lf 119311441649815) (lf 119311441649815)) (node (lf 140203773485231) (lf 138004279394384) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5838725143) (lf 3375481) (lf 129754720993360) (lf 5838725143)) (node (lf 8389107757) (lf 7379472335485979164702) (lf 8389107757) (lf 8389107757)) (node (lf 1728715) (lf 8855446078252865290324) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618513108) (lf 972867685371379720) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 30239724216359) (lf 16913031292) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 8265042157312772997160) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990891) (lf 138004682096652) (lf 1990891) (lf 1990891)) (node (lf 136905641238745) (lf 1044926379994693644) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1433647) (lf 1144037461594194016) (lf 1433647) (lf 1433647)) (node (lf 7449665551) (lf 819750793988456494) (lf 7449665551) (lf 7449665551)) (node (lf 132506789404873) (lf 138001058676774) (lf 132506789404873) (lf 132506789404873)) (node (lf 3383707) (lf 675621313334919188) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208417415) (lf 3539285) (lf 972867685371740196) (lf 11208417415)) (node (lf 7010591510958326464662) (lf 16107044928) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401685) (lf 1144030862041055296) (lf 5973401685) (lf 5973401685)) (node (lf 1657386792527921232) (lf 1130534363923857512) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 7896026205551422750854) (lf 3441023) (lf 1099009163311087726) (lf 7896026205551422750854)) (node (lf 12819292335) (lf 7896107270340352737310) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 9372081028500401651824) (lf 14832804045) (lf 14832804045)) (node (lf 69826975031351) (lf 118759604551688) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8486322024707362447522) (lf 954870334661230632) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333745221) (lf 9371900844932887904296) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443580645) (lf 138005219033102) (lf 16443580645) (lf 16443580645)) (node (lf 68727329366077) (lf 747678904554258446) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1433773) (lf 138549069316126) (lf 1433773) (lf 1433773)) (node (lf 1728595) (lf 9371846805035894243374) (lf 1728595) (lf 1728595)) (node (lf 15906726091) (lf 107764488822852) (lf 15906726091) (lf 15906726091)) (node (lf 3473695) (lf 1062950677062189076) (lf 3473695) (lf 3473695)))) (node (node (node (lf 3154239495) (lf 3473761) (lf 1062950678270148646) (lf 3154239495)) (node (lf 516157) (lf 138552156323916) (lf 516157) (lf 516157)) (node (lf 123709622509781) (lf 8855392028460266979400) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443662515) (lf 108856348868616) (lf 16443662515) (lf 16443662515))) (node (node (lf 86441664369572064459407374) (lf 13087703092) (lf 8707836089169320017990) (lf 86441664369572064459407374)) (node (lf 680003) (lf 9150666011339979096094) (lf 680003) (lf 680003)) (node (lf 17114587351) (lf 12349300744) (lf 17114587351) (lf 17114587351)) (node (lf 135805995245751) (lf 118753162035208) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15637749925) (lf 109955995164736) (lf 15637749925) (lf 15637749925)) (node (lf 127557845983430) (lf 8855256905078282829868) (lf 127557845983430) (lf 127557845983430)) (node (lf 7449927751) (lf 101165472858134) (lf 7449927751) (lf 7449927751)) (node (lf 14093884496544902398014) (lf 1098968476816801806) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 16308920467) (lf 100067101294636) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 9150666020136072118318) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 110016382146554406048989228) (lf 138005085356148) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3359023) (lf 8560027923010472411158) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 101165136740374) (lf 286725)) (node (lf 64324987297813) (lf 117659287601196) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319301) (lf 1116991671687970868) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507057823949) (lf 107762542051396) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3422724115) (lf 3195235) (lf 9002893904764476096550) (lf 3422724115)) (node (lf 516139) (lf 136353669906516) (lf 516139) (lf 516139)) (node (lf 136903762043081) (lf 9298122893429356281928) (lf 136903762043081) (lf 136903762043081)) (node (lf 2007157) (lf 12348145672) (lf 2007157) (lf 2007157))) (node (node (lf 1835166) (lf 1335360) (lf 9076861042636729712710) (lf 1835166)) (node (lf 1613893) (lf 774711499179786280) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 138001997414408) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372063017957968363734) (lf 1044953867785797640) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 3154485291) (lf 131952334995520) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 954857684640202796) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 1044920335768289302) (lf 16040927463) (lf 16040927463)) (node (lf 9408965512754617893054) (lf 1044926379994693646) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 8781623039076013375510) (lf 7158066364012550996100)) (node (lf 134702322458773) (lf 138550143057966) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 8265042165009354391606) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584211051) (lf 1130531063107223622) (lf 7584211051) (lf 7584211051))) (node (node (lf 117110136283269) (lf 3482023) (lf 1044942878038360132) (lf 117110136283269)) (node (lf 1466523) (lf 139654620758136) (lf 1466523) (lf 1466523)) (node (lf 778267) (lf 9298167931624653324364) (lf 778267) (lf 778267)) (node (lf 139104664576181) (lf 101165136265224) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88255274414894044026257412) (lf 15033720928) (lf 9003074076237361938520) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 9150404808059149271080) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942147) (lf 90170355646476) (lf 942147) (lf 942147)) (node (lf 136905775554793) (lf 972858889278226444) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11068532857727317475340) (lf 1117004870861127756) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 129756131049668) (lf 8265105209906579554348) (lf 129756131049668) (lf 129756131049668)) (node (lf 66528037642313) (lf 1044925283906158628) (lf 66528037642313) (lf 66528037642313)) (node (lf 138555110064352) (lf 127550328799246) (lf 138555110064352) (lf 138555110064352)))) (node (node (node (lf 1105927) (lf 3490125) (lf 1062950678135930916) (lf 1105927)) (node (lf 101717107957927) (lf 117659958689846) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 1135017065582231616) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144046262788374702) (lf 138005084799056) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 118208171532435) (lf 3219847) (lf 1062968271664152664) (lf 118208171532435)) (node (lf 1564735) (lf 8264925058224903012382) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 8855446079352376918102) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9298276040562678857908) (lf 101166210138120) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 88858040197222780681601030) (lf 878296495940796446) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259987013) (lf 7822338313941447966760) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 16845832206) (lf 7315726437) (lf 7315726437)) (node (lf 16711884985) (lf 1044943972181000204) (lf 16711884985) (lf 16711884985))) (node (node (lf 11142328850567594852390) (lf 95668115193886) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12322920488879407022094) (lf 9371765740242601426990) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 136905372803273) (lf 137999850012710) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326217) (lf 738671708118220820) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4899020805) (lf 3211609) (lf 1107975676206120996) (lf 4899020805)) (node (lf 9076653868811560468630) (lf 117661166649416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401673) (lf 1117015860944044096) (lf 5973401673) (lf 5973401673)) (node (lf 16175194345) (lf 1130537662727225452) (lf 16175194345) (lf 16175194345))) (node (node (lf 153937533648916) (lf 10603749406) (lf 8560181070686570725444) (lf 153937533648916)) (node (lf 17114325151) (lf 9371846796239801221150) (lf 17114325151) (lf 17114325151)) (node (lf 794719) (lf 138005219033115) (lf 794719) (lf 794719)) (node (lf 140204444672243) (lf 135252279214088) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 22542605918217) (lf 107213926957100) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 9298167911833444024360) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 138001058529300) (lf 15906676901) (lf 15906676901)) (node (lf 114852565098911132447113276) (lf 82468740972558) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 16174653609) (lf 109962437656616) (lf 16174653609) (lf 16174653609)) (node (lf 16309215443) (lf 9150539919346505515054) (lf 16309215443) (lf 16309215443)) (node (lf 1941613) (lf 16845832272) (lf 1941613) (lf 1941613)) (node (lf 3227941) (lf 1044916484390387732) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 1071957876451164182) (lf 1106053)) (node (lf 101716973740197) (lf 138550008840236) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771093) (lf 9298059832039456702516) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104127590605) (lf 1130531062973005892) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013707411) (lf 3178857) (lf 9002902911963730853926) (lf 12013707411)) (node (lf 417819) (lf 131955757547606) (lf 417819) (lf 417819)) (node (lf 136904298930377) (lf 9298167929425630068808) (lf 136904298930377) (lf 136904298930377)) (node (lf 68727597867093) (lf 118753161494536) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 417827) (lf 13422362691) (lf 1098997064119550032) (lf 417827)) (node (lf 97926681115941660810297348) (lf 783718698434543656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401323098192) (lf 138003205521416) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9372063017957162926262) (lf 1062977062656868360) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7181033515) (lf 918844288233209928) (lf 7181033515) (lf 7181033515)) (node (lf 59928551710789) (lf 1116987273641459756) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577847527) (lf 1098963531296833558) (lf 16577847527) (lf 16577847527)) (node (lf 17114800369) (lf 127555697704974) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 7231871364596804927524) (lf 2483101701)) (node (lf 9002839869819446395028) (lf 112162266251316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 9371846809433940754486) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7584210991) (lf 1130534361642156102) (lf 7584210991) (lf 7584210991))) (node (node (lf 954862087049461892) (lf 3277173) (lf 1044943977549987910) (lf 954862087049461892)) (node (lf 9224227824150015983770) (lf 7379454321087469649950) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810635) (lf 9298276018015710412876) (lf 1810635) (lf 1810635)) (node (lf 136905641205973) (lf 1062931982679457800) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 125906229502117) (lf 16107044931) (lf 9003074085033454960744) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 1008898681950699560) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990885) (lf 138001863180300) (lf 1990885) (lf 1990885)) (node (lf 16712130745) (lf 891802890870751244) (lf 16712130745) (lf 16712130745))) (node (node (lf 15906218155) (lf 963886881576763476) (lf 15906218155) (lf 15906218155)) (node (lf 7449747527) (lf 9298167914032467279916) (lf 7449747527) (lf 7449747527)) (node (lf 108807751488355205487820872) (lf 1071946881670430756) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3219847) (lf 1044953867785797646) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3539279) (lf 882795692287361060) (lf 4764803079)) (node (lf 101717107859607) (lf 138550679928886) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076770979996205891734) (lf 1080976068271767616) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 62129856946281) (lf 1062968269717995608) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782210711) (lf 3441021) (lf 1062977067757174888) (lf 118209782210711)) (node (lf 8523358271) (lf 8264952079822667284510) (lf 8523358271) (lf 8523358271)) (node (lf 8389402717) (lf 9372026971011221946454) (lf 8389402717) (lf 8389402717)) (node (lf 66528440377399) (lf 972868784883023880) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 100617059377319) (lf 1080953531370700830) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453641) (lf 9150503887250951602216) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852630117) (lf 10402529294) (lf 7852630117) (lf 7852630117)) (node (lf 1024123) (lf 130849266335756) (lf 1024123) (lf 1024123))) (node (node (lf 11745452199) (lf 109961766567966) (lf 11745452199) (lf 11745452199)) (node (lf 6510223433) (lf 1008901980485582894) (lf 6510223433) (lf 6510223433)) (node (lf 8855486620552901755048) (lf 1130531060959739942) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3293453) (lf 7969741118750436147220) (lf 3293453) (lf 3293453)))) (node (node (node (lf 111062084173963) (lf 3473755) (lf 8781695104366632828964) (lf 111062084173963)) (node (lf 136901614280873) (lf 138551887888456) (lf 136901614280873) (lf 136901614280873)) (node (lf 5973385289) (lf 1135039055815114816) (lf 5973385289) (lf 5973385289)) (node (lf 1974509) (lf 1130537662861443182) (lf 1974509) (lf 1974509))) (node (node (lf 1302683) (lf 11543273516) (lf 8707836088069808390212) (lf 1302683)) (node (lf 175926223028284) (lf 8265096195010743402526) (lf 175926223028284) (lf 175926223028284)) (node (lf 8523604055) (lf 16844439560) (lf 8523604055) (lf 8523604055)) (node (lf 140204444672215) (lf 1044942872669356040) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1333122667058085924) (lf 1144008874291871788) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 128106595147973) (lf 9372026945722454507560) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074085041038983332) (lf 1044920335634071572) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 16980484285) (lf 101166075904014) (lf 16980484285) (lf 16980484285))) (node (node (lf 1466419) (lf 123156577386536) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 9150548926545760272430) (lf 1744981) (lf 1744981)) (node (lf 68727060930661) (lf 138004280049768) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211559) (lf 8781623037976501747732) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 7969885235038023893014) (lf 1597573)) (node (lf 103916265447589) (lf 11677466670) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406084) (lf 9371900851529957670964) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298240007368016167116) (lf 1130534361507938372) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7748434236364146507923) (lf 3342697) (lf 1098969576328790054) (lf 7748434236364146507923)) (node (lf 1548459) (lf 131956428636256) (lf 1548459) (lf 1548459)) (node (lf 1117015867454570696) (lf 9372081006510169096264) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 68727329300533) (lf 747678904554258440) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1466531) (lf 13691805772) (lf 1099005860212703312) (lf 1466531)) (node (lf 125908377215173) (lf 8855220874082240544808) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843421) (lf 138004547862536) (lf 1843421) (lf 1843421)) (node (lf 66528440393817) (lf 90162369511436) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 11745452171) (lf 963880284506996808) (lf 11745452171) (lf 11745452171)) (node (lf 59929625468997) (lf 9371846803936382615596) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577781927) (lf 101166076878884) (lf 16577781927) (lf 16577781927)) (node (lf 16980582625) (lf 1071964470836232206) (lf 16980582625) (lf 16980582625)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 8707610890496253411364) (lf 4630618117)) (node (lf 65424633258023) (lf 131953475846196) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215052822) (lf 8855401025763917086774) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523735087) (lf 118757658394704) (lf 8523735087) (lf 8523735087))) (node (node (lf 2080563219) (lf 3277175) (lf 1107994372333289542) (lf 2080563219)) (node (lf 8389140541) (lf 9150341752166807830558) (lf 8389140541) (lf 8389140541)) (node (lf 1827019) (lf 8855401042256591503444) (lf 1827019) (lf 1827019)) (node (lf 139104664461493) (lf 882795691481792520) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8412526037914533249156) (lf 16644595832) (lf 9076897092324469669996) (lf 8412526037914533249156)) (node (lf 1035945575462789314) (lf 7527172394363048755240) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990887) (lf 138004279394316) (lf 1990887) (lf 1990887)) (node (lf 16712114409) (lf 1071946878649925644) (lf 16712114409) (lf 16712114409))) (node (node (lf 15906349229) (lf 1008923975214694486) (lf 15906349229) (lf 15906349229)) (node (lf 7449747471) (lf 9372062976718496792620) (lf 7449747471) (lf 7449747471)) (node (lf 108807751488355205487591464) (lf 1107975678689460260) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3449251) (lf 1108016358136594446) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617434119) (lf 3391829) (lf 8560181053094384680996) (lf 2617434119)) (node (lf 135801968418967) (lf 14227767360) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348821) (lf 1008922871206674496) (lf 53332287348821) (lf 53332287348821)) (node (lf 1657386792662171752) (lf 1062977065811017832) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 963870386419851410) (lf 3359103) (lf 1071986466035187820) (lf 963870386419851410)) (node (lf 4228243487) (lf 963857187447767070) (lf 4228243487) (lf 4228243487)) (node (lf 15101305045) (lf 9298276029010826690656) (lf 15101305045) (lf 15101305045)) (node (lf 69826975260759) (lf 107764488110088) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 127005875364007) (lf 900827139132686376) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852101) (lf 8855392010868080934952) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564517) (lf 130852286480398) (lf 7852564517) (lf 7852564517)) (node (lf 2056435) (lf 1071984262045827084) (lf 2056435) (lf 2056435))) (node (node (lf 16040583343) (lf 123155906297886) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192781) (lf 7896107279136445759534) (lf 62128917192781) (lf 62128917192781)) (node (lf 1925227) (lf 1130534359494672422) (lf 1925227) (lf 1925227)) (node (lf 3473689) (lf 891813891221798932) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1207006484530044938) (lf 3375457) (lf 101166210482214) (lf 1207006484530044938)) (node (lf 1116994424628740264) (lf 123158993305676) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 8120967257) (lf 9298077857433082495048) (lf 8120967257) (lf 8120967257)) (node (lf 7852679251) (lf 81365202731016) (lf 7852679251) (lf 7852679251))) (node (node (lf 10551816850382935736334) (lf 13087653934) (lf 1044943972181082182) (lf 10551816850382935736334)) (node (lf 565315) (lf 8855446048566051340318) (lf 565315) (lf 565315)) (node (lf 8523603999) (lf 137999715434504) (lf 8523603999) (lf 8523603999)) (node (lf 136905775308983) (lf 1044943972181000200) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 15637749927) (lf 963870386754863158) (lf 15637749927) (lf 15637749927)) (node (lf 118760746303684) (lf 810742495222071340) (lf 118760746303684) (lf 118760746303684)) (node (lf 7047274567) (lf 1130537656821645332) (lf 7047274567) (lf 7047274567)) (node (lf 69826975227967) (lf 972867685371379726) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12148170899) (lf 139649252048936) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 9150593962542034059310) (lf 48933972254741) (lf 48933972254741)) (node (lf 68726792429613) (lf 130854233006190) (lf 68726792429613) (lf 68726792429613)) (node (lf 3457321) (lf 828752501456273430) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1062931982679932950) (lf 1597575)) (node (lf 134702591025317) (lf 117659421818926) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 1008906378532094006) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298226494919463764140) (lf 138001997496390) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3556941829) (lf 3285391) (lf 8781695105466144456742) (lf 3556941829)) (node (lf 1564843) (lf 136355548954736) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 8855401037858544992332) (lf 761931) (lf 761931)) (node (lf 112434528969722038816768052) (lf 972858889278226440) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 88253503491431971867082756) (lf 14362632278) (lf 8707908156658962727000) (lf 88253503491431971867082756)) (node (lf 125907840311429) (lf 7379508369780556333096) (lf 125907840311429) (lf 125907840311429)) (node (lf 827459) (lf 138005084798984) (lf 827459) (lf 827459)) (node (lf 1693419988264583256) (lf 127550328258572) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1417261) (lf 1144024267454660680) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 9371864818334892130348) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528037642343) (lf 1130512369127571492) (lf 66528037642343) (lf 66528037642343)) (node (lf 139654890193136) (lf 1062958370958917646) (lf 139654890193136) (lf 139654890193136)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 891813892295540772) (lf 11074183301)) (node (lf 11437512784544503578646) (lf 12214337590) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804250415255) (lf 954873077803057216) (lf 135804250415255) (lf 135804250415255)) (node (lf 140203773452463) (lf 129752774836304) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838921751) (lf 3424633) (lf 130854232637520) (lf 5838921751)) (node (lf 12685058221) (lf 8264916051025648255006) (lf 12685058221) (lf 12685058221)) (node (lf 2056403) (lf 9150593983432754987092) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618513076) (lf 1044925280483049480) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 25841275035655) (lf 17046986878) (lf 25841275035655) (lf 25841275035655)) (node (lf 1035945575395639430) (lf 8855337967672552390696) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925315) (lf 138005084798988) (lf 1925315) (lf 1925315)) (node (lf 136905641238713) (lf 12348686348) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 61026049810471) (lf 1135039060579942512) (lf 61026049810471) (lf 61026049810471)) (node (lf 7449862159) (lf 7527091332868290822190) (lf 7449862159) (lf 7449862159)) (node (lf 136904835915977) (lf 1130511269750145062) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178761) (lf 8707538824106122330132) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 1044925280483409956) (lf 13355901063)) (node (lf 9076653869361651925158) (lf 16643981376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348809) (lf 1008923970718318656) (lf 53332287348809) (lf 53332287348809)) (node (lf 132507192107241) (lf 1130537662458789992) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1543675913) (lf 3473791) (lf 1108016362565845102) (lf 1543675913)) (node (lf 12819292319) (lf 8265042151815214858270) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 16845832219) (lf 16980353237) (lf 16980353237)) (node (lf 65427854778423) (lf 127555697704968) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 8486285992611741450374) (lf 1080971124227833896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166948361) (lf 8265105207707556298792) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241477) (lf 698140415546802196) (lf 15638241477) (lf 15638241477)) (node (lf 14020088513050675347548) (lf 972858889278226446) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1433769) (lf 139648580960286) (lf 1433769) (lf 1433769)) (node (lf 5839167571) (lf 8265060175009817395246) (lf 5839167571) (lf 5839167571)) (node (lf 15906726059) (lf 138001864130628) (lf 15906726059) (lf 15906726059)) (node (lf 3490079) (lf 1071957876316946452) (lf 3490079) (lf 3490079)))) (node (node (node (lf 3154370575) (lf 3490145) (lf 1071957877524906022) (lf 3154370575)) (node (lf 499755) (lf 139651667968076) (lf 499755) (lf 499755)) (node (lf 119311441764553) (lf 9371900862525073948744) (lf 119311441764553) (lf 119311441764553)) (node (lf 16577880275) (lf 5368807432) (lf 16577880275) (lf 16577880275))) (node (node (lf 12819095703) (lf 12215148598) (lf 8781623065464292442182) (lf 12819095703)) (node (lf 1614019) (lf 9372026940224896368670) (lf 1614019) (lf 1614019)) (node (lf 14967038111) (lf 16845832200) (lf 14967038111) (lf 14967038111)) (node (lf 140204310323415) (lf 127550328799240) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 128105521160357) (lf 109964249595968) (lf 128105521160357) (lf 128105521160357)) (node (lf 127557845983428) (lf 9297978762848117375020) (lf 127557845983428) (lf 127557845983428)) (node (lf 7449927719) (lf 138001058545686) (lf 7449927719) (lf 7449927719)) (node (lf 14093884496544365527102) (lf 101166210138126) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8929043885775664726162) (lf 11543248940) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632852) (lf 9298276001523035996206) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057873101) (lf 135252279517302) (lf 132507057873101) (lf 132507057873101)) (node (lf 3457327) (lf 8707601875600417259542) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 90119) (lf 3522869) (lf 972878684648833046) (lf 90119)) (node (lf 11363464594523139899412) (lf 123156845821996) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 117112149942421) (lf 1135006070465888308) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104396091597) (lf 138001863278660) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5570207763) (lf 3260771) (lf 891803991053746214) (lf 5570207763)) (node (lf 516123) (lf 138552693194836) (lf 516123) (lf 516123)) (node (lf 123709622493385) (lf 9371909869724328706120) (lf 123709622493385) (lf 123709622493385)) (node (lf 68727597867123) (lf 107756703039496) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 303139) (lf 548928) (lf 1044953867785797712) (lf 303139)) (node (lf 97926681115943860034904130) (lf 7527046293573482151976) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1585320401457348696) (lf 10402529288) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9372063017957968363702) (lf 1062968266563715080) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 3020251147) (lf 131954482479168) (lf 3020251147) (lf 3020251147)) (node (lf 15772246155) (lf 963864884029161516) (lf 15772246155) (lf 15772246155)) (node (lf 16577798375) (lf 1062934734277804054) (lf 16577798375) (lf 16577798375)) (node (lf 17114833145) (lf 1071947978161569806) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 1089541) (lf 3547567) (lf 9003074039953478221846) (lf 1089541)) (node (lf 6936804533563976614036) (lf 139649654702126) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254295) (lf 8855337975369133785142) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129856929839) (lf 1062958374113345606) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 98966046916740) (lf 3178869) (lf 1062957276547874884) (lf 98966046916740)) (node (lf 2056371) (lf 139654889193596) (lf 2056371) (lf 2056371)) (node (lf 104576584825608356753915930) (lf 9371954907919625748556) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 134706483601589) (lf 82468740972552) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99517413531813) (lf 15033172035) (lf 9076861052532334362712) (lf 99517413531813)) (node (lf 8412670172895966150788) (lf 900812289283194920) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106994141370981130044981282) (lf 137999849668620) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905775554745) (lf 972859988789870604) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11068532865973856059404) (lf 1135019269370642508) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 129757137707210) (lf 9150548925446248644652) (lf 129757137707210) (lf 129757137707210)) (node (lf 66528037642281) (lf 1130531060825522212) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162371) (lf 129749620490254) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3359055) (lf 1071957877390688292) (lf 1006706695)) (node (lf 101717107957911) (lf 123157516910646) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571270) (lf 1144024264971190336) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144046262788341934) (lf 138005219033168) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 118209782145171) (lf 3375485) (lf 1071975470918910040) (lf 118209782145171)) (node (lf 4362592311) (lf 8855220868584682405918) (lf 4362592311) (lf 4362592311)) (node (lf 1810525) (lf 9150593984532266614870) (lf 1810525) (lf 1810525)) (node (lf 2023543) (lf 882796790993436680) (lf 2023543) (lf 2023543))) (node (node (lf 88859811084653856798556166) (lf 783715955963707422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 7896125290236420390952) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 138001863180302) (lf 7852597349) (lf 7852597349)) (node (lf 136904835801273) (lf 1071965570347876364) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11142328842320922066958) (lf 98966650126366) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5436448841) (lf 900815587818078254) (lf 5436448841) (lf 5436448841)) (node (lf 136904835670185) (lf 972868789379727398) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178765) (lf 8560027921910960783380) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4899282953) (lf 3277145) (lf 8560262117887677497380) (lf 4899282953)) (node (lf 101717107974313) (lf 123158724870216) (lf 101717107974313) (lf 101717107974313)) (node (lf 8120901719) (lf 1135030259721961536) (lf 8120901719) (lf 8120901719)) (node (lf 1974511) (lf 1108015261108060268) (lf 1974511) (lf 1974511))) (node (node (lf 153937533648904) (lf 11275624488) (lf 972885277557784644) (lf 153937533648904)) (node (lf 1144019320927797406) (lf 8265060166213724373022) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 8523620447) (lf 10401972232) (lf 8523620447) (lf 8523620447)) (node (lf 136905775538391) (lf 891820483057057800) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 57727112241189) (lf 918841537910636588) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745161) (lf 9371954888128416448552) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547845) (lf 85222083919892) (lf 16443547845) (lf 16443547845)) (node (lf 16980549869) (lf 972859988789870606) (lf 16980549869) (lf 16980549869))) (node (node (lf 1974445) (lf 112161460944936) (lf 1974445) (lf 1974445)) (node (lf 14430134419) (lf 9371900848231422787630) (lf 14430134419) (lf 14430134419)) (node (lf 68727060930667) (lf 118759605100632) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260709) (lf 1062930883168305172) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 7969876227838769135638) (lf 1138821)) (node (lf 101716973740181) (lf 139649520484396) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206597) (lf 8265060178308352278580) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104127590573) (lf 1062957274601717828) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161191059) (lf 3211625) (lf 972868784883367974) (lf 14161191059)) (node (lf 94905178124558540946620442) (lf 136353804124246) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1008925627905638600) (lf 9371954905720602493000) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 68727597867061) (lf 127550328258568) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1351843) (lf 13423370312) (lf 1108004263508508752) (lf 1351843)) (node (lf 117111747322053) (lf 7379481348182792060968) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843423) (lf 127553751547912) (lf 1843423) (lf 1843423)) (node (lf 9372058511608756486326) (lf 1071984262045827080) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 11745468587) (lf 954873077803057219) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 1144008871808335916) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 1107970730551590934) (lf 16040911047) (lf 16040911047)) (node (lf 17114800353) (lf 130854232637454) (lf 17114800353) (lf 17114800353)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 7305658340891777351716) (lf 4630585349)) (node (lf 9002857884217955877012) (lf 116560312827956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103366625961301253300994070) (lf 8265060179407863906358) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8523735147) (lf 1130537660177088582) (lf 8523735147) (lf 8523735147))) (node (node (lf 954862087049461892) (lf 3309941) (lf 1062958376059502662) (lf 954862087049461892)) (node (lf 1548349) (lf 7527028273677414498334) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 9372062994310682837068) (lf 2056413) (lf 2056413)) (node (lf 136905641205941) (lf 1071939182068416520) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 6641602578041397330052) (lf 16107724912) (lf 9076861061328427384936) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 1080956277062369320) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876163) (lf 16844980236) (lf 1876163) (lf 1876163)) (node (lf 136905775456473) (lf 90165322481676) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 130303739125925) (lf 1117009268907638868) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436399631) (lf 9371954890327439704108) (lf 5436399631) (lf 5436399631)) (node (lf 108807751488355205487820840) (lf 1130534359360454692) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293443) (lf 1071975465952673806) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543626759) (lf 3211601) (lf 9002893903664964468772) (lf 1543626759)) (node (lf 135802102669479) (lf 139650191573046) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061472918) (lf 1117004865827602496) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 62129856946257) (lf 1130533263338471512) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782145159) (lf 3473789) (lf 1071984267011932264) (lf 118209782145159)) (node (lf 4228309039) (lf 7379517371482252951582) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 9150666047623862812768) (lf 6241820749) (lf 6241820749)) (node (lf 69827109511255) (lf 1044926379994693640) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 127005338443943) (lf 1080971123556745246) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333745223) (lf 9298077839840896450600) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693637) (lf 16844980238) (lf 7315693637) (lf 7315693637)) (node (lf 1040507) (lf 1044953867785797644) (lf 1040507) (lf 1040507))) (node (node (lf 16040452267) (lf 112160789856286) (lf 16040452267) (lf 16040452267)) (node (lf 7583965257) (lf 1080959575597252654) (lf 7583965257) (lf 7583965257)) (node (lf 9150634525732254580904) (lf 1062940781927301158) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3326221) (lf 8560036929110215540756) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1206988890263601156) (lf 3490139) (lf 9076861023945032040484) (lf 1206988890263601156)) (node (lf 101717040857256) (lf 139651399532616) (lf 101717040857256) (lf 101717040857256)) (node (lf 8120901717) (lf 1144046255204073536) (lf 8120901717) (lf 8120901717)) (node (lf 1974505) (lf 1108016360619688046) (lf 1974505) (lf 1974505))) (node (node (lf 1269907) (lf 13087637548) (lf 8781623064364780814404) (lf 1269907)) (node (lf 175926223028284) (lf 9150548917749667250206) (lf 175926223028284) (lf 175926223028284)) (node (lf 6376054815) (lf 85222083428360) (lf 6376054815) (lf 6376054815)) (node (lf 140204444672183) (lf 1098986069003108360) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 11342766245) (lf 95668450885678) (lf 11342766245) (lf 11342766245)) (node (lf 128107668906183) (lf 9298275998224501112872) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892455) (lf 1130531059751780372) (lf 1892455) (lf 1892455)) (node (lf 9335178535360133824700) (lf 882795691481792526) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3691421747) (lf 131952670539816) (lf 3691421747) (lf 3691421747)) (node (lf 64327135158341) (lf 9298122879135705120814) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727060930637) (lf 129754720993307) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260711) (lf 8781695095570539806740) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 8560181045397803286550) (lf 1138823)) (node (lf 103916265447573) (lf 109962840309806) (lf 103916265447573) (lf 103916265447573)) (node (lf 8117540287063797563540) (lf 9298167918430513791028) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298240007368016167084) (lf 1130537660042870852) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1220629) (lf 3195245) (lf 8560262118987189125158) (lf 1220629)) (node (lf 1548443) (lf 136354475212896) (lf 1548443) (lf 1548443)) (node (lf 1117015867454554312) (lf 8855392030659290234956) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 68727329169461) (lf 101165002031112) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1351717) (lf 14228414548) (lf 1099008059235991632) (lf 1351717)) (node (lf 117111478853765) (lf 9150368779262130241576) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843417) (lf 130852286480392) (lf 1843417) (lf 1843417)) (node (lf 66528440295513) (lf 91262015356940) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 15772016811) (lf 1080973872671359048) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 7822338316140471222316) (lf 59928551661581) (lf 59928551661581)) (node (lf 15503777959) (lf 138001058660388) (lf 15503777959) (lf 15503777959)) (node (lf 16980517089) (lf 108857020432398) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 8781397866791225835556) (lf 2483200005)) (node (lf 65425170161703) (lf 136351522422836) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441748119) (lf 9150548930943806783542) (lf 119311441748119) (lf 119311441748119)) (node (lf 140203907735783) (lf 118755510911056) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5838659603) (lf 3309943) (lf 118759604551760) (lf 5838659603)) (node (lf 4094074925) (lf 9371702681051725103134) (lf 4094074925) (lf 4094074925)) (node (lf 2056415) (lf 9150548947436481200212) (lf 2056415) (lf 2056415)) (node (lf 139104664330421) (lf 891802890870751240) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8412526040113556504708) (lf 16912769148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 963880284776317062) (lf 7822320299542938452008) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892547) (lf 129752774836236) (lf 1892547) (lf 1892547)) (node (lf 16712114393) (lf 101166210138124) (lf 16712114393) (lf 16712114393))) (node (node (lf 130304812884133) (lf 1117010368419266646) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449698319) (lf 9372080991117006307372) (lf 7449698319) (lf 7449698319)) (node (lf 108807751488355205353373736) (lf 1130538757407031332) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3482023) (lf 6124994653782087483412) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764917767) (lf 3424597) (lf 8781541981979301953572) (lf 4764917767)) (node (lf 105015642742935) (lf 14362001472) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603593) (lf 1080980466318344256) (lf 48934106603593) (lf 48934106603593)) (node (lf 1657386792662171728) (lf 1130533264412213352) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 963870385950048390) (lf 3383707) (lf 1099008063799459948) (lf 963870385950048390)) (node (lf 8523341871) (lf 1008893184392560670) (lf 8523341871) (lf 8523341871)) (node (lf 15101305037) (lf 9372063005305799114848) (lf 15101305037) (lf 15101305037)) (node (lf 69826975260727) (lf 108863999754248) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 127005338427527) (lf 918826688060915747) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874309) (lf 9150539916047970631720) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 138004682096654) (lf 6778560549) (lf 6778560549)) (node (lf 2056427) (lf 1108015258624950284) (lf 2056427) (lf 2056427))) (node (node (lf 1071961176664260774) (lf 131951999451166) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192777) (lf 8265042160611307880494) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449976939) (lf 1130537658029604902) (lf 7449976939) (lf 7449976939)) (node (lf 3359007) (lf 101165002522644) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1207006484530044932) (lf 3408225) (lf 972878685722574886) (lf 1207006484530044932)) (node (lf 136351858475176) (lf 131955086458956) (lf 136351858475176) (lf 136351858475176)) (node (lf 8120901705) (lf 7896161336625625464904) (lf 8120901705) (lf 8120901705)) (node (lf 16577896691) (lf 90162369495048) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613777399830) (lf 12080930868) (lf 1062958370958999622) (lf 10551960982613777399830)) (node (lf 581699) (lf 9298167906335885885470) (lf 581699) (lf 581699)) (node (lf 15101321431) (lf 91269867290632) (lf 15101321431) (lf 15101321431)) (node (lf 140204310421719) (lf 1071965570347876360) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 128105521160359) (lf 963877534855512118) (lf 128105521160359) (lf 128105521160359)) (node (lf 127556839325892) (lf 8264952087519248678956) (lf 127556839325892) (lf 127556839325892)) (node (lf 7047274535) (lf 1130538756333289492) (lf 7047274535) (lf 7047274535)) (node (lf 14093884496544902529118) (lf 1044925280483049486) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 16308936883) (lf 95669054717996) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610133) (lf 9298167915131978907694) (lf 64327403610133) (lf 64327403610133)) (node (lf 68726792233005) (lf 138004682702958) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391789) (lf 7305649325995941199894) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335435) (lf 3440961) (lf 1098960780235767830) (lf 1335435)) (node (lf 134702591025301) (lf 123156980039726) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834291348) (lf 1080963973643763766) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9298240007367613317292) (lf 972886381565771846) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5704425477) (lf 3375473) (lf 9076861025044543668262) (lf 5704425477)) (node (lf 1564827) (lf 138554572243056) (lf 1564827) (lf 1564827)) (node (lf 1007709) (lf 9298122895628379537484) (lf 1007709) (lf 1007709)) (node (lf 136905641320661) (lf 1044916484389896200) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 88255274414894044227608610) (lf 14362001475) (lf 8781695132953935151192) (lf 88255274414894044227608610)) (node (lf 8412670172896167502018) (lf 8264952085320225423400) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 827427) (lf 135250333057032) (lf 827427) (lf 827427)) (node (lf 1693419988264484952) (lf 130849265795084) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 59926403915789) (lf 1144024264971190339) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 7896161321232462676012) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129454227529) (lf 90170356006948) (lf 62129454227529) (lf 62129454227529)) (node (lf 139654890193120) (lf 1071965570347876366) (lf 139654890193120) (lf 139654890193120)))) (node (node (node (lf 13221666949) (lf 3539273) (lf 101166076264484) (lf 13221666949)) (node (lf 11437512780695877238806) (lf 109963377180726) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 118211661586583) (lf 963880277192015936) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144046262788374758) (lf 138004547862608) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 30238650327059) (lf 3449251) (lf 134152767570000) (lf 30238650327059)) (node (lf 16980091061) (lf 9150359766565317345310) (lf 16980091061) (lf 16980091061)) (node (lf 1728667) (lf 9298167936022699835476) (lf 1728667) (lf 1728667)) (node (lf 9298276040563618382004) (lf 1062939679260966920) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 56628003282983) (lf 17046683715) (lf 56628003282983) (lf 56628003282983)) (node (lf 1646665) (lf 9150485872852442087464) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 90170355646478) (lf 1925283) (lf 1925283)) (node (lf 136905641107641) (lf 129754720993292) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 34637770711055) (lf 1144050655733727352) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920488879407054918) (lf 8264961095818015064110) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 136904835915945) (lf 891803996086911014) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211529) (lf 6125057704176870785044) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 1062939679261327396) (lf 13356032135)) (node (lf 9076653869361651925142) (lf 16912449600) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769431) (lf 1080981565829988416) (lf 66526963769431) (lf 66526963769431)) (node (lf 16175194349) (lf 1130538761970434152) (lf 16175194349) (lf 16175194349))) (node (node (lf 5972877333) (lf 3506559) (lf 1108019661100728436) (lf 5972877333)) (node (lf 17114325175) (lf 8855337962174994251806) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 16844980251) (lf 16980353229) (lf 16980353229)) (node (lf 113039213253971786519593046) (lf 129754720993288) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 8486322021408760414342) (lf 1116999921246863400) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 9150548923247225389096) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 738675560972320788) (lf 15638241445) (lf 15638241445)) (node (lf 14020088513050675347516) (lf 1044916484389896206) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 16174669993) (lf 94569274638376) (lf 16174669993) (lf 16174669993)) (node (lf 14430150867) (lf 9150503890549486485550) (lf 14430150867) (lf 14430150867)) (node (lf 16040943819) (lf 108864000450630) (lf 16040943819) (lf 16040943819)) (node (lf 3522847) (lf 1098979474081218580) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9961448981879698046982) (lf 3514795) (lf 1098979475289178150) (lf 9961448981879698046982)) (node (lf 499739) (lf 117661971955796) (lf 499739) (lf 499739)) (node (lf 136903762043093) (lf 8265105225299742343240) (lf 136903762043093) (lf 136903762043093)) (node (lf 16577880243) (lf 127550328242184) (lf 16577880243) (lf 16577880243))) (node (node (lf 14966579351) (lf 12214362166) (lf 8707908146763358076998) (lf 14966579351)) (node (lf 1630403) (lf 9298275992726942973982) (lf 1630403) (lf 1630403)) (node (lf 17114587295) (lf 107762541953032) (lf 17114587295) (lf 17114587295)) (node (lf 140204310323383) (lf 129749620490248) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15637881001) (lf 112163272884288) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 9371765739143089799212) (lf 1663051) (lf 1663051)) (node (lf 7986798663) (lf 882790749182656534) (lf 7986798663) (lf 7986798663)) (node (lf 17114783983) (lf 882796790993436686) (lf 17114783983) (lf 17114783983))) (node (node (lf 1482805) (lf 109962706092076) (lf 1482805) (lf 1482805)) (node (lf 102762974708232082422267924) (lf 9372062977818008420398) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104127639757) (lf 138005219573878) (lf 139104127639757) (lf 139104127639757)) (node (lf 3506479) (lf 7969741119849947774998) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p32341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9da956d05120b6013483292a3255720d446187bd25114aa629d86710c86149c2eb9060a54f4784952c0e11ff14a8e17b857f08460cb2950c1d323b94a7e0e9815ca53b19cc371529b8ace4a662048324a52f145c24852958a2e1252949c0e31f894a468ce8836a51f003400c840d043e02b2946c8730fe14a2e2c6877f249a14ec3205289a4ee01a2943c5450b654a163b392838c2e14ec35d444f85ea154c1f9830c889b1134259844ea35f017c8d7528187be112a93fc6770ace150293ec3f50619455e17e9156a4f708e402a5279867e0dac2d98549209949de01680291e5d49d62bf842b0659098e43987c284c3098414d8262a4e7156c39e85cea4e3013c035800a80ab042402a526f8c861e34324526d88760cea8cdc011001a0342603c00d01a501562bb805502911c9e33b87270e1508c617f8334845b08c4149822c96f3017c8cd4b7581b2301c15d8b7481b30ad415882b316f1035606c801901a91b162b985470ce616b444688c311621b8235fc08b014d187e362852d0d7d186e30f852b0c3549ae26b83aaa4d3233c3fcc8a50ff1499e2ba85b2a4cb06140e452638ad604da203c4070989498633b85670d79497e16d825aa4bb022c069525ba17242f432690baa4b3442c883864d2211495e40c8894a4ab158c8c44121820e00cc0cf81208e1b1d4c3a8879e8e131c2429a870c82c316540b0525385fa135426b8326a4a308f4927c8db101b22fc406524d8b1a1dfc383524b8e0e1c1412c8448a4930f843415247906e22a646288a8a48b044c0c88024a487346c38a8d0aa483006c2a041d583aa1e0c32050dfa1be1c64865523f8f7e01a291ec2f700b20cb291dc7e7115b227445652398e2a430a91bc03f015148d608885910a8148ce8a987bc886f024c21b83eaa46301a43f1c7e3245f23143df522da2a62232429c87310a548ae034883511861ef2914c36506963412913c3fb244b233442bc8bf10ad45363a6914c8cfb15043aa867d09891fae17b81090fd620d40a486d30659488e08380330a960492910c5850b95487e147881b11ae2042464c4870f491ece46487b310ee141a45ec2c905d91ed63da88bca43b0ad43af521b899a1d7290cc2f50615485e4618834a42b12c426183a2a427041c090475f8e9a1d7a908c74d05721d7a907c5850b9119e63aa8678a41b0bd42a483570615482e3e587e4a41306b415646798cf21312903c54906b616ca902c08b0151480e8fa8506a403136c18783a2a3ff03ac16880b901ed47f607582d500fa03e28e8c2c923a147ee35986a30a8147e615d85f70ec547de28491f585de47ce43e887f104547c63a884dd0d521dba8f7c4d30bde45328f6c85f0fb102ae055801101611eb600587ad0f550cf602e833ca3d714243be91e9a28621d28f3c8790fa722fc3e9433d85fe11142c9833ca3cb0b8c3c251e38aba0c7a8f0c111049a05dc0af51df8a960482207c11102e609340af4405880a103c26251dd8222162c0ba815ca3b71b8c28d85b2a3b3156c2e551d789b60e9a8eac6b10e91474e0f9825ca3a30ad417751cf807e104c05650c1a16e42e438b90c0a39b022c06b47858ea61e128e5c2fd021e010401251c987be13128e3c563073e0c9a3d8c7b1115d471621f84c49aab355c6aa84c4a38746f444751c18ad6010419151bf90e620c28dec8c50fc546ee0ff827283a316248da408d811a0ab2036c0f100d907360e881cd055946568c7830c90cf227443347d7a32a1f5a19bc2ff066d46d617f8338a35f0bfc8da47dba35e1f5a1e0c3c10f6f1edc3ed51518aca18623aec74d0eb9212e8a8884aa373176431f51b78ea605842c885950f0946d62cb8338a36716540af51b181160342423c847235f235c43a51ad89b6105a8d5c2ff067946a68cb8508a34f0bfc2cb833ca34b04442cb8160a347179432b51a18f1e1e1c63347cb91661f2a8cfc8d7108d22664598898900f135c1d147b98f72201a8cec8c51055466e2cb815ea3332264459882c90bb235c42e47b78f6e212a3fbc8cb0fed465e8a58876a32b235c463486190fe218242fc7b510bd203e430887f101d464e41888730fd1464626f83a890cb20ac4628864a283149c8a08828a31f20ac462888ea31b0b3416b8bc6a3171a3c15c8760a313176430b518791aa195a8c2c805117e23322e9c5290e0d17462e885290ba5460e294852b0c7d46062c6870691ab235446b889ea2ff0b64567517d814a0c6c20f517b8cae228e3db88a2a2f3450c46351778e9e13c43148776a2eb099415181d6a2e7044c08a82aca27f1d3c314913ea2e31d4416086130edd45be2d38658a2db0b1c8ac516ba2b60baa8b4c81d1007232c401516786020c0c262516580ba0ce28b1c1f322bd458615a8a6ca2bf063c15e82aca2bb1d3434782eb0ebe456e8a5881c8f771eec42e8430a2b307bc11e51578ace0c928aac7e122a7230c3f54647a27609ea322c6450a66191a441c2eb104b1ee441248018f7220023d4c7a91106149a8a8c8a511b91ff645287fc8ff7235c3fd514f87be10628a6c6570ec622848a5c8cb1191452640d914791ae1f5a8a2c8df0fbb21fc3ee514391ae23528a0c8c3110544fe16684f10efa44f6177913b91aa235c40d42f387a20bc6272850884f70bcc13d82f0a27318b432c450d87060e82285c50d0932142a89bc2c705e1) (ReplayFast.packedGroup 6 0x413296bc21704f14b5610f840d0d814b4610b820f05594b2e2eb85faa58f175c8a052b18b9617442ae8374a54f05fc954526d8b120bfc1b7926ca51b14dc29c8024a3c3091c15645cf85ee08e493a92bd251a20ea28fc55d25a90ce61fc9062816f417405b92d70672058c2a1851f0b124abc95885ca8a3f478483283390b9e40c481f804b02c61464828851f254e14d42c2906125c2058c81f851f0cd617442a18371209a154c46490628a3f419402585430a3e146482f854f209a4b6c2c2906125ba416c951883b10e61fc496f823304ed4ab610f8274a3c30ce40b185430b0e4b6a2e7c33902c6150c2c585cb0b9e40fc8f08ff9255a4ac6826854f0cd2417a956c37125b10ce696b8338a413154c831483d873a1312319c04d25450ce619c92d10c651fae0ba92ca8c670ce428f851920a20134319858b0b0a161c818906120ca4ab495b80690f861ef443988c30fe21fac0a3862d207e05fc3358b688c670ce42a1903f02fe4b2a28ec65d0db10ce682f854f209a0bf428e85890671147682f854f209a1464828804d0a3a162c2c3903120ca4ab495b837100d21ef446187eb14d51476026905f0a9e41342a690630a3a1464319905b25121f1440c883d2546419433b851d0a321f143e1881910e620f43f8832d2562108421292c7206118ce02692b706e2102403487c5103220f41968421092502de82e80b70c6522c61b685cc816f4b5c05b855902c622c42c492ca916302dc458906502c64144026857f254e14cc2c585852062418481f920925c3416c951883b10e61fc413b810904664b7a904c163207e09dc33585d106e2413495b810920ca15fc02682f70ab236846cf823325c206ec16d814b0fda1fcc4628819105620f4185927507163fe430c8247036a4822972c8c5110a149a971c873116d4b866d08d9f03d609e40da81ad03e60ab416f85170f4523263b388c90d754a9e2ac8163259522c62ac81630b0e4b2a457c11102bd02de96b80b68f631ec4418472f918622c205bc0b70b12417c0b1872f20b64abc826802f25c241949539031009640fc971866f0b96156c83187150ce60fcc227883110e622bc34e81ff04e94b8e832858102120bd482d82330cde172c295855b20c61c54339844f106221cc44487f1116e149c0a586e10bae06ec3b8864120c14a9e05b872f254d4b860b1905b207e03847fc92c984a209da957c58906da15742e7472fa55e02de96b9051009a0bdc82f8163207e1cbc81881090b0602dc2c2858720c241942eb806304ee4b2482d92a301c620dc7e288c5110a09e4293821f0ce6418a964d2c920bd4b7e0a581c11ee54b262c2866f25ba413483082330bae160c08482f7259220c4439889b0fe2052c79781bb0c5a0e5c0f5819d0bf54b761b892a98cde174241ac413043e1b0205bc16320be1cbc8188583016e416c13b804d046603840718ff91f8a094483282792546108c10f883b20c621cc38a8673116e1b8a05bc27720be4adc39790310b06042402682f7046602dc83292db0a5615742ad904d20c619cc954883110e622243f885270296175c41a52a985ee4b2482f4835a0c206ec95440b7a56e160c084804d05ee09447fc8f2f25b615748268397061620a446187a7106a0cb405b92711ee54b6e33785ca8e5f013417b81110b1647840af8ff9049e419493a8837118a20ac39792d981c2416a397c2f7256e03747e292b9259241342ae92b48c674174397863325a24b5e3a1903ea5a340fc33585890ab24b4296ac36d0b914b3e127815ea59b0bd4017830c8c671cbc82e92cd206218cc3a0872925591b662ec86428c67414493b85830212013417b80690f7e1f143e188c5103221cc442883d0fe20cb495e814703764b3c83286d90a4e1754319906125a719742c28642a59f160c084814703760bdc96752cda0ba162c966903f0e8e4784952905aa59b41742c5872f0ab24b3481f52b585fa4ad2968c17f0b954b3e2c392b10a7619c4293863320c2197432152cd82ee4b2e33485caa58f1c2c12c8ff88e5f417482f872f258e40c402592890f7e231441581d106da413417a802f25930c2c1cb8f2ea58f4abc953d05b0b124a9c81f52c5832e0ab219cc36d067148be917882aa58700bc22752af8b120bfc1b783388e5f417c82e90510e5e4aba960d061257f0eec7b952b5807e4ad295ec1090b060522959c58b23c11cbe02692b700d21f1440c883d05ee1cbc81892b320ca49d47fc858b23c240fa95dd29725730fb4205830d20994ace39790312566093c81f52b38b1604440ba815e8e5f013495b80690e5e4aca95bc027005e00ac95b52b3a0ca160c08482f70f7e1f143e188c5103221cc442883d0fe20cb40a481470db206ec29385d50bae41842c292a98cc6190a397c5830212013439792b31ff24ae43e192a910e608cc3f88148a57301a406e8027005e4ade7e2904d08160bf42ae92b586e20c92959c5830212013417b843d207e094406b808101163f1401580690f7e1f0c46288730f561fc4005814700f23dca954c5870b06042417b87bf0f8a1f0c95488c5103221cc3328885107a1fc483092b10bae19c429352b185ee04242c18149065a08cc210870aa55f416c81f92a5255a1cc412892aea553160c08482f70f7e1f143e188c5103221cc442883d0fe20cb40a3842103764aa438552af82fe)) (q (ReplayFast.packedGroup 6 0x146e185905b01c23ae224bd03f0616416c75c80b70e221c5c38c906520c619dc0708ff904a21c9c926859320c24afc828442585ee1092208c679098a024c1f544078822101a249c109016e15d43e287c3103221cc44a87f1250e16d40a3905f0c9606ec370430b9d7202dc28d8493084210e421d90651ff2012481f830b081a4c642f4440d846608e48188173083d0c2e05b8eb90926146c21c906508763fe481f8da11b3e1c4438990630e1640c493d87ed118a20ac06e8fc50a2e103410f84970c3e0dac3b3904d20be3cbc93b82f50a920e5c185470b8222017c2cb817316f2057412281cd043209e22f4c57323b5124e28d8eb9207e124c025930d02e640c2249d03f0a363ae405b870b1ff217a48ca888520ca15cc45c805d016e4734119824d206204240a487f3103222542d992790a8e4824831873f092546562f48eb9016e1c4444290650e26418c98488b8910b17a428d870b1ff2017481f8eb904a2473445c45e98a361c2c7fc805d207e0bfc75c80b70f7e1f143e19285118a20644399031110a20ac44a87f1021215dc0a48233239a035c7e280110056465483285e90b6649e42a185470a92418c94c904c8bd30bfc05b86cd0e26418c2f4904d06d64a6a2f4c0b705ea152418585270b620e2c2ea864b0bd2417c2b09256a32b01748e68fc5016e164c97e872706d6418c826854707f220c617a830c8e1740fc28d80b7255640c42bb870b20ca49ec3f98819112a20c42d992790a8e1524831904d0e7e4ac2418c70b20ca3ae405b87110e26418c06e93091f891c2e95590311d7240fc28d80dd1f8a164c39980b70aee4a541b5904d05ea1524017870b232a4a5a385c733016e15dc08492b7106221cc44487f1028e015411987090e161dfc33890610c4e149a95bc73325754aae75c903f0a360bfc6d08d9f0222017c2cb817306762de40ae836b01ba093c12281cd209a3f14832802f256e085c05552858f8a206444a87bf118a20ac81f851b05fe3ae405b8da11b3e044402f859702e60cec5bc815d06d6093c12281d3039a4134832906105ea1524017830d0ae616c41f692790c961934388871320be418c2b081b52509232608481488a373ae405b905105ee15d402692ab0a3522e697f8fc48a37414445c851b2062042498d9051207e4c0c8328eb9009a02dc2ba87c50f86206443988950fe24c1493392870b6a051c83185430a92417c32581bb0c5a1cfc826906108121b6424985351191146e98d9051207e4c1c7fc930320ca3ae4026817300b6146a98dd30320ca02dc2cd87110e26418c28b8495092210241bb531782e6093413b5307a6064194828903f1d72013417b80b70b36173c93a842b206220ec0b988731672224c1bb930520c61cfc9835303a0a240fc399930304a21c243bf92c0a60740fc7fc8733260522e675c804d25111b8631690610b1a1b6228dd319022202dc2ba889511724c5493385b502ba056428d859104664c5c37052ab88424aac196531990321f1494453178c5241820b0c05b022209640b0531583a64b028edc8951172476a989d30b25494c462a3871924cd473e90385b3209a151c831821f239d4c2e088930a884b1094196530d80964c340889030a61f02dc3899063043e09e2986c04b009240c47fc930b849a2de2984c40d252d4c1e2049296a60b151c3899266906b19dc2b38834a59f165496753039d7202dc2cd80dd1f8a4a541bb840b252d4c062ec877f0c7d4bfe0158068a5df224c43987c300d1469e02f91a6a56f02dc2b9836b209a0bd419f840d2572418c418871310e6224c93c5195816e0fb42059209209a16c417a802f23294ad68c79266a4af1d9c30a51658f8a495c2d8505da4ae1f1205bd2b5016e0cfc82e858905fe459475c903f20ba4adc977526d80ba49b28b2d1651ff14bf617f805d088a0cea97dc4db08314be62098324a3d7139c8f552f78cca173244bc8c5112d4ad682880b7256a4bbc3a0905ca5e7154c1fc869ca5df4bbc81f47d191861f42977d05d016e0cfc95352c99f8a03747fc52b5a0b60d4475c52b18812124a408c55d08164ad219cc8d710220a3a05bd05d016e0ce402e8ff91d7240fc95892b78e8e4b62958d03f1d7201747fc92d906de4a9a28fc5890a3d0ce682e903f0e86417405b905125e640c42c18eb9207e011497b8f7302fe0ce482d92b101c620ec7e28873116e09e413b92c9043e08cc8329063084619cc38a86e28673417475c92b7016e40fc979903120a2160c97b817f1ee6042417b8045001a36846cf827904ee07cc119824b0672085c15692f902964bbc3f652f9a0ba06ec0e090610b0a19942f086428673160c08482f71f8a4be40a587ed118a20ac1dd90610b0a19942e585430aba413419c830ca5f306ec0e090610b0a19942e581eb0ab60af411752b1a0b6414495183bb20ca41842c3866525614bde9798060a5eb19dc38243398aba156c19c904ca5e73ae402d8ff925b2016c7fc903f02ee4144022800d00324adc3a380dd1f8a09dc17b824f20ca49d441b88c510564ae405452f187764182977c8c510564ae490252ed8ce64b6a95cd20925714bae29d8642816f02dc75c441f82222de220dc41b0956107a974c7b10d394b9e37a844ca5c70bf419252e18a56190a96fc5870b954b7625d84b5088d4b6e41d92e30dc54826205840d2412) (ReplayFast.packedGroup 6 0x3f161c2806c9b37366c6ce84c49ee70b6c8ba4f2f8722486275cc73b083936868c789949b3f26542a48039111e46744184b79a28e03da56dc853112526562a485b09327163c19d48d78a2e1d0424a48cb8ab21722462c3912419230e2b18322917f07842e648b9a306483a45bc3af116b0eb47bc489d913a414c1a590669167074c2c8815c914b1ca4341489d86c20d2482a48958b120cea208d1670821222e2ca924a82bf05cc0af48898e9a47ba362c7130d89221e08891b68fd715643f5488585fa49fa2e7c0590b9d21fe17b927490fb1c4c91c41d58cce0752439c10723bd21c63a691f890df136c8be40f581d603d207cc0eb01f11d963a68764823f041c08f4125820e049208ec1070239048e0838122860f0bd4183430985ea0c2207dc0eb01f503de07580f6829704240a5414582120512196c2f70659051e08481468ef31d3c3bc477b8e9e1dea3bbc74f0eed209e3a6918a8ec31d343b047638e9a1d8a3bec74f0ef91f7e41387de90b321fc43e484590fe216240cc87f10891f3e40c87ce8f8b20643e247af90e61eba3e6c8730f99210e45288428feb22943fa4805917e2012409c8cb10251e9e46587a69083232c420481591ae2052404c8d7101121b644e88b490a322cc42847c9918a1f22005c8c30015149e445852690d722242934869910e149a253c871094d215643684a6902b21a4253481390d6129a147c815051d1e9e409828e80171e9c00547af8f5e002a41ec7670ac24a0a41dc53b0c2d20d602c92bc8c670d44319482b821e498a40bc755249104862a88120886f0c0c21b47f389e647f23f8c2fd23c5025607780948d071d54341419b8226066a0aec11102b9056e088815a87130c041c44137821e04da09ac10f026904c608781308267043c099415982220562190c2fd06410c9e17e83268bc71d5c2f1433b85fe0cea0fec11503f90fae18183ea825f043c097410181da04023b7c7510edd0c8e17e8322863f0bf418f406380b6018a3f7c59325f91f0e02d92b28f57017c8d2472785fa4702385c4df22e11b86151829d04b919de1ef844681630d6c05845e98f461aa43d041498aee042405681488a3719342d64335894e0a3c19a886e892f1c4c94e440f8b1e46d2206c2db22c50cd643f881684b30e141d340b7a45a16c205ac4fb23c902c601c9207231e125a056d22d0b65018e08882592365011675c804502c640fc031804d261a4142031c0b71d7201140b49031207e058c031930b1ff24b6475c80b7008a40fc6cf8da102c605a4818806300be165c0af930b1ff20bfc06e8fc5042e02ac13c847f09160cea031c0b71d7201140b49031207e4144031905b01c202b2031ceb9016e011481f80b11f8a41442ba82f706a6018c210832d107621cc45b81692062058c28d9065016a0cd494790630ce61b8c119874504ed0cd60588fc51d7202dc0228169206241442ba82f706a6018c210832d107621cc45b8f73066a074c97843359d7202dc022903f02c605a4818851b20ca02d4088815d02b214d429482330dc619cc831874525a902d6022903f02c61c4498740b19d7202dc828804502d240c481f8335015b3fe402d840d081d018e05b8eb920a201140b49031022240fc0b18063049a016c98a815880c73ae47fc92d9016e3ae40228169206202d47b9800d00323fe419a8fc520a20d4c2ba82f7207e058c6d08d9f251e418c2a380630a36419493a8713106e20ec462887310561f2444992b90b5a02b4058864b041e07340f58f2f033a01ac037451b849e1ccc13b44938222093c2ca815a816b3fe475c92d9016e3ae402281692062367c6d08163207e0cd47e2905105ee0d4c192906524ea20dc462882b00c64ae42cd842b0f5602d41bb803f0162057c206c5912581057e088815f02ba09140e640b1842e02c205ac993091e040c7b98f2f15b602d4938433581ba3ae2192c111259d011675c80b7008a0d7c82682fd06ce416c1a99051067e40fc249840b007e0c942a185310a52158c2b3905f20c60cd42108439087641947fc8573081a1c4c33986e3116a22743f7889100aa16bc818864d02e6017c94f9060892740fc75c80b7008a0d9c82d835320a20cfc249843b0e8a4a52249d2c91d71110e02f91b4861b21dc185c8cb10a9011675c85e92062012c05b85e9206215dc18682ff008a0c2c82d8eb90dc219dc7e2851b1ff210fc2218727209a1c2c2494727816e481c385c89310e61f0c94446e1816e1c5c8328445254917a6186903f0616416c75c81732625125e17a854924f90c3681f804508420c2c82d8eb9016e166c828837b05ee15d4026832d106e20ec46288731056224c98880e320c63f141869267240e150c82682fd007e4be2186c0e31f8a02dc388871720ca20d48268549005e11bc1864493807e02dc6d08d9f0b664a1c2a1854720be418c2098327238e20f2022c30b20b63ae405b903f092e17a402290650ae61b84045870b00ba124c8e690310466042402581490fe6206444a91ce8e171b8405b804520ca15cc2f48497207e0c2c82d8eb90b3641441bd804d2546108c41d899519062ce4439826b1126473490385b326220034826854325f2418a370ceb906164a4c82d449382e64c2a022c5e9092e40fc75c82510cee3f148e6804500ba016c828903109264a2233bc30b20b6038c75c45e99ff2))) (q (q (ReplayFast.packedGroup 6 0x16cc388871904e6087c89a41d19f664464042836d1022449c78981d100ba03848144085810a43627f8c02b06ba4922407c81b05dd02167f88f13010a4a5a1dcd1bb0245021678980dd010906fe2a1854b0a8e41bc89a8041259d021e2b592c8810b3ecc942912f1e2600ac0238017213e05a495c80690f7a454c1d581090aee114c46481bf010a44140af858f2052017421d91aa810b00ac02380690f7a485c3df82f7065a0ee403c87ad0106021c042823d101e10c2942cf13252a441400b909f257a41bc0b2802b1f66011c0bf928700d24a140af86650f7e46747d991192576449c3a3836f0ba14aee789802b2582150c2ae92baa583057c2c292210b9a1cf41b69135089e43c295ec15f0abe05f493ac66524e94aee92490f0a56b00f495752758e864882931c67b03f947e601e8569044a04d2830c36b20c139a62b58041064d20ce40e82ec888715d41a9802d042b152c8b2401782be16447898e691cce074c221816302ba056c00b800d10661994897816b21b241bc1248245042a0ab40d585e1033520ce0af81d30b224b840af81d30b22058c0ae800d02b63c4c7348e67106644bc0b590d920de092412292749067058c0af92210e864362221c15f03a616447898443225e4a840ba866500b640a4419922121b21d1c95a483382be1994970444382be16447d98f13106647e419f8353088644128fccf1324fe3d5a419c15f03a616447d9883320de05bc0ae805f223344141d79118906720cc86c51338a7614ac36048338f7e46f4789802d10e606742a582631126057c0e9859102e6057402f910506a615d42d8864b03d5057e899815f106644bc95d91f920de4af42a5857124c616c295ed2bb1eae057c789889304c649fc7d9529b84c64afa93fc029008e01a28fcd133106644bc8fc92638ca244628fcd263224e4a6c1318893257644cc419912f0ae2057c4ca85b121e2150c2a39119008244d41d68409220a47e497152639e2644cc0af927f213e012c95d8f5724c63eca93fd29b257a40a47348e6700b605bc96a90f1008249fc86c529b9e264a6c95d8f131eae00a40af8068a57b4aec7898f570052057c024806921b24b048378833225e1efc8ce8f572232231487880411e2644cc0af92bb00924af42a391350a864b3a96ac7bf233a4aec7898f57005220cc89785492492113c7f89135007a089486c856902f204d2967c179043a04d2964c04125c54b06789804925763d5c8998833225e057c2a592bd22314afe0148068a57b00a42b8865122cb459403452bb906644bc95ccf13256f0d9488c52b581c2449a959c1c107554ac601f9030a47305c491c52af82fa157c955c21b02694a762ad87350b9120ce419817f21b14a3e02e81d0a507155c90c52638afa00a49474833a266446495990d902be20cc9318743255d498e88c8f571e2643c41d2835924c520ce419906f22320cfc7898f5700524a740af913300d21efc8ce9283256a43c2941c5571e5d20ce899928310664462949c62d028d20ce95590f1252620cc2af8f131eae00a494e815f072201a43df81e7233a172c90c85530e6a44d2955c8330abe44cc955911925624ad61b692b3875a4412958c1e70b994aae89992838b124a0a949c33f2526416c89352a98706178a952c5890b994a7e0f9825e9067157c099803d1fe2010487881311e263d5c014929d02be4364942821d226a154c1fc88310f8b20cc3e28068a53b3c4c94dc0471f6549ce2c4836d24e54a662be804b251f0704034824ba466051a0afd13304964a3c897800d02c63c4c0af909f02ca41bc01e8ff1252a4a0a94bc0e3224d4a5678980dd01c640a4936912682bf162c7898e691cce4a5481480dd01c243647f8912702be1d1c96b52958f864362947cf1302d641bc01e8ff125063c4c86c8169213e058c98580dd2051092e1259132a50b3c4c94991270e8e4a3c9429104a5273c4c1b19118a51f3c4c95790f125130d6488c52879e264a161a6911884973c4c0b18e691cce4a14897824b20de059484f90d90b161f0c7d9902901ba03847f891270e8e09e410b815f00be0eec882424b82c6157c09a8133057a43640d5928720523c4c7348e67043608347f882ad01c6092c893874704ed4a1e78980dd21b2086c7f852859e26058c7348e6702d205ac84f90d920de49fc02f9283a20a0eec7d9527f842a057c2948135026608340d581cd055a09240ac421583620854097527d86da0c8a93cc59702b949d609a8133042a49c60d582aca4c70e4459a52578ad204d2926c5292369492e2af8132a4930fd441852398b16157c457815d026a1034099520f8ad604d2904c56b026547f6091906ea3f30cfc1b590f1223219444ca43ab8aee05a40a343a5874a12b41d551ef8a924ad44624da19b4223128f1c2dd04bd109602b8424a3bf19cc22786e310da20ba8edc507102621da8e7c1f3044d47360fc8816a38f1ac43578326a3831ac420a51b781e646ce2808104a34b16142ac865d0b9546562ac85caa3170e3c906517d8cca48828bac2df055945c62a286530b59458e2c791aa95b7087c20a45b595b616d204ac0a30129231601a88c4a0cb154c4185063817a0cb2830c40b25c5417e2ae8322a0b71d0495450518b0e1c9497a504da5220cb281fc4170b6f12ec1d145b58b6e14642da50318826455a7fcc4ff0201) (ReplayFast.packedGroup 6 0x383c7338da9273a152c32585b30e224a2a733c4b1097e05e439380410ad639a41b587d1a59e04d410d84188a43163c332817f0e620a3c2e58e0f0a863cba068cdcf0052011c29087d124fe1efc3de919d075e389c7339153119208cc0684e678a3215dc2c08e551cce1fbc1b68f2f1c1d1f461a6836506c6389c72a926d1c99034607780ed075e389c02e80d08a43373c05fc163273205946f88da90abe0ed493a8e6080ff04243e89153028e051403f8521017e002a9cec16506ca15dc10a539b89ea03e29cccdcf02d239529cbc54502d216c29cac5ad231e23126c5cd8b01c2394293cd14905d938ae6a483b5075e38aa6aac05f24f135360d187f98ff220826a4c4c3097212c425f8d4d1aaa0eb46a45393803600742c2936aa723037c677538f8b1e1b620bbc5d90b220a7c152855902ee469491a86e904bd4e362ac85cca7171bb422352d38bb24b4a9c4ce13270e37d404293651cd54e1e6d68df5256a35ca3e1c7c31b1505de088817726d54e160768104a6d7156415284bf0bb246942a0873d0e621a0a905d20b00e505c614b82a50b1605c42e588b126d622bc355803d04d208aa09bc03d026d48ae026922b0c65110e0268442a707197c2c69300a70300fc35f537f84a203429bec0e31abd0cb6026832ca6f70bf417f837895b703bc25884bf01522b6c05353798ae61c5c2d9537781de03b421d80d2a6eb145c082528d81de03c49465373872e0d7c90c5371a6e2386c1b18e1ea6e30d341a88e34a6df1f1490c4db18e6a36c29b6ccff008233ca8cdc24d23354d262749348a6d703bc0788133021e14bc012536985960bb29b3c47f088d4d9610e81308bfb17f43028540a6c7158c2b08414a6c31334981535f858e08ec9aec2ed101a207a9adc7570bbe13129acc31306f94d3606280cb0049143630384df07be11f4187934d082a14348fd4137844a04da9abc2fd06020e829aac6a50d6a15029a9c4e721e247a428346c18a6a14a4360535186fa0dd42c491aaa1e30b4c878534f8fb6142a9a6c5bb065e0dca9a5c4bb096a112a9a4c0f903531f6c28341a5835209f40d2534785ca1e8a95cd0e91dfa0d1c87a506ba46623221fec3dd08b60ff281ac2b3034d3afe75f906b02d240d209bc569026d21c626592b910e14d1630383a0a6871c5c86253418be64cfe1e59186a67b2094253533b80fa18d40e4533985d644ec3bd53378b2a056a99ac4cd104d4cce0c2813b0389215e42b88cca66318ac997c2d909ea1df2996c5a70e4123064608720a657228c32d5329856e0464105506f8aca04ca1e1c1c920de0f0a993c4d30ec54c963ff81c8a647159409847ff8fba1ffa990c4c908d2140a878c4e721e14c7e23483fc834f06140d3531d89a621c298dc28304110e6e1c0839aa4bf0f7422c8430a30f0b3431484f1230d23063dc88c090af215c1fe415382a6497a96ac4ed25a94c66166877aa5af13c496b531585721a5c3b0531390c210c2988c4f305b24b5a987c62b0ef94c360f9822aa61312d41d353078ac64b8a982d16b0ec14196268871d20ca1d82981c2eb25ff456c3b152fd8c52461a97cc4bb074d206640c8398a49f493c3bd52f587020e628c2c2b9230a1d82978c3cb22714bae8a1877ca5b3209446052d78c521df296ac6cf0ef54b26279807d01f5049e0938228a5831a4438e52bd87020f0a95dc62b230d4ae646888590a054ade02e91b0a30f461c3be52af8f6e0f0a934d26903454a5e22f850aa52b164c118484b90960efa944c6350ef946168c28208a50f128c1fd528589a21a343b051fd89e244128ddc5f7153d44d63da88daa25f0cac21a51278db61dea88cc0bd0479441616990f18da21dea86cd1830b0a173284fc58b02b541be400884ca0cb1ed4466486190c2237a40cc81911a141762b48130a06323343da87209f671064461c415007e230a7abc03d025d3c4e05986c704bd22c62af81308ffb01f458a433580ba0cda147c55d116109d62c1814683a30f7419a41bf8aee012c1d588c903de0b3c0afc1c90ffa0a3a042c3f920c9005e7898017213e02140af816503a200f4837415fa1b23d5c7898fb3008e06fc878802f00d2098c44987bd22a6005c84f815f119208cc13a912f0a9216cc388827321b23d5c7898fb3008e06fc878802f00d21efc8de808503fe086c8fe4275802e427c7898fb3008e3d5c0df90f1005e01a43de915302be232411990d90f7e46f48ce8085256a40c40bf906f04ea155c0ff812282bf43647ab8f131f66011c0df90f1005e01a43df91bd233a021400b909f0a3215dc89792b520de048c0ff815f206205fc13a50319e2600bc3a3873d224e113c89a415f8a323c4c0df90f1005e3d5c7d9804700d21efc8de90d9010a005c84f8577225e4ad48379213033a1ef48a9815f046605140dd866502fe07aa7abc1bf21e24a2478941bf837e3d5a0e8c085002e427c789816502d241bc86c92af225d06fe042803f002e427c7d98f1303a244bc0b48577037e40c489a8547220a449c1b3871924fe41742d9510583a244bc042803f037e005c84f8f1302d23ecc0358029008e102c190838b220a1efc95b8068a20b3c4c01487c900e106fe7d981bf224e0dac88c41bf867e06fc86c50298a6a4baa0dfc017213e3c4c7d9804703a244bc2bb816924fe1ef48a988c90466098c4498085037e)) (q (ReplayFast.packedGroup 6 0x38d23e1c55700761f0a61bc03b0aae484a61ac3bb1c352b6e00e92408fc70a9425f86e5253a1a0a3e1d2192326484a392c7e310e517568e18872864b454c90b9063106905de8d4876281b709a406a405380aa014c06d41718ece1e72029c3250e4a162402981710baa05dc6e187c302ca0eb46df47c3898612e425884bf075a366a392c1710baa36e4335855902c61c563a185ca8bab0a7c19281770c4205c43358163055206cc0eb81ea864b05c4335855902c6161c39885cb1b721c946d4803d1ab905de0b8816302ee469414b87431b710a5e2c285d90cd6156414b82a5021e36a40d9803d002a04c430b936b26aa08aa0bbc17100a6156429081631ba636b47288e6f02ca36a40d9882f1bea4e1c01381311c264d940ff835d1cd64e2433987150f6105c60b8816302b61484728805301c21f0c6fa415b8b1622cc0e9801d00b605dc0ad417182c60c946d4882f001a48540b843258ab2058c3358053064a018c39885210ba90c96192855902c619ac2c585cb12ee148426184b9096212fc56d8d3f186a0eec6cd4c359b6a15e46d18711067e162c17f805f06da46ac6898d990842009c8ef8db095b712e4192855902c619ac2c585cb0e2225dc19f80530a4212fc076802d15b60bfc02f836d2356344c210844b233637f46f38ddb0af2477c39a8df895b7148407784b9097e03b42238adb00b6034a56dc55902c619ac2c585cb0a42014c3a185d58baa35ea192c1630466162c0ad81d3115e016c029866b0ab214846c5858b02c608cc20f83250b9517560708de6864b0c941dd87431a850c963a18dde80a719ac2ac8163064a162c2e587430ab2058c33583250b16172c3888977067e148468584b9097e1754678805b00c64a844578d1f1a2e08cc2bc80530842111c17f836d1a2633fc0138975a3be1cd468d405399d6162c8d58d0308464a8468b85790e22340c02992a3107221b437187350ce6346a2eac163064a162c67585d5083e056c68181d30776345a2eac1630166156433583250b16172c14f82a50e52097a192c5211a16175467893910baa33c467b85211a1619ac2ac816309720a7c15284bf182636e4398844b04ca347c2c08239084e30d419289752726345c3c2862918710c960b1866b0ab21cc468f85211a16009c01f8cff064a358461b92ad2485175667b81630baa2b6c6dc8c13807a36a256dc5211a1619ac2ac816301de12e425f80ed0e624ad468f8cf30b02304c1198d5f19fe2b6c192803b001a034c21084470b12172c6b0c7110e7a477c68d4d5f8466058c2ac87311a3e160495a8cf31a1603bc01f8d5f0152029c68d924307da07fc2aa86730d3a229c39782690dc6147c2118d02982712e425f80ed2362035402e84468bab1484685866b0ab2058c14b84b1054a12fc67785d5105e36e467987311a3e357c11792431a3610641fb82050e86304a6afc1630e7a49cc8d28e26905f01046d445d58a4219ac25884bf082e33fc2ea8cfb0ab2058c39e85cb0a6a1d9c35d45d5864a14846858cef07ea00e417a8cf7021219ac2ac81631a36154c2278829105e22b46ae87311a3e1604921867325e61a643d482050eb217546e58cf29abb058c14b82a51b7208ac0d988b0864b14846858163067e0d0c6f88d0281b70154290816301de03b46b18d5f022e15946d481b3007a4d940068027026207fc06d832526da343c6858cef1a3615241ad92490e3220bc45680df25e633c4339937f1a3d0c961928d5d01c635b26aec16901c63582192ce4902d2371a06dc0551abe15940b181b3026207fc6b193650a4236a4020803d001a036c1928e3d1ad636146bf8d5d1b06363c6c687170a923fc41fa867325d135ae07080dd1ad538f66858cef01be33c26afc1631b22357c6758e3d1166345c1da8d069c7b36446af805f1b4b340c67583af1a0d35e63308e4c9abf058c2908d631b22036c71e8d5f01c2392206dc0ef097212fc076805b00c60934985844701b5357e290816b1b4636446b18d5f26fa0bf46d1811101de03c401f802500b635e26afc16b1b4636440718d5f1b4603b456d919b1af303846bc4d639ac6369467d4d638a42058c6d4803d19f6358c0718de69cc3341c67583b51a2d05c60d985650cd605c430d4db99b7233ea6d6cdd302ca36b26e1c04502ca370a713ce2b1a0d36466c88e271a1d395638082648f631ec49794e4d8b22074c36c4e3d9b0a05ac6bc4dcb8366185a6dccdb902ca36526d2cdeb02d636526c8cd911b9605946d24d9182d205ac6c84e2799ee059c67949778cd6162c9c6497581de03c44ba897700491cc639892de9c1f19ac2ac86189be319ac2ac92a49b9f03bc078853d0a7e00926d4c1b320dd015602a8e3c9b0f15a49674d538f961f0269bd1552425015602a8d369a2703bc078811100be0092290c0ed26e902fe918921280ab01546a9407f82ca01a202acd131be2015405f807e81a3016c1268158817f05cc0e98d55075e389a02acdcf017e015203fc3b51cc101561da8e6100fe49fc919805480ff130c25883a7067e0d341b2835906c6389c72a8e0f1c9a157493e87f1001a264c332847f0a3d015603580471b9e0ed473080d11b0e00a493f87bf0f7a098c8ce807f11260ebc7138da9119201542c08e55002e14846f84da9837600a426184b1074e08cc0a182391be2005c2908e55118a) (q (ReplayFast.packedGroup 6 0x45c0c181a28ecb134c2f78764a6eb08a42b28e66a6db0aec942536b9c0a0ab29b2c4df0c0e1dba9b0c8df0fba25d2993c5652311129616b87fb09494c9616682eea3d70b5c8f5531f88fe453a98ac4fd0201097e377825ea61f0e3c68b530b89fa033408047078b261c1a984c62d1c35030636983dd08b203042185301897a12bc20b52fd89fe459a952c58525494bce29b853d0c7d4ba62c88640a5c3162c2e54e139c261f6296fc3e50dce1a8473552cf80c6374a961cdd325771cb43d251e385b213d48f1932ea5670d147785225a44a1d72956d2210b964a962c38784a54322642fd52098c42482294ec5a50cb14a361f584c4a51713bc16c8ce70182478a944c2d725a9084610882aca50704ec762527d83e61bbc12e527589da34c2939c2e122bd49c637a80cd04bd49b627a91fea47748ec34e488789fe0b944435249856a1d82921c7010f09490640d827aa46713c43bd52318566281a915ccf70459361615e8d85044d40d631e91e4906740d415987f7106548462d28720a4131b1c3c25207853a06e28f7c6c71ba547ae2789288a3c7451407b4f1399d63c4c07b4d9b8956366a713c1151c4d477e2549308a3971d5c0c982aca3870af409686af0451129625281c4a3531a1411651a586a642e28cdd14901ed466621e8490a0cb1a34237906482bb016c0ae519388b632f28bfd1990bf545768a480f4a2ab0b2c93c8974a24f0c3c1d250dfa29203e2831c2c905962b12830c5c72495413640d8ff9a28e1fca7f8c52925c1221e443805b02013cbe05e80e49cdf0a8c14a82289cd707dc34147b18f620212733c2290456398601e81329c9b0b1c1774b998be22e6271ec4d314e902d637680b49c4f07d40124e1f89b60c3c6cd84149c371fcc16a93249c271f4c0734dc78dfe371a704c00d23560dea702c383070a066a700c2c9058e2efa6fec1f7055937e66c2822e8fcb22643f24df5855a45cc0c985409bcf49e48ff420d857a08349384ddfa2aa048a6edc28b0389374e27f82e50f0921a634e88ad10d1372e31e85409b8f1be42a04dc383264aa26c6c48b1b1936fe163916a9b6b18848f24db18c764aa26d6c2dd0559369617081d69b47030427780f69b43209413d4d9b89760e826ccc5ef264d363e31081c49b1b0c3c20d4d8b8a821bcc0aa825c9b0b0a8c0dc4d83842206e2379c6e90de615026bfc1ed045535ee0f991e29adb0b5c95d4d6b8e9e47aa120c345048105c633681709ac715dc9cb4d61856a4d826afc35124553576264931e9a7f0d2c8f74d3386ae3682698c2d7261d146e2b8851a82b7151c0ad4127857a049a221c16b0885347e02592b29a3700e49244ceb89ea33aa673c2d319cd0a5e2b482969a2f00ec941497782ea25da13ac05904e9344e2b493649a17134498a428f8b120a3a683c35d2585021601c808490ff00fc83047eb8b161faa02bc05710fd340e15a915c99ff45ac9084cfba1be1c4c38b90c899ef0104904482b808220aa679c2d9228e450c27a8ceb01ee1b1c059844a99e3132c1ea850899df139c1e892fc99d70b643bd4ce789da449a61bc4e70a0d2f061e888ae8ef334cc69884c4894b450c3be8779094a08d419c497589de02ec07b48af88c2142a42ac2d322fd1f8e28391e90ef51a6e15a92848d3300fc2039306873f0b947fc432d873a0e7c26242418aea00bc2a4824124ce11bc233904d10610906017888f111a467490b883108b60cb211fc241050608fa290c28104fe21521d5c04b0755146e2a2851a8a3b19849c744bf8bb212e62c7863e82b715cc38985b2815f01543368d07015e340c1d78cea815f02bc0ad858f1a2e0a7c25c85930f0a347c2cb8cf705520a9402e8ceb03ae33c413281c1047212fa0adc0af0b1e345c2c98d1f0b2e33dc2b7815b1a1e014c946851d26ee342c38b8ceb038201440a39153111a481c9b6854b1a0e19442d7451d815e163c14f84b90b261e1468f8597054a33c41328ceb19ee08e468b82a9053e07040eb84bf978a18a45e0436f8c461b7a14bc17926c902be730852102b6343c14b8d1f00aa176402980af0ac21d9c30b81b306de33cc8de854b111e4de428e40af9a0e14840ad8d0f052e347c2b980550bb2014c07782a5097e03c468d86830e26151c33985b3111e46f4454836f0d321f8c17e856315b6150430c86172396004c187875919e61a6c0ff8205015e33ba3f1cd0f1a3e15cc38985470b66223c8ce87e31a0d1a660ad8d0f052e347c2b98d1b0e26148402985470b66223c8de836f1152467433984bf054a1a0c02a85d90d321f8e67f88c519cd1a6617e85630a82185c0098759260e0fb434c452182b6343c68383610a3b148468540b7816e051a056c0ad028d0dbe0ad8d0f00a601540ce81b319ce33cc0198872852f4c0402a415b9b4a015433582ff0b120a5c0ba897702b6017c68987eb051e22bc19f836f1a2e46ac013871119fe08cc37a8d0b0842347c2bc8974852f33dc2c480550cd615640298d0719d601441da851d1a2e06ec2ec863f052e1f8c679836f1a1633ec1b687ed186e33fa67dc0550cd6156402981470b02347c67d873182fe1cc23f1c5890b9246d43f18ada986f0d5461b429782f60a5a61bc03b233a46f49418c3707160674707451d876a147468b4c399872387c70d83551c0130e661c8e090692381261cc3430682) (ReplayFast.packedGroup 6 0x1ea201dc03b02494126824903b07e64102a56d2ff172152ae76a83f31dc552a625d84ad0829411676f904502ca41eaa53c4db08294ef600c93bc99ff0ac42f88cfea29f135423d914e8397072c13d54a5856a47d461b532188d21a34269874d07ba138c990887510ee0c2c8a583fb0ec21d7413f838d10294bfe15a85f125fe4e1aa51c6ab28c552861e8862905e6527e32b88a310f5527623a850aa9370bb4a098822a933046402254978b1208c2a4ac50b292747cc9925491a3d2142aa47c48b291b16f41b952a98bfe4aa2a45d45b252d522630686b30edd521e15882eca55f01f4957530989c6117c283527d80fa4c2242bcd0b0d2e215a71ec26924f9030627780c08483013412041718e7205c26d8c1971b610fa62668e3c83f707ec1f441bf82d206fa0bbc4cd02ed30f6239846b18792eee1698bbaa7cf03bc9f35485858e3582a41c4c925d5520637a8446a5d7139c9758506a5172ccc590928b155551fe230847308d631da5e2c2cd05920b1c5e2547d9dd60d5c782547b84524ac4113547985761d82a3bd31d13f951d6204822aa8e70b2c4ba433b80ba0ceaa38c5970a8151be0318446a12305ac0b29090a8db06642f1546b9daa0d1476b50a5a14a0d1c8565469a8420c82a26d44b1dd6513478254678a520ceaa32c4bb095a1062a31c2bf0edd4bae9758874a8c3139c98c545f85360a44114545d8a16516e8f9827a902f07dc40b408f811e02a2a2cc48b06f5515e1668d6aa8ab13345365453802207d4051937e812b0f8c04a545180ce039aa15c1f72855513e1af90e69b5b03b46d646098c124ed2a25d44b21d60d1c87c544d868a3bcaa25c35306be438a4d8c4cd099226c2a24c2b52649511e2b2861ca88b021c1d2544381661132a20ca1708e2288aa1fc55b0abe08a2927c55d25c5090e9278242a87b0acc505543b859a480aa1cc46b151150de235846118a550d61669304908b2114411543389961324538542180825082a18c2bf26aa1dba3f1c4e70fc550be0fa82a703ee4a3204ac1f501295096249942504ed50b626684cb14f550ae3538816882f33dc20b8225082937d615e8df4a85313342648a86a84f43cc88383531df5509616f8784a847158c18f517585360a4411750df85660ad450641a989d206a407b50978596437a83ccdc70f09410e3a981f322e940ce819904302ce05ac76250439d6605a48155033a08641e40b28edc9d77425c75d816702d63b3275dcebb02d240ca84bd0671e0a059484b5421857a00fc6fc541fa28e4902628c4cd09963142a0ec8590a11506e8ad827aa83314d429486baa82f04ec83a5305856a4c12a0ac69b056a45aa3edc5090fb603e262cc47508d63162a09c8590a1532de230847508d632daa08c4750e3d503e271842ca78b118423a8c608d3f1a7c9e2540d859a502e89e92d4a8130b341658af8a73f4e7c46e532399ee4c8c1d254078fae25d29f5c3df19e545e68bc8762982315648c446bd8ad21af2347c68f27d6305a347c68f1821057e0c2815e8cff0944139425584aa19fa8b6c2c722d93e367b68f8d02d63a1233fc0910cfe07f2a02d15b117944d689a871ea807059c77e540189fa4a021d4d05d264620ac7ab83a898231a3460853f38be24fca9ffc2b104114ff62f88d02a7f715dc2be8654a7f30ad43b153f78dce0f94223467d8b2619f21fec0a107f94fd60c282b70f4d4fce347875ea6c30b649b092d4a7e3452c6cc53b18fee1e9c10181a2975312843b14b99973232945d685f319a12e665d485ef17312ea69d88ba8a6bb0b0415646ad8d5a4d729f7c5650c294f6e37693daa7db1bbc3c253eb8d2232fa9f4c09708393cbe2338f2e8cf719ec35e526d85b249b29d0c2cd27410fa61f48682a6bf07bc9af53e78eaa07ec15653e58a7214fc31f53e38d2e13440509184a7c30ac499253df8d521c2a9eec2b91b314f4e14581ed27a5334e9ee8cd317f14f7631a862917e54f6e23f92808397072c40d53d9858e0b3461d524385be490a9ebc69104114b062c4854099a718b4669445988b24b02985c2dd26154f560a68f7287c30f8c1f081fca7a7097409c81c4a7a304e411d53cf8abe04d29e6c1f90d3e205a0e5d1472735071e0e58285038d4f2e18c83a8a6bb0c642b6516da6ba45b29e4c6ad0d3e372a6d1c6c708950b461688da2a78f0b4c96b520f8082483a9e2c6ad0a811dde31484f10d9e450c3bb53c3859a4b5a9e0c2b30345372e31d8dcaa77f03241cf53bd801a02a29ddc2bf26ea1dba9dcc22b007a08a29dbc4f505b203da9dac2bf0d6e13743b7539b85b24e6a9d9c31b014a46b21d4c4db075212ec20e50318b4e40c4942526d85da452493644b389660402818c46f0d1a40c29d8c5f719414ebe197837aa75b06547e253ab8abe156c11653a98306075a882c4f105da44ec88253a7856a44fa9d2c30f2359054e0648152a747158430b53a1a27a1df29cfc8a30ca94dfe113937f02654e762b28616a58b1d5c962539987be11f49cbc4db061e10529c9c5330c2d4e4606480c3004937f63aa8dfca393136c8e44cb388de32ca9c7c6870f514466369911890c32184216538987ce13129c3c2b305dd363e09c8d8e8fb31f643e980e4a4e30b749384f1389ea0b648a391431e254dfe113856904554df602e80d69b5b07cc6d65379830a4c229bbc229055a))))) (q (q (q (ReplayFast.packedGroup 6 0x47e46fd4d2390220ca429181291ad2348c59a8d6f1aca2d141ba81290ea22d3c35e8d750d1a1d145a64d6f9ad2348c4088523025212bc25e841d260215a46bb8d711add348e1c88d229aef1cec3a98b35169a2d4423e8b4720a21b3c6bb4d718eae1d442ba8d231a66192c32986151ae14b06a468540a55717149bd48a78ad2229a914c21d26021b0a75cc7450e192c765a08b370d2e2c7270bc7570ea6074c9744e0d807a4aaa453c1290eaa1d448fc93010d7521fe316863519211cfe2de85408a470cfc39f87270a4621fc1a683471c0d21fe68483411a01148e19f873f0e4e148c6828e0306b2387239fc33f0e7e021c408c4c1095e0e8a39fc5231022534c39f8129067e21fc3a085d09023229c39f8523102222ae4558d051c3a0d8c71048a78e7e0cfc09488a710fe1742455c8ab1a120d2468648ab869a0d4471c487f82521304257887f19ee0e8a453c73f0a4604a425784bd114e483c75c94d2914f0a6425782a7097a1ac420c8747045521fe26084af0c160e9a39fc73f0a463444712834d1c751cfe2918525a45234241a98e1c8a47148ca388d4f067e149470685af8e4e168609484c1095e20bc1d34525a8e20cfc1b283670a4a16bc2d081690e7e46bc6de473f821e15ac0b78dc48b5f1c442d194c70b5e1c4c43f92c11c8916be25b82ff021e12bc3ab84c1055615ac33e8e468b471c443aa87531c16168c9778e188b471c443898ddd2582385a2d0ce07298e163c72194c70ade04a42d185af0b41168e393838b025233dc0ce888f112e168c2fdc5d70c9a17ea2d1c1290b4320bc71f4525a8e20cfc7038129241e021c39f821d081237a2291d4711a9e0cfc0948d111a0233dc9078727010e148c2d185450a8e167c2d08d151a3a182c3588b688a4751c468094c70b1e346425b82ff021e12bc3ab84c1055615ac33e8d21067e021c1f68727071604a490781ff19ee06746a78d11114e148c2928d0906c2194468684091a3a1c4c34e88ab113217eca3a48a7821e51c4680856b02de33e4a63858f1a3212dc17f84af0eae1304155867d1a42353c6888d0902120cfc04383ed298e15bc094920f03fe0d8468684091a3a1c4c339869d114e1ea42eb9475905e3452a38d47106ae0d7c68454719a9e51c46884d4f821e157c6a7547186b238ea2c9c7550ea6164ca6c52cd805e462a0b7c7570eaa0bfca38412982de04a23f7d18f259905e63aa875302f11c162a3857524ce2654388864b0fdd05e62ca8704825305e4094539d8eaa1d4c39992ee8e0f1d543a98706a5831d543a892c0a6e734241b08d0ca5df164c21c8704a59b15241af92cc8e7f151c72246bd8eaa1d4410e873f0d794b0610e86bca4f70e9c39351818cc24e726fbce251cb60eb471d4d4f8eae1d5417f92c09a8b4bbc1a24d1f85fe19f23f6c5c30b9f390c1dd8d4e8b870ebc1d68d56825333f46dd81291bba531c3f68de10b12163c6f68df70b86531c2c78df70b1237b42e7888d22a6347c6a2487f8ea21c4438994c91bf61024a0c45cfa98e16246f685cf06ca37923f7d4d51bd11fb66f283af1a89173e6b184b99be619b49ce41299b7604a46f0817b1bda152467e83470b0600bc025816322ca192c9ce8df30ca63792192cbdb0c522f6212dc75325e504a63ab8755021e0bfc0948ded0abe4b02094cdbb021e096c67e804b064a37fc2c082ff02c60d7c094858f1bee12e44ca85c38c9619349ce8df289730d7c017804b25dd04a62c08cfd005e058c3ab8755021e15042b281291be6173c447919d23163792192c2ff02c61d5c2608755055612dc25787530fde11142c9867d067e1c3c38285430b8608cc38881491bd9096e0b1875505421d4c153825b02f633f46dd8ded1afa15dc25c8dff0fda21fc6ee9181064a37842c980e10e1e10e46f451818a921d543a989950b66192c388939d230253746f943258aee012c192888c90ff531c2c68df7096e043c17e84af0eae1304155856b0cfa37841d68de48fdb0d7c1a98ddd1bc2164ca6344b999fa36ec6be817b1bda058c14c82a724f6454c44684b90fda0cfc1b3835f06a637a46ee8de110fe20aca3a80868fdb056c6fd813701ba35922e7c7550ea215241af85b302b61c4435e8dfa897305ec6f68dbb02c635f493d9153111a1fb48ce857719fa07940d98df31a564dcc6ee85cf067e0d9c1a980871bd2378420484b91bf637dc38985ae8b9f15146dd8d7d24f6454c44686c70aee173c2d884b929bb19346fb5373805215149b954db872e48629cec7570ea24e7225cc7570ea612e29cec1b32739536621c870e8b5f151432685aea9af392c1a98d0ca9ab1d443a985170f35173e6dd8d7d1bc2173c6ff54d3a9a6343471083471c15534ea698d0106a2380aa69c34306ba341243fc56b10fd534621d8334a99f1c5c6ff54cd9bc201646dd54cb9b8a016470e54c98e2e37a2a63c7570eaa043c17e856b0a810c1e2a683f3071e0c1aa62c5ef02ed0d162a4834524cd530e1f985530d3953062bb85b2a97f193c2eb819f0bf552f626d85b78b6e107205bc577016d52ee61b94b9a3e63932a52c2cd099a5292a5bc62b1ad552d616584e923ed4de603e9378a9670aec2f88176a0f30b6c83c54b1806e1554092515f857a457c8e58642840708cc41a407f805a01fa0afc2b704060eb4167815ea47b160c91e54af8af6) (ReplayFast.packedGroup 6 0x38fc3328e430bae1934697839722fe35d2332c25b061238ec01c87570ea6199235dc5490a461d5c3a981791c7e34bc1cb8d75105a22642bd819d0bf6390c332c6491b8a05a4684457b8252344c6f243099022157c977855f04b602c440883290a461d5c3aa810f1c7e0c24721857b0bae19942a085870b16391c6e294cb1a5e04242a782f70ea60e5c6ba8829242e1ea491e92a30ce61b2c36a8e391c8a1cec657466584b638fc1848e430bae02c42a788110a4604a43a980152496067469783971aea26ac416862925410c2633187570b0a1d4c31f425b8eae1d4c2e1825b0b0a199431f425b8162096c1c78391102205e469c425b84b60ebc6a8425b8d762044194852304b60c22364c7450f39096e2e186bb1c2e204412d80390ca637440b48d148d77199c2e1464983a61644324461d8aea15249ca4345902205e2184c37718e5096e3ab875127dd05e63ab875102f102c670383af1a8d00e601c88110eae1d440588e1102f3159430e40b18072381c4088523025202c42dd8b34816335dc01c88110a4604a43ab87550ea2043c2af8179068a02c470c85870a8225844ac85ef12b905e670387570eaa25542a08585061102c62af80391c0e04a43ab8755021e0d1405881790c9e38542c2825b0a8102c608781290072157c7038811065202c42ddc3931a590d16703866306130eb470a417982f2257439f8b6882f317142dd895f0a8102c638886c70eae1d5425b87510ea612f44ac87050a82111c24087ee8073204417b852302521d5c3aa87510ea6043c0bc80390162153c184855f068a0e3c59a8b4f12b2255c5a892190a8220a42b785bd0b0a161c2dd8b4d1696193c2f38e710d921ea21a2c3090abe02c40bc80971022148c094810f068a1aec980870d8d7a379235dc7550ea21aec39e8de4868b025c3ab8755095e1d4425e841d1c8a4ad41fc92e916b2256c2f785410b762d52184c0b102f200e404b88110a4604a42578751097a0c242b4841d068a15d43868e4507f22d645a285ef1b3d1c368c5918f13290d1671d8e5d071e0fe45a243098162153c0bc803910220bdc29181290eae1d543a88753021e1c341848e3b071e2d3c4ac895716a248645a585e70a8220a4327856f22a6396c3d492350b1a373472f86d710690c2638680b1102204a4184838f0ca62d2a184c5750162153c0bc803910220bdc29181290eae1d543a88753021e0c24697864d072e35d47218b4f12b2255c5a88829233a179c2a0888f0f5216341a286c91c8d1c3605881790072148c3258309016220441948523025235c471d43098a9e15d42d8888f233a462c101cd751a5d02c60bc88110a461d5c3aa8751016238fc2b286150c9619a471d85751b3e0fb41fa83f91c720c2472240b182f2025c40883290a4604a43ab8755021e080c980870d0ad2229c38880b10ef20fd459b895b25811de63ab87550ea2393c72586150b7217144aa85408163130425b84af097a15d40588d3f0ef11c360bc809704064c0440883290a4604a44f38d3d07f20dd459b420382f22044291812904061c3469989e71a7a0fe459b895b1a6a34ec72b4d358eae1d543a8810f0aca34d42a085bb0c29279e094839113cd34ce40882030e1a05e409485751a8a0e446998b450ca20fe473691811cc935160bc82030e1a166c1948523025234f41fc8377166d1c363aa87510ad20c2639b86ba840705e404b88110a4604a425784bd083a080c38683091a8a2cd42458b4c9a8b04a4291870d06120f246918b3f09122cea691c48b090e2d8a386c47d08f62cd41e48b3a8613148c094875306121c143868b39090e0f245ae470d8ea61b3c5a1848707922d9a382cb510d9e2d1a184c5690eae1d44184861d83661872184c7531cae414400b420387da1d443a985751b3e192c39b879c82f320442918129095e1d4c25e8d2323f235141f684150e1a1c1401a8391166a25645a88309091611f42438829233a2d345a38b4922a6223c36782031ade05e42ba83d11a6535be3ab87550ea2043c2af85410b0e16ec30a80168407148c4ca8d6f02f31d4c72f81790e12080c6e647058e1a04a469191f9097a12bc6a2841510220ca429194710e0a35c61c78377166926562ba865313291c160948d71025247e469e947108a60fb42918ce90e0a34d2a38cd3b1adf157c29181290eae1d543a88753021e0e3c6b7470d8252348c8fc84bd095e351420a88110a46043c3868e3b0abe4dec71f9471072e34baa38c7570eaa1d443a98d6f966a256424584870a821fbe2dd879a8e1b04a469191f9097a12bc6a2841508a60fb440885230fde38fc6978397166a122c243870c8fdf04a48fc8e450a4615947068d090e0b1fbc3824d458252348c8fc88110652148c3a88d6f1c8a3424026802f1a5e51c471d8377166e2d043468d44a8e304a48fc8e450a461d5c3aa8751021e157c9bd8e3f072e4ba495a537b8abe4bbe3ab87510cd21852974cb4f12b22d142a0868d0b7a2d3295ac751166e2d041f9868d1c721d0459f4d75806a536a6b7cd231aea35ba69dc55f0eae1d4469c86150cba0eb469d4d7587220e3c6ba8d2a9aef0ca41bb4d75825235c670685651a7135be69188110652148c0948b35168a35bc95a83769adf204409489590ea22d3c2918b3506521d5c3aa810f1ade1a345a683770abe1cfa6b7cd230252)) (q (ReplayFast.packedGroup 6 0xbf418185170a2a143ca698c390989043608682ff05fa16ba2fcc35f256516ee1b28ee68b5f146c77383491dd1146e1aa83431de104361ae851a8217042c08687a68b5b0bfc181938a8b47139428345a189ae148a2cbc2fd05fe0dd22c9c46108d626b22c6c47508c226da2bdc46b08ea26ba2b4c4750ad115d61e483d1134515a61e489a48a9f11ac4c8452386020bf41d1451b85fe0bf41b1835121c112e61b28549005e48649178394892f14a429986188873162c2ae88bf23b90fe605089e8872b011c1b28068871b013405fc02d017d0d162a585b085570aec2f884cd0ec505be2a78d74825304a455985a5156904a62d485ab15f500e601c8b63199e16a4645403980722d842d28b3a8073169c2d58c88800b00e46f282ab02520014907856b095e12f410e8e0d083205ba183c6f1088d0aae01c830705563912183c0390e190aae0e880050252483c14c82a70d0a08ac205816e84075324a678e5282f319cc95192470d3900e60948005040600e40bc882f1c5105e615580050b5e16841b581791cd10aae01c84b8840700e40028129105e34546f98039000a04a441785a11cd216bca638cf70082361c0bc8e6506e2122c72b83ad1cc616442c68dd103ce005c0b487131a460f445b441d18a2e3ae201cc005025233dc0f38039000a168473481790b5e0744a6387510ea637b42de879c83a300e40948005241e15ac17e875709820aac25b84af0ea21d4c087859b03a20dec33e85a11cd21e740bc91d483a316bc0024179800a15ac0208129095e12f43e8416f8b4239a2058c1e719ed00e6002803906d60dc43a887530b4239a4a2c84870f3d017e3a987510f3500e62f28005098212bc93d40058a4604a40878005040600e46a781790162165c20f805f02de08cc2b488b3235e46ac1be8421087207441838e15076a351a183d2cd10524674397888f060e39b41da8d58860f0c1c1da8e710ae6125a183cd571ab61c4c28d425b88ea5292058c0391a9e001408780b103a20bfc3ab87550ea6163c2a08667230507466a883b51cb502c60bc8203000a148c32980b11b7a15dc0b4804b1ac622348a988c90b7608cc01c8d4f1022148c0948753166a2d441be84530b26168c70c8b4d0db612145a340b1800a05e4329803904062044291838f259a46744478d631b7602c46eb81d122e20c1c3898dc9273a37620e8c5730ae237646ea939d04b505e60028179068a38441c88d3882f320440e881791c21074601c8d4f102207440bc8e5683a3080c01780391a9e00140e8837d102204a43a98549241a20a48ce9153111e0e345a883450a920e3401c82030a460e546e885770096530446482330da2164c00b43958a920e3401c8523021e05bc2b48e6502b6005c9ce8df2871b00e410180051022148c094816902f237cc6e880b1273a017c4598e65002e398c2b987130ca216b20e8c0391a9e080c408852302522cd40bc8e5702d246bc6e84039902200e40e881791c51074601c8e0303a238942a4800504060ddc17a88110a4604a43ab87510ea60e3c9668c7513162cd4414919d02d2223c6f08dc1016219247178e2d0bae15c49c7851a83a3080c01c8e03005e0014408852302521d5c3aa810f0abe0e34714854f071e4864416889903a206741fc8e2d0b0a0e542a0864b131a48843a0837487f3193c96541d18072380c002838d1c520e3c101802f0a46153c90c88290abe0bd409487570eaa043c458924b002a15040e88e2f043a3782101c0390406353c68243958eae1d542c285410cc6268a1c6c81126f5080e01c82031a090c261da8d4a8407204410181791a290c1e1838719233a223c8b8425b9bae12bc25e84151b920fcc3338c968407080c17f80050a4604a43ab8755021e344468c8d010b1e15042b48d1d04b633a43298545118a467444785ad0aee33e402f88b284b71c4c38c8d211a1a4e7467e4203800a0ed467641d18ade16142c3858b1c5a38c46e085d70ce604243d440b182521d543a8856923f20c22002c811000a05e471f40059bca00e470e8d4f1c760fe472280b104b606747038cdf0a4604a43a582031b8a107c02f8233049e391c00288b31c8500162b986730a920bd42eb864d0a361b14447888d0eea1dcc44b919d25ca1cbc2fd85f90216001408686e3071a0e543ad81d11061080e01c8e1d1a9e38ec1fc8e450162096c70385490a4615d4294857b1c86080c28d457b9a9e38ec2a485230af6080e447919d040515ee2bb87570ea616b432581db0c8115d66a78e3b0aee04242a482f505fe148c094875709821d5415584b7095e043c33e8e0d0a82391c6b4858f0ce602149638e4287f304a43aa87510ad247e46f283098d7a48a212dc0391c3a353c71d88110a4634bc1848e3f04b615ec722425b84b63792184c7570ea2511a12dc0b11c0e1d441cb825b195a1d143428e07095e1d4425e8e39082a0fcc64c425b9c0e15246ba919d111e146c72183970d0a12bc25e825b0e5a1d147238e39082a15cc1f985ad0be22e5a12dcb9b0be2199c65440b18e261c647238de5273a38e201cc25b1a5e204401c80b104b60c2471d86bb02f2199471f857505ee148c09483f91eae086c6f243f98a9235d48ce888f237e0e5c72284af0ea212f46b4841d07f22e5c4d08c990bd621ac2f886870b5919960ce80b104b60c2471d85490a46) (ReplayFast.packedGroup 6 0x116c62e42ffa3d645143f942fd856252520a6c7370e15008e1e69494803b1b3c98c4015803a05340818929002a008c343845309160bf40ed89091282243c47782cd079a142c4408825270d0bf6011801d0d0e122c229814d020624a400a82fd121e237c0efc3cd2825008e0ef814d020624a400e801509ca03b417f875122ce13f42c6840d10ea008c8a182fc881b142c28388350d7a1b52011c14d03be0bfc0ed801d02060054440882503c2148c484894127c2008a17fc14d0206007400a879e83bf007426e814d020600543cf87a10b5a0534081801d09ba00543d08929098e139422981de802b24a447484b1002a13743d2414d803a04142d78686821b13344b3401d8ad224a4086801d11d2053427289b103bf141c43a914303bd043600e86bd021a15a4494810509fa0bfc1e4891485ff24a40a6845105fe10343c984910a6f43cc1dd910a881b3e8c3c98490829b14f42bd410d8aea131c00e814d0d7a043443a91430ad224a447481df83c20bf2086c5691252139429b810d0a0d05362b48105098e24a4272801d11d2246c235850710ea450c17e82e1020224242b48929003a246c257893b081a16b40a681de8b2f0b5c31a92ea8aeb168c8b384510b8900762b48575125200543d289290aea00542bd8105003a165ca2e89288b2f24a400a84511ba6225c2cb4593a8b60bca2bac56912120414497892912b203b439e87511282139c166857509be459c27e859310ea450c96b473d921224a44d8891b128211ac166873d25d523d623592028aeb15d4a2b873d8c5224ba29bc8350a12141c29b8574803b15d439e801c8eef1ddc43a47ed85b225d4230934e848707bc12146c589ce34c233ec2d7296d153e36290f0821b114c086854e8cc70b644ba4301899a51e217ec94123d623d200ec30105fa0e8c00e83a48b770d2c2dd45c58fda114417f8e2d061238722d1c45105fe38ac6a48c351c81168626883dd0142215a2b4c5170d0d14f6229810d2556153a29bc453255615a2228c66708a114be8bc932e88a314bc49486d508a114be22885a1125e0f2c48a451185964e1a228c52f08a24bcc34384530c421e0429b8511125200543d284df11de24bc2d183028a6f1d4c22984b122ce01549ab85370f1624a42858881104a14f44c389650be625fa29ec9150a7a253c2f989448a7b0b2c9c388ee8a5f114400e853d0a5e148c30c401d8a7a14bc00e86188b4724bc2f989148a6f19f44de896b0be6269a228c53d0a6e076c3214303a93e142a011c53d0a5e18649da88fa803b137c30b4015921211441818969021a46cc25884c705ca008c00e801505fa0e7c06b8787121e0bcc43b914b12fa136c054837d1276246c33185c488a31e1c8d9830312d212c44c591b30962131c22985a31102209443b914b1276246c3868d0b120223ec134845104bd262e26384530b4621dc8a5898a88a3452c228898b89b625f649d89150a270ad46cc4451803a008c06b893b029a246a181d1b309fe0bfc18186ed08a20334289890092d323a44974967856a480a4b0c2b11c99257ea2d8bc092bb11849014921899a24824add3f110392566264891a8e571cac6e9495786a63ba22d6c2ff05fa04342d6890e91d31e3447441a988c202ec0d4495591a224d642c85a292430ad4a5a4899a6360bb2438c2cb23e920c61e48508896303b4418440d896224d423a893b099a0ad4272850710ee22048a58899104a1a6c72682ed1236240416484db11ea245420683c910e223ba474c9090a0204140768831098e139449a88bf88ea229ea2d85069133452c47d8935104e24ea44bd199073d220e0b28044906b132c48a48318ea64bf235ec4df0d79204623687ef80ce03a23b9c773214a3b723ecd47301761f623e8d18511a60a0c44147a7830a01f470d479b8d8e4a7a1cdc3cb07351dee96c87208e7f0b3439f4779856a45523bac6ab057e08aa12fc1f305be097a3b9d46b06a60d7c850475b8d1a4c1239fc2b128151cf618082fd0c264642397c2b922d6342a386c2b51c991c16273943a8b5f16bc243890e8dc70b343f146d587a224ba2c9c5930a0d1b2e16f8e3c8d8b47a42814597821a165c4be46878b2e1a1a35ec30105fa4d1235dc6bb07760eb47c146bba1260ebc7c34687821a243a33ec67d134617dc4b4467d8bde17c44b3444989ee1122332d44b06a20d9c1ae90e486870d0c1a78eec821b043417f82fd0cca3bac77983411df5199617f82fd0cca0d341ac90e28ccb0bfc17e90e7068e43ca2e2cd0b11f5077e48084a90046007406b85131282139c05984c703be240416984e70046007406b84a905fe0bf41818665088e11ac23986c71236243c3bd84db11be245442c8cf1125e16b62e2837283bf114c2428507121e21d443c91430fa651449e391eb11d224bc0ef88f48a2716b43c6878708a6121449789091276243c1eb82b52972142a0a6c3ed0a2624a42298015240a02cc26384b1095e14bc2d1887510ee450c42e914b1a1623ec134810501fa033449084e307ba10c436391d30cfa25048f588f5081a05344778133235251e233ec1f3096212bc29b878d1ba624bc8af82ab11dd199626384a905fe008c00e830301ae240422385ad0d8e250416987e28cc709a40f984b1095e007400a87290e6a097491c822c8c93479c07245fb8c4a45022d7c2ff0602))) (q (q (ReplayFast.packedGroup 6 0x1fe8858f0902d242646aa807e829305ac784400980123ebc03fc3af21f900261d683b51f310006004807f000212dc15085170a4a5344080810480130524004807f00021d448d78753029e192c3338de1088637920a7c5170f4102de26888568003000403f8009000a07646cb400182b646bc00480b7002a01fc2a5800902b606f40af87550eae04440ba81e50ace15042b785b31122219c4469217111e46f43a88005054e0a6495882270d860fb425e84b70b2a111c34281d10ea637fc6f092a30846000459c8c87190a11e4439814f099a51e45ea81bf118d079600a807f0a9600240ad81bd03a205d40af81110272166c00287570eaa0a6425b8753054e12f411481e50ac615042b785950b66111c3a4888d19062cfc6498c0b242e13b40a88de1084a30a421182d3048507960048df3001201fc2a5815b037a057c6f09267111e46f40908d2a83a300246f44175801237a403f800902ea02dc6ee8de103a207660b58cfc83a3090467e41bd8eaa12dc3a984bd0e22222c1014175a35e056a0afc07f02b6057c8d7859b29ae38820afc367069e46bc682415b80fe170c0a4c07f0b360024002818113ca00146cb81671b7501fe0048cfd00fe19bc29e8009000a365c03f8009029205d40b1815b037a057c6f48589005a19bc6fd8dbb009648fc00a85550eae1d543a8919d237a113c9098ddd033a157405685411be6265c2f8899882bf00b43a58cdd1bf637946f08dbb299a15542c180690f7e1ef48de91530246484c13a88c9075e057a0dec07f0cde1d443a987350f39056e0048de906c637920a4c66f20b617442ba87351bca02dc0a488ab06c60d641478e0a8293001415382990452130425784bd1bd205241478df1082a0e840ad8165235e36ea0adc751167a2d0458e8b350bde39920a4c4bd096e111c0a484af1bfe37842118b3918ee03840b284151afa36ec02d843882930fb46fd83f707e635946ee803f249d02de0028d96815b1564334861680ff00246f6404d809601fa004c0050ea616bc004854b0a8a151c0b88daa801302dc18485a3015a07442d7815b0292002411980050e9601340de888f111a46f48a9921707560b3c0ec8db719ca00b4091887303fe07bc9fa880b04e608f407087451ca5076600287530e5a173c3848421247a367401683b8837b15dc3a88753037901362d783090b4602b40e880b702b6052400485770ea21d4c026888f037b16c431194c0809b07640de85af0612168c05681d1016e056c0a480090aee04248de804d25c9076618485a3015a07442d780b702b6052400482370aee1d443a9899f13361b442d9897b111a0ad4175915310360eac0dfd14323d506f618485a3015a07442d780b702b605240048235046e15dc3a587510ea619cc36686d70b66324c64a888d0e72454c6718e6d188e0eac0de82b5243e0baa026c3090b4602b40e885af016e056c0a48009046a08dc3a587510ea6013464a8b43188e0ad4175881b103a452c0df8b9503b207945ed8c91031a189c6708338837f06242f58ba9067101362bb80050e961b442d9888d1126454c13183ab0c6206347218daf19c200b40918873072a0adc0df40098466056c00287531b2637146ea81070a96194410a8571068a0024026888f1b82173c6ec85c525ca175c6e8866d0c5e32422e2c7530ce61b3436b8dd70e72324a0adc00502d205ac6c94149816e16bc0e885a3061202b400287510ea6056c6d78dd50a9615dc025814911921c448a9879d111a192c1a2415b816e16bc0e880050ea21d4c2b885c50096056c464864122a601146db888d0ca21cb46b1879d0cda36aa2e2c5af0ae202dc0e88309000a1d5c26084af0ea2364c6e2802d0ca20d1444791bd10e6067469381210b8a374210ac0051b2600b42b886510429056e2b880050ea6012c4649153111a056c32080451b6619440b88d631b5519062b888c922a622343a887530a960d140a486238c961c443ce40b78b5e07442d18309015a00146848cf91a3233d4328854b02ce02dc67645cf8e5a1c1a2e2c66d0ad2185a05bc1c100a202da2d7c5a31a22168c18480ad1cb600146d38dcd02ca074401692991aa115ce31192e483a3168c0e885c48a474fd440e40ad8ea21d4c333879d0a461c4439c872d0159151e002854b0a8e36ca056c753015a22ac32281bb0b5e173c6828d09075e33b2056c0050eae1d4c2c78641037617142d785cf1a4233d46768cf90ae6152c02881670159173e2e7854b005a05ac35e888d0d0e454c1d58dc48d7b53042d985731bb11a1e446889322a6098c1d583951a81173e0028d931b6636dc0b483ab245a056a2d7c0051b4e373472f8d510b02014468881650b5d17162e18e3b1c960d8c68845c3a6e60d941b38e3886130c243338e1686130c242d191af0b8a173c2e186511c590c262d191af061237da2e7ce5b075a3892184d1af061217162e78e1c861346bc1848443800a0eb46d784431a310c261848e2c8b5f092c03f45ad8b5a2fac3148bf08b5b18d43168ccc864b21fc19245a38e864a9a2c6c3df08f610522bdc2a3052a089a2bac7290ba115a630d8563074514f63a887530e821e72291c7510ea61b220d2c119034912c676b8edd06963b62206d437081911460088c06871f11442588f49071e3d02258c393072e439a228d1091ea20e44876440d98aa) (ReplayFast.packedGroup 6 0x58c088810f1b721c246c8492f83aa07aa361c75103d20444089810f0cde1e4c36190329253134c21c491d85764c742fb9268923715044bc4917a26e02e48ae4915857a410a488c3df08f6112a487ccf7007a106a485c41f28dd095e26f876e84a71b3c96a84672269090e09582428107095c12982ac809f020c027800a9213354c0394901843a495a06bc011001a035a3f2d291010905ee2c2855f02f64bda090c3930aa204843f294be91fb0aeca0d87628b070b2c9c3858325fd23ee26d8d9b27d123c67ec80dd1db523be309870b08260e920d7c005035d23a61589154803b139c00e45f981da49ca1abc3570bf116ce16085b28cbb197460845b189ba16c214cc47b0531113e27e844e8a670b8c299458d89aa163212fc26904bd155e26f94888077155c01d48e3840a52c2462c6031b8522ae0028cf4912f0adc9d8489385064f4a419c2c910652246a119468911f0a94a17488d83665112445c2b727e5220e158916c90ff0ac49af420d800a083242bc3d10a1520d627d91e5032e110a405c1f90d051e7e7fc88748efb1d449ae474b8066482c909473d856623aa38ac557005d1c2629c85310e291c1e32393308deb07bc9ff46f384d208a22d9c113021e16ca36bc2c103711b0e13c8277057e36b2332c2cd059225ca317c2db04c9150608881130a8116ce30981b883ab0a44089810f0372076c0f1853f0a720754088810f0b6618bc332896f12a626144a4807d0c5a3a44335cf8702ca3de2332c0130f16168a317c111021e18bc3328947128625344a5862d07a2424c4418f008ccb23c4279807d0a8918be4b789851292260c03e862d07a23ea2311cec902ce3bd22e7c5cf24ea11844dd45cf93721b144da45b385ca168e2f28905125624f400991870c260f2c4884527a73e4cba111c6950d16149a010c2c708ea190200fc2c925fd006e0818950802724dc15a85a31262004c49e82cd0036502c48e401b802624f416685b3126e0ad427b801b08f60f7c176881b228633cc471801f019a50043639232803f168c009893d126e24c415a82cd05da206c8a191fd11f9006e009893d059a168c33289308027173c48e86230cd623f4163863101da16cc27c8753126e168c49882b50a7e14e400d801f0cca11ec26a83df098a0e243c8892b0026242c8da84770b4a111c363862e8027004c010830f274a52a411180a68c47173c48e85b309f224dc2d18931056a238c165866508f60f7c27993691036451c165850d23fe02cc47e87010895173e49b82b50b9e455447145cf820616ce49b85a31262249426685b3123a1716a2d93088b6724dc2d18931124a11d4a52893d056a044408a85b311fa19ac16f870111c6099416580b30d8516ce49b85a31262249423a84cd0e1a24d441145a3926e168c4958799124a1e3449e85c511fa5294230891d0b9e16ca2e2c4e7059a1c3440d91430efa078431a88f08b67238c0f082ff11e1168e49b86d70b8a0ad413d881b103a450c8a585a30c464fe424c84d1122e122408188e305964554286891d016613dc2d992808b4709ec40e914b1036450c8a38113021e0af42d181b904d2076c2f288fd11e24fe424c8d3123fe24f431888e28daf24dc49284cd0b251b5641186cd90b20bca364c2b51b7e1d82361c4e90a191af68cb93088d3f1334924469788ea4d4a343c4670da61c72318c0ed0c6119de440882505da0b24478466b85ba044408a80cd1ca911a623482a08cd313342834665922e505449b44a58e9e061431584a48c831394901463988d60a82318c75305ca45ca317c2ed25b21c7a313c77d0c9e1422311c9370be223aa30ec2cb059a25422fec1ef27c5173e088811505ba033437a82648b8b040c2e288f7122e241447182b109121e3c287936922aa24f440d93eb123917163ca878f11ee241449b893d0b87134434b94348b671b1c3768ceb127916c6354931e8b5f13ec9ed45a38026008408a810f0452089c35880a88b07206c24c8b788a8f1ca42e54545a12e09ea2a0c2db03ad14f61e592bc8a6718e43c24525a00a3f5c06e8ed88a3715340bc43438cca513428d83431dcd143693c80f6897b1d342688812878b0cac1e24197832e4aa225bc3db083912be23085068927138c150444f87ce031422544438dfa1bdc0ad4439856a4c0a212c419270210521dcd2af0fe506de0168165009634dc46441af835e06dc15643ab89f219121d0c3cb111100be017835900964dba101c53304d207cc29a852904050d1633c84050d850c261d2882b00890a9e15a936885431324283429989ee19da02bc05708564b6a00ac01520f10a5e00a8df484eb0054a184243802a389a120c0150d3d08f600a9390846f00546e54235802a4f2210ac0151b8d080e00a8d8a83cb005437941d9802a4d320e8c0150a1906f600a85fc82eb00549aa416f802a49120afc01523f5056e00a8540804b0054012414985ee52ba03fc1e903c2079c325910b00fe448c335911f02b605248348cf721de3c247a9835702d242648638d5509260a5c87e912b22521c4c30e415b9e12447c8858faf1ea60d9493f87bf04c6467444988c5075e43bc87e8cf71aaa41a484c8577068901fe88581e903ce3ebc03f8f0902be41a40168f53072601ac0ad415f99ee43bc7a9835902de48bc93f415b833e482c090407f83d2078403f866f223d)) (q (ReplayFast.packedGroup 6 0x1b3c21641798bfe056a05bc46b1a1602dc46884a310b218e20a4c65911aa4cba084c6351ad502160708ee080b3483c3588086807b1b342de85bf0b0e162c2c2856f0e221d043a187350bf60bdc01e8059219241dc8658fd9218e04243398085214605e431940858212154c04288290c4a05220bcd20f105e021c0ff90c507da15342eb886880b300f439a874300b23f7c0718ee280b300f42fd87430d9a16f42df85870b161c440bc82d11f923f8474b805902ca3f04907882f010e07fc7ed83ed0a350b460bc803d0bf61d0c2c3858b1f9201647e98fe11d2e4a8c9488d0682f317ec0bc80590e2215bc1fb82f70e6a1d0c36685bd0b7e16e42c3858505a20dbc2118673254620dc41c80e310ce21b423c85730dbe140475987710e4e33dc38587a086df16142c387430d9a437433b87a685a301640718ee51daa1f9495141798e86162c0718ec4807b17ec17b87350e861d042c3858b0b0a15bc388803d20fa05e4840907720fe3b14815842306dd05e62c2858b0e8600f483e85bf0e7900f62fd87350e861d0436685bf0b0e1614294856f0e221c247308179007a0b4486e41798e861d042c282d1218d00f62fd87110ade14a42c285870b7e1b343a087430e6a1c24730803d182605e486b90db0c9e42fa0bcc5fb00b24a8c41b88a903fe1d0c2de85850e2219cca6182d121aa42a42a6808707da05e2384c6330e121e9e772816520951c2602c82f72546108c41b883910da15cc82383bb1ed915ce08481651dc23b8c33985550ae61b7a319cedb02ca41021b7c6730c66041c2aa883710724b94436836e807b00f49e745fb8b12162c3a190730e12162436687430bf616fc2c290b102ca40f439ec03d05a2492a384c5890e863b5a2fdc7430b16162483985890b0a161c2de86cd0e821d0c85881090e6a15bc76b90ab216642d47ea81650ce60fdc81e8677083642844c785530bf6346a33bc5bf19ee0b462de85b903b60b443c3832485a316f416886c30ced189e41188591036450c16684e7099a189c6b046c3a2c244fa33bc2d10b7a16e42cd8677188a18a43618ad32622237445181db0caa17c45c046c38ee2040c3d046778b7a166c8c68bc70c564b5c17f88dd15a6228c32c83d102063102168c5bd0b0e16143d382d1188e31143848dd3099a2b4c27494b30a122e0443a914703b61fcc5e342d18f4e16f42c385850d86374c39e84e505a20ad42668921296647dc55d82c903b62b02168c73d09ca16f42c385851ba62b8c165858b0e860b4433b86cb04c2303405982b10a191b0e3d385bd192a0ad43618c8f099a1394a5991f7172a0b240ed8bda8d8716f43618c948f4f16f41e887090e7a325464785bd0d87161c2c5874302062b9415382cb09e6206c8a382d10d8603da39ec5bd0b0e162c2c28dd30f1e323456e82a7059613cc40d914701ee1d0c16886c381661b0a384cc470f1e3102366c5bd0b7e2792361c2610ced0b462de85b90b0e16142c4874105a21e1c537844d8c8e4f0a168c2d1089a2b8c13d8dd3103632548a193c2889b0b4416382b505de208c42c844d1ba61e3c56e84cd05e5113615a913f0f42040c57242d1858e09ec40d914705a213cc22680f728863212226c2b5227e13cc28680b3089a321c3c786c318fd19de2de85b90b0e16146138c1b0cee30b46e98acf0f0e1e3c6158c250d870f4449046778b7216f461386290b0e162c2c285890ade1c443a087430e6a41f4858805921ba431c86d842325da4a8a091d23b024519962c387290b9115862b085db02b5004e00988348887004c22142038026080a00ac013002909d600982748483004c12046318026347a11ec013047908de0098236846b004c11a4215802608520f2c01303c9076600981d883a3004c0e841bd802606f20bac01302e91876009888482bf004c0af415b8026056a012c0130049173e0d781328083010448045b38c6a1e9a2d1c54b126915063768dd2803711d49014013803607a400988e68a7f3b4c0b5909c8a733afc29c909b02ca3c3229cc16b02ce3b42009c01300361e5c36181048037006c49541c9a09a474208ac25104e1006e00d8904822717c40e4401b8036004a087d1ff229244da00dc10f00361e2c082410f8036004c08781031249043e31882bf05ca044c08a80ed0efa0abc1e8810f0f0e24c433b949c821f0f4408781dd008a239c47b811911d514c636688d083930f44266914c82230acc89f401b920a006c89f8113021e0abc39e85a30371006e4c493e50222072400d82b312d9006e9f28989022216cc33282ef1036208c8a1885927ca262408885b312e6006c08189bb0f4213941e8850b0c7233c423985cf136626a44ce81d58d524e620e4c0ed022604540ea81030efa1e82088c61d12a204444b987f324fa451c13e880e82232544279861d03b625b4159850d0172246a00dc9050a7e1e8c088866512e614c431681e312da061415982eb10361fec0e4807d003514c629f811112e618b43ce89bf27ca14e42988113022a172c0f58963125e169c72c877c822314fc9f285390a6207742e58963021e0444819854104ed16ce08881131b4914fe29f89050e7a44fc482453f8f3a1d442d982c103aa14fc3849172926f01ac2a8874a926b01ac3a540138026241236bc2c725fd14fe29f8113021e1b5a29fc53f0a6218640f188e68e13) (q (ReplayFast.packedGroup 6 0x3bf4780864d1dfd063e3c2877d0b22063c32140cf819e031c0124933856224c631493a08c4b09a4312492f8546360a496c1f304c924ae308860302b5241e4838024924f1c0c37d8ada924b1aac385492184261df2108c0050421247ea508c4292374ae41ab895721c1246616682d7177505be06581d902de01b22e0c5bd0b82056a48bc47308d631f205bc0a1016d244e0fe91ca92234d6c462490f87be09041b4890d8632529a483c16f1f89241609d823a8da31b4492890f0920332dc6598cc68c5f055431747218d221c8211cc46f014208e247fc6910142357247ec62d24c923e62658a7291ef183c300815a907714b441d48f38f5e21aa476c4cd0a12465c98e48eb835606c415648e78e6a08b2472c2cb122d02e605c8582809f0b341658af28047008c02742238046088a005c023001521ae011886a8f53008c3d447af80461eba3d6c0230f59237689d91ea9183064411e48a985960b2456148998b4a1c7a44bc60b224d21c68a5874d27f221c490e4885856a0b24174881d0e9a4bfc2f8818519fe21c6250889690db0b3c8ac41138576044a2dfc5bf0ec11ece23a84cd0f6521a62d3865a90cf169c460932890c74eb401247b789e618b403e87f30f6e14f2402c2bf0bca1d9c40243d787ae4a72430c2cd227a34c2425c6352741098613c8260908b0b341598827a27a47aa3d9c7b3104d210e942919708d120fe16491f690730f2431a9456906f0f44314945690330f44a594815825e41744874805845e045c9e046278c4e5122393c5a5079e44e237ac31326a11b9e26d831b207d15ce066839e8a9b1ac49cc451b867a0e7a1b4c6f10dce056a0cac19504790bee16f86f90f090be682688bc85eb0f94735428d8cce374a140c4fd06d1008e0118818841345a437a40b1816240ca011c02308ea1184499891f106e082449f86ed120e1e1c49c872711ca374c3c68621125a0f441404209906e008c230891f08ea24cc2358473121a139c10483c9051a24e4483851b0f2624b2146c4e7106e0bd42a685ef11da079c49642098e9e24641ef802308a60bec17c89130ae64e9434286a90d62025c49c88f905721d8446388cd102a20141468208906f008c235891908c2247c1ef8475126611cc48684530996133449c86a90ae520d62c786428fa30c3c39ed4a907451c9e266874d05f60be407584e90e4d1a7e2f888fc8a430ad426687d10d3d0a06179884705010bd617a82fb05f20e6442188cf0a421d8a2a6c5f70a9914cea48931084730ac4348823905d91006438850a878313ec172836983b2040217bc3d108450a2629987a485030bdc17c84e5077d097ea02931c80470da44938281099a24e426489190996244c1e0825f123e241c144851b125a0744011890c8503241c1b489270782139c14043c1920e0da4493893f0e7a23941e0892d08021e2449c440189d210021e0c93f0e7a23941b4892707a20f0428588f31102209428881db11d91cf639e825f123e0da449384e507a20f241e6892d1226243441a86390cd224640e88938906b097c48f873d06d2249c1e8892d120e220441288348e7b097c48f890706d2249c2858881104a1cf44968835a61623fc3c4870d12711cf61b4892709ca0bdc17c88751102467c41283bf0c5a4c2c47988ff03b60b1c39e482f87a2140a200c0eb05f20bec3a684cd102621dc334425f920e20bc05d88e5017a23fc059881909c6108412f8933073e1002144c2b1056623e440788ec85030bec17c8507051221d4140827f1029097e41b893f04be1e1c47c8939099a20d241bc51b125a1e4c49c84cd056a0a2228dc3d10a351af626686bd104d20d6158828985f60be490182870512476a417c81909c60bdc17d842f120e3684431481986d2249a1b5c81906d60db478248199de60dc477a47e5827608fa1ffc0a107fd0f0616a83c086d30da44834771a65e0ed49cd46778706056a2a6c2f505f2134c40c931c880324fc33b891e8473211411c43ff8d2208e21b4c77102062394200847707fe24b43f28369127e20fc412878b105d0ffe1ff854d08f61e4449f84f707be33cc3cb881b105f0a9c49c436985ea0bdc2d283cf06d120a627b891088031004499480f8d6e1c2a200c78f127e10043cc892d121a1f961e7851b89e20bdc17c851a864708c419b8529001a0c8a3b8c4011219153648c8799126615343b847a786420c7c00694668ee31e5c49c473d85da0acc47643ff87fe247a393d33d054d0ffe27783ff23da51ca1e0c07d07811c2615a83cb0c5a2222200c1030802239236fc17f06f919de16686768d9b20943dc88988cef0bec17b84ed0d9e218496a462583e649c22dfc6850ec6179470f440188021e2c2df43c185ee0be427983c101f116fe49f89070b7e17ee32393108b7f10043cb892c8a374f0c314884a880324e427985bf120e24fc28d84d10802246228dc0eb0a35100615a84010a1e455448f85d787be33cc40d82a68b7f13cc3c7890709f2100416582b512664554a0a850d123e246405980b925021c0447f45b98bde10e22b9c913272e24622a6c2f505f61a3426892270d35146e3a682fb05f2129c412944888031204229891f09de0ffc43187df28e6241a1ffc2fb05ee02ec217423987fe126c20041b7847206da216c68522961a7a211c47528b90dbe5038a99263a29d2168c49b0932) (ReplayFast.packedGroup 6 0x674272883110f6228c4d9c1dd136509fe03781090f0e076c13f49bd937227f22a7c2b703de02849eb4109a36601bc170930b262a26dc084854f03b626f41ea899513ce105455084cb14120acc52489572975279e1ea8a09135e358454f49bd80de46cc4db854f03b6042417093152616279c4f489bd082b1d4427e80ed07be11fc26e86a9098a109420a94a30ac6176c30c49e9899627a45278aa10dae2a9a4f4c96716fe52145db49e7a616132c27382cd0a12220441291370d2f4e1c4fd454f879229848d989b72616132c273850910ea450c51e93c714b504264db91b3261604244dc854f07aa2a842658a09056626fc54e4109899604241ea8c1f18d61a5c63749bd941e0acc52782c705da208ca1c94128a9f132c2a782b313ce26f455249e78566132c27394930a11153e5078a0b08ea153a4dfc4e7059a006a4dec973058e293a4ddc00b0f7926e60ed806e936f078403749b5856627e24d9ca5d13fa296c1e489e30be621a23f7c0970fdd044e316811293630b3c999450388e629ba238c4710a0526be2f991ba935b17dc66d49ab89ca0aec421462b8c5626324d4c63513190c1e19783068a9f282c2a789fa871b152c1a9838c934f16440ae494f88e6253a4d2d3111389268e3f989dc925f288431a8aa08fa318a4565439987960e62368c2d30da11c5626d87d08b9f059438a45658aca173a418c4cb1061088621d839e842308841084493857a24ba22ac45509252066272881887ff11bc1ff45a188b616824a5c39313452516158894a8acf0b2c4a2420385b6080a1a2c56706891436165850c93471544a5f49a188d6520a4cfc2c905962b224cec2c9059a0b2c565499b85920b2c56349978566480a4cac2c71491263e266899693171fcc8a3881b13324da24c3c46b0992263a037c06f2365244e03e934880df262c4c3806f122626541e88a77143229f442281e7140126563c6897d87a229da489c9131316261c4be8999285a2654272801b14f1266615a8a7a92fb244c4c5898713320b24163897c933350b42728a7b14f2265e15a801a9227262c037891307a21e4c53b49139316261c03783d114ee1e24489899585920b345f0491389ca286453c8a7d0c6a21144c68a01274250cc3048912932311ac4c7c2b12405070e0e283b50385263623a92ea93170f24037498987a2296a4c3c06f0792294a4c2c3d1079231324c1c2b1274106fe0df8874871306440c9838880df01bc8d943ef88d611d4542406f87de01bc272942d28b614224bec573177925ee1598e4c92e711d4a4d4505944a1c3450943ef87de01bc27e8505143225cc500884514f925ce1648a7d0c6a47aca2b88df11c250cc42c88250a16521c23a8a2d0b6229e241cc4e5107d14161f7806f0a0a132c41c84e51062220441289f7144e25be159932490730b2426584e5107220c44408825270e283a282c3ef00de079c26584e5106221d48a185051286132c2728831110220941648839290e28ec3129137149d250e51093c3144d1416265842312850fbe1f7878700de108c53c43ef80de1e1c27284cb10622204412930b084644dc52543998c5a25ba037c06f142909fe3c684e514b6297c40c89fc80df25cc0378a5318a209fc235839909ca25f21ccc4530702139427e86ed0a8218844188875233e0efc194844707be295213fcc5104fe13944bd850484ff13942828875233e0e0427e878d0dda150431083bf065209fc1ef936684ff141443b914b1082296c52f8a551b3217bc13f921b07320fbc25e497394a601bc4b9867d09ca3144282897f90ee452ca3b8a5e92fb20c44bdc875228625e68f58a6092e701bc0f389698a021e9233ec47514b901be5298a1500de1e4c03787870996296c33e8a6080df01bc50a410992d22982037c06f09960424530406f8f12296c52e84cb09ca20c443d88a30c5a25bc43a919f0a7a01ec03c806f13f925be2f9865692db468c9da406f88ea0e7c05988790fa621ec45180e51206039c015806f0132026c4b68a5480df0674985800b0f8e01bc0f182771e7925b60f183030cb217942d393b51635042616b810892d70acc45e425f856a097a4b4ca3d14ba11d42a7c4e70a9d259e5d985ef176d0e1e1c3946c92cb4eac2e549638e5a1d142254581865e16f42c046f18a960e322c0c6f10b3106de2c081b680db01b412181b890ab215496b495989f6490a2e9c52d0ba50f961f286fb1015255e2358a82860f12ac254830692a7011476c816520e918ce319907687e741241f9863302ca52aa1f9d07f20ee0fcc83843f592a6255c31981651daa0fd474b4957a0ee255c7e4495392a63f024abc3f520e1254e82083f5207525469478446929f11ac63d408d81de02324a6cfe31df6037480c494b8572297a1adc36706b63ba23dcc46b0142141410387b9110125261ef847f23811a363468a5c8f3f1e7c17948918d561dd49dc9204863f0c7c2b388908d731ae4486494787be111c02e92808b6311fc96f83df276a16c447b832f060d251616682c715a1250e54e8837154915fe26f827480af15fc02b48c3846e004a2d8c47f07be137416086a90b6247c438588c29283133452f493f8992295249ec47f2802243e23f86f1121d24ee18d83a492270ac451647db81de4e22339c4e90fb514ee33981228a6b14d4489926e8a6b14d429d926e9273)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x213413e818b031a21048a588130fbe20041cd92f50eca03ec0e380350aa619d4044813d027e23ca4dcc2df27d926de1e592f4934f0b7c8e9929f134e1e124d9c22d0ece36124ccd36905da0b24562455ba54a156c2e5452f8c5214ba20cc4d50831261613482e68a470b240f7852312d51dbe19483be8ab70b04307855b0edd0d76874910706ba3bf22eac54b298200cc2ea497f808a3c040b591128ef7169c3bd497d86fa16241ba493381661c0441447bb8da602f423084e3226e22fc40d849b0f751c7640d81ef10124462351c6850d661a8c38e823723dd23e626693f891230b7c3c28d8f04c91e6e37181af0f0e049c53c8a530f120bdc53b46e3824e01bc5398a53285a06a236dc6ef1ba61b2c2c881f301da0b7c3a9915e835f06bc0938a7c835f00740d7812700de23e4520862788c2139c16986db12fa126c3f141af92fe261423086270ea20074093899901da0b7449982bf03e636b413481af14a650cc448879b0dc524ce273812714a629dc4998a2c933346dc4e74985803a14043d1497f803a049c03788f9993a312447c8836835f4ed435b85dd045206bc8a84627a85a01bc093801d12fe118453d89850c4e294a4c2cc4d13321c124bfcc9d193e189c624497d99ce02f44be4609904a4f8200ec12700de25fc4c288f9285a50cc53e82cd136618243c983c914f244f400e49b3945a1cfc4d9498592fe049c037898514e629f423086e30d9e26ce3c98a78930b29cc53e8a7b08c252924bfc12714a525ee8a4896a920b18b44d848c183de04b2453d237045921b615e80ed05ba09a40f9930d277208a48e591c3042207944604535802214d2257c4e3095d20c60ee89f08997078454641278996049a3aec2c9290d132e272945b1061089e05e886c832b4c745484127824e0654037822714ae1e1c26584e308c2141c43d88a313fa1e2452d839913662852113c4cb14ae138c230897f0a0d04b61678904824f049c1138195099601bc8d981e7025a295c27184610a0e21e43e98a3d017a076c0f1888713c6039c3ae88a692cb06ac2bd48a7930a42dc3a0907502d242e23aec2e501da08341eac7450e863aea096c1e7032a46cc27f82e5057a132c0378501278a076c0f1888704ee0f54271850710ea21e43ae88090fa61ed405e87a5073e035c0968b0d16620b3c343896501c904b60f180e5012e04b44539032825b04b40d993b509220c9c1c743d598be318459583d50d2e52724b2d119012e1a146bf475d983e30843ae8b20914f4a944b24227824e065403781db0996295c27184610a0e21dc8a581e7136e1e1c0f384cb09c611842838a3d10ea202445384ff05ca089c6018c0507aa1a5c0f18b1a844f02f411386d314b9089e8ac82cf1429049e0ca87530a0225ec0f981270bf20412093c97b00de295c265846109c6141c0f982bd032a0b7c0f382270f0e26f407684ff2396049c52d8a5d13c61d761ea8696824f07cc16f8267024d1bce0f986b7137208ba113c1e709961184271850710ee452c0f982bd0ea614044de8dad137606441138a5b07aa297c52a85ef26421d7452e86850de5089e0f989b9044e09a43d249bd8996229a4dcc0a5137126ee3a982bd1b5a064409589b9847a0e7a093c12702ea1bfc0a891d292f7076c0ca806f14ae132c27184610a0e21dc8a5897b0f0e1e344dbca2914b64f7452f497b92f6079c26584e308c2141c27f82df14ba296c1ea869703c6278a4dac9bb00d125ee2658a57114f272c4bd8a148d2f21e43da887b1146169c8b7920928210a1e4ce9486832b01bc14381950d2d1b164c78aa4885307cc16e80ed0efa064415e91cb08511a5e54984cb0353138c23088a6832b0a1c4dc89b7136a132c2308c371102209437186db059a1a5c2658461186e220441282cd13d24e1c0f984cb08c21b8c36381a90d8a26f43a882bf13ce1aac13493b9138627dc6bd81951b591b162658461186e21d48a186c5141127a62658461186e220441282cd270e26f43c989e78996118437186cf141526f616684cb08c230dc440882521be0bba4dcc9b7050e01bc4dc882310b2139c41849b9859a4e1c50249b7850e01bc26589b703ce139c13d882310b233c454648c1918235ea4dbc46128b630da4dac28700de26dc4dc89b5099620dc51a49b583ce132c2308c371102209416689b505d926e651889b789ce4f8441188591061081e158811927820a2c103497d8db64c4a143c28714c110a613486ab23864ee40f2823d253d0a1e4be806f14ae132c27384610a0e21d48cf914310ee296c1ea874f070218a48bb92d7077e10a4143881292fb0784265806f14c2295c50a84610b2d06a616c81a892f70b540d448f589ca23d2476c2cd05962baa20ac62923c50bc69e881d682130b2c6f3406f85e201bc08489b711da29dc0ed8a0104f620748a58415055629f43c38a7a882b042403789b7236623b4170931503b609ec411885914ee0bc4273862714f618e420a8a7091db042452942f1821226dc529827b104621644be82f087930acc50042f18a1611d453c41098792042213fc5f318d904264db81092366132c037930b04fe25ec3c381db21be23b4726882310b20bc2476c9b909ca23b452649b996fa2dec27294c492f709fc8d9930b137226f421184e510622204412897b149526f62118a0a84ff01bc4db827f137a) (ReplayFast.packedGroup 6 0x12b4254813b020a0274160877505360404036805d00b641cc7be83af282d00667348a1f148e27b409d80a9043600640ac907b20e23cdc1cb8a74863f0c7c9028df8863f481c080412b82de240404694a3095212ac04e8105158210a44f686ab01da0b043a8800d025650840ac81b905460a7473781010e8a1d0c39680d70ada39ac1ea8447052e0cbc540846d14cd023604e8105158224040b784290f0e287c4f68a470f261aac16085e50c1e06cc04689b3045e1d143a181ed053607dc47b831f064e0e243d5815900b60de408084e1068632246478c7107e70f2c6b64389813a06cc480808d13660414560816f08521e1c50f89ed07aa1aac160822f03da291c3c985e50e8a1d0c14d860f03ee23dc18f832707e602cc096880d103e04ec1c4913701c6312c7638e7907223b2a1f9c13b262a191420883890733037c0718ea2863f00340ac839901ae0fcc18f804287e719142c043998276040432284fd0822103489b881b101204b405e80df0b5a3f42046c09d036606b430786010bca0414560890102de10a450f8a4713da1e4c35580ed05821d4404b808d28be0e6419383f2882342647ff80bd0b590fce3a1874507110e660b789010d5602740d98751058204140768ac10852287c52389ed0c0206b4046945f0e861d1404b85e50f2600fc1c4c37d14ea2a54540839914cd02366fe808d25a202a491b800d02b240cc2e0874107e64a0c0338c7882df02740f381050f4613fc9a38ac1013a24041c48277110e05bc26e93b50ab606cc208416f820a1e8c1c48887158209dc27f9347013a03b4480816f0ed2156c20881ab124105be3d18105073e4d1c0768901013a0b04249812b1cd206cc0d594630efa12b40fa806d02de0174248818d071e42dc1ba8ca1079e31c2249c1050f4613fc9a3809d12020b04114822d09261dac2ad8411a06627b21c4c7a3020a0e7c27f809d01da240416087511b5a26ec06681910de6063456187510ed20e242084ac383e602cc117809701ca1f4c40f827b14b12b060f1809c9577035c35f4a2d9a623312480c09d03b62964519809d03ce24043c389e9953628b454a490193d2079c04e418d831a24024f4ca95143e0ac445e88211146027454b89e914e928b6158913e93d34bc42d381e313d91dee3bd827a937b065c2bf409d813a281a0c6c4672325027652c818d013a211444149b590560e924d8cb13076a5262441c1e1143d205e2d98ab0831b063404e4813847a0402408c2d72675201624b91948e4311bc39047f9a6a201741ba47df88c644ba3eacbf9187604ec5b347ad80c61c9e73781d68c774e0c40b82368a9f1aa423f84a587be10921e9c3cf00890e6640885a907a64cac3ea409d813a29620d0c4f30211027654a8a072462212408284a5013a48c41cc8a7509be1e1c2a7801304f6206c40e881f10121fdc3e987b5148e2a5c5458687034220122a7c39f01661e1c5238a9714663934441881d10421b1c36988031146374c545854f0c4218ec31e8a8102be4e643ef8a6683430b1c88c828b0341129604e92310e4e204c40d8a9b143e129452347278f5a041404e8e0124621fe4174881b1042207c3fd88a30fa61c9c4de48f3a3920e142db82808e4f1e1c7008923143e291c54b88f30c5a01e403d89b1073e02cc3938a6701362a0404fc6b72731026e23780e501ce027c04d89b4937b380491884df0f0e0ba440f87b50fa620743fb881b101226f22dbc4df0d6e029418d85b693cf0c3c1bb49bd9c02287c5238a97151606140d08687100b1a14a3147f98f0e0274700923105d22074401881b10121eb408282e509fe03b43a88a4714662a5c0f7854f22322a0454591c9070a3814140839f00220c6c05988830d8e374c81481fd055a1db41d247ad873229d20d0cf2f2232025c0f68804813b04141cc8a75013a48c442482dd01da13fc0d082bf03e6410c96284ed0c1a1a8e0e7801489db137ca31857f0d6a18f400a41a184f6207c3da87d30f0e0e7c05984ff26162a2c54b8a3308ce039404b80a1150219d43518db12796005410a87f8813b041404e9231261613b204ec10509fe0e6453a9231013a230c13d82bf0ea2137c27f80ed20863814262839f019a030c1f593b505ba179435b81f3103a1fdc9bb826703d502763c38923143e28cc54b82c9030a25ac40d881d103e1fec3fb87d30f6a23cc316807900f60714985839f151602cc23380e501ce027404c87ad00161efc3e3807103420814908804c93330464558497ba9461e8a1e2c3cf0789243617588bd059a2fe244cc4631131204e9ec938689db2a6c40984ed151519d627f85ff0c1a19d400a82370ece4732479c8fd143d230e81482fa909b0e941d3831b070a0092424d13f1535204e54d8861143d004e00985ff0c1a230c22182f58d4a0bd2009c4df28c636c42bf86b50c7a004a359c6b31219200630682748ff3473411b47df8b4a0f3c32c4765832e056a33ac5ff0c1a08522a9c7c700e114f689f8bf8878718342bf439987322a521cdc18512d61fe49e04399940e17cc1cc933f15350e663c38a95140e2a5c2f9827b1042228c1e5839910d2287c0ee89ec87030f2c434427d816613cc28641c7a09a26620c6c7891535062e4bd87f2827b169c43483b50ca903ee3b39374811318b41e583810bde134c3a680eb09e60b5429e83c31092)) (q (ReplayFast.packedGroup 6 0x4c208ac1e903ce0e7c146866d0cde018c4da90330f1a045207ec01903ce0784007866d136a05345d68bf712d6207c3da91df0f1a199c07e8cd505f60b7c4ac878519921b1c37f845902a232fa0a6c00f03ce19b44da878d0cde199c07e8959029a2af44748ba4829b256416f800f03ce26d400c811902620534164896b0e5e207c3da91df074a1e1417d92610d8e1bfc1278151197a1a3c38d903902d23b0a0a8c3a523ae0c6433b40fd8cde1e340f081e903ce09c407e414d83c22b1409ac8e917d104ae438881c801f04ac00780190f4104ae0f381e903c204ac00c8b6516122cb45a4825f162504ae0f081e7001e00640958bad16ee2e2415c8134825707840f38019053a07840f3800f003204ac15b8135921a20748a5836e826307a40f090331aaa0c7c7c6412b971204645c482c11895029e1ad84a8807301141b1803881232dc48f58bae80730d8475e402f834e06945dc400f803204141cf800f007202440f181dd02b22e6401780a7019a03243d280191732066c2e3899309a60532053cedf21761e946f787410b8e43141b1816e805f041400780910032078c0ac81dd00720e7c017888702a205843d28dd3110e03b43a9926f0bc20b0c041402f80322e640b1818110563b7c8668f3f217641ec8538549072200ba048c039020a003c1cf84ff05ca006409881db01224a940ae81350336029c06680c90256483c2af817b0b961d049a8412b85ca1e9439486e104ba0a4c0dc40a780320414007809103360e7c098813503b613fc17292a502ba04ac01c80ed0efe1e943a080a7036214d49e740a780321e94388904512a618cc10e8421089e07f450f8a47014e02ac01f813b25060fb4838902b00ce11e4432930e843b035c35f81fd943e291c09d928301c63f220cdcdd30e521e9209ac2e501da1d4c0da81ad0ab20ab430a82550bb2374a048c019020a003c09881db025600e41cf8091019204d40b088b31ba504d6082839f001e00e4098801903b604ac04880c9019a0b9407687532066483c47582551ba6458c3b98377029902460ed839f01660b9407687530032221c81988eb012209540fe92630a5a1e9409a874901ae11fc50f8a47071228cc09d887e826304140078039073e006430d8b9903d604bc10e88b1208a2d945848411165904be0e992ce80730414007839f05ca03b43a980190072076c0f192c3025609e413780cd0192093412387450e8623ac75d916306f605340338465069e0f1c64d403980720414007839f025e07740bf8019258604c43d2874504d61e945cc82e501da1d4c814837906f6163c02e926f2356178422781fd095904c600c8b990cfe1ccc19e8428825f0414007839f05ca03b43a98019258607ac0e7826f0586478201cc105001e0e7c17280ed0ea600640ac861b036a06b4156824704dd003e082866f0cda0a340f081e903ce0e7c2ad8063003200e4249825500c60b940768753003240cc098812f0a56003c0cd84ad85860ab201cc4ad0f1a00e22adc105073e0a340f4825104dd124e5b28b090bee2d22095c493025503f68198f8d1aaa0c7c08c80fc86b7156c1ad835c8ab70d541b083631dd913c60bf827889a73b7c85d834d215d12b68668edf02d241ea1a7cefd284e0d3c77844a9a8fa3bea249cb65169217bc5b0442986f60de61bc814c843b2e6476f90bb1e7e433410e907b105605a4853839116910876819821d16ca2c24208cb4907322d821f9c999157908765c48c4b18022cb408c821c8733134c34f4397a19a42ec1b28ede871346846008c1d0bfa3152069c05d01a50de61bc83c7079e32821bcceff22220d9c884431f813a0112160cbcd18ce061448e4039961200e45a4429d982e2ddc6078bb904be300214dce81075e3ada10ec21d008900e65b285f70071087675f83931e523cc40b48e76841b2bd44748cc4838f305c5dc8c0103922b320c7cbf3038e2bd20c6c89d008905be6468b93181230945eb8c410e9a148a0acc1e303d2186a0a6cc8d17ae32246388709188104ae5b28b2d16922c4c164892881fb2af403e8b70813b0ebc81e403996ca2cb458f8b1316c60b2468140198072027400c861303b6137c38581e70f4625ec32285e919a6053439c80ab00db431c7ee80e31dc100e604e80190c2601b49da878909be041417284ff0f0e078c2ad839f01da1c2c1c5819d074a0e9c1c2808d015209dc10e9317047a03341898491031a00e475d8fad223a419c49b8f4e815336144b28920811b022c91b406d813a1e1c0f1810504f2027400c878909be0b9427f878703c6156c1cf82c10c26076c38583a5074e483c1c2838303720a8c04686c112760c3c204823d03b200e40368b5d2186119c5b1408d8c8618746e9406d8c260b040dc819305520a743c481db09be477c2ad9033266e063a00cc09d03b6287c04e8105120205bc214801900da291c9da85e50f0e1e4c0468c4b18d2318c27883f2811b44dc40d9143153613c46738a2c80db13f42d84019813a0414560890102de10a450f89ed148e1aac160808d294612a4095831f035639a400c806d0e8a1d0c05487ab06f20d0c53340a9813a0b04480810502de1aac04694a3095204ac18f8ac10852287c52389ed035639a400c806d01da08343a18745027603f41be80a907320e3c766806718e102a67e68fb701c23a52036c9012946) (ReplayFast.packedGroup 6 0x4c341338564843b108c1e88a490f762a32106c01d019204c4211827b1046216409a814d09ca11a20a6c3d1150504d627f82e50ea603b447941318192140438887a4819300743c486e3059200743c4813109ca263c54881e709ca0b244c7847521be28344b9801b05da0614263849f09361284a14881b0f760ce43fd885d149a07b406486c7281e0ebc1d69264819313fc6e988910cbe030c064884c82631e2416481e721be01bc272897300360f34a14945508fa069200ec7110a021e8c0f3801d0262181c9da84e5059204d45078a890566132400d4135826a13244228a02826b0b244d4413182620b24272898f05ee2a7a098c1e721be1c4427282c905de206c8a191eb029903f6098879b01fa04d43c3870b0d6e05640e581a9151d072e38586b703c6069c3c382e5261602a613b80a8834f184c1cf808d074902a6309870b01da02a209ac0fd0f0e50f43c482c914162a744b584e50c5a0f4441091f7114625b40ac40fd8dc603f40e585010f4a04d410684cd0db6069c524810b15190836076875309fe15043768207099a0b240d3895709ca0432096cddb0259069e36a91d0826b1b6c54f8a4d226e208c42c813517822a4209ac4ff0ea603b43768541040e50a417940fd8dc6072c07e86e3043a0b2412384cd21be474440e8823229621640d38223026a138c50292ff1519069e26684e50cd2069c1064247a1be2a7c54882ef23e62f0210ec4ff0ea60b2407686ed0a82437c1039429043a03b43a984ff0a821bb410386410447255c23592ff14050876a1490df059223d4543420d88c211cca568c8083b31504242839f074a0c4c0ec83851f8a06641d383070c85081e8e4854d08fe251c20792dc83fb0f34a1341cb83ce1b8c3c680fd8396139416490df154603f454741cb8592437c55184cd09ca480c229846b034a2a120e3c0c30129069627f875301da47241c283c1014a1b9a098c1a50261071626f861312f506960e281a50a021e8c492879a838b079c0d2c1a5038a1e6c28084df12f6283c55085e512d620841e8862d22f507163c98aa4834b06940e284e7287a218454e41c5857e1aac3cd82570bca0b246778845141106963c98845141504c60d281c5154e2a9426681c7152612bc08588770262293a0e3caa7099a1894527870d104621640f382f3154106460c88fc4838b191c8f541a7891616fa0d2c2c921be1e6c0d28a0d1416283c266863525d611cc230846b13fe28142a68a02834b0b244228aa7099a4c1421c84e524061a142f2845308e650e470f8a6e831f1adc9b287a28313289412d8a26830f133451c416f89ca05b61e8883e82c31b3c3f1415989922a120a6c6c5154d04fe37493cc826b437ca149202826310b4436410b89c60b1c15a80fd899a257207cc6ff0df206f40a8409185aa4b22041c6d90a524622038c1691ed5003e0078a58805f0c3c0179200801f28cc00c800f153100be1c183a527461c52007c00f005e02440388a9504f6206c40e88092296342c1588849073e02cc27f82e50ea6078c0ed80ed143e27b454084db1182291c06480c31186213449581b5035a06cc95282ad0106091c8194071805e003c07c81dd152a281c13d881d2296342c41088a30fea200c3fb82b1071617c4445875f152e27b44918a810d0a1a2c34a8119040e06940d18097006206240c38d8d00e2299c3e385a90f524fec0b640f9952a281c4428a1e812300bc07c81e303ba0ac483182ef1036451c0858091110a03f429e410b96e21fcc55e40fd8562418c177881d2296342c40d914725fe4ff44428499158a2f8c5fa80f7016616bc09a40f981f200bc4f440f981f2076c83180f903b60ac4177881b228e287c3f989d481f300bc00c80fd01f21e9207ec2b1050a0b2c55e8af507e609ec2f88d4c81f300bc15882ef103a452c68580fd05620bbc40e914b1a16200c3fb800f01f22af455883f315da17c467f82070d0a025c6c6932307a62b7207cc2b105de20748a58d0b1036451c07c8ba109e603dc05988e90b5e2e9207cc2b10e9a0bbc40e80eb0216452c68588030fee206c8a3838b0d3e160c2f88499016621c407c8187027e2d4c2d78130827f081c0d280310046154a07ec2b105de206c8a38af5197613cc07b80b30b5e0832048c2b1031d00be00c81e703c203f40178c0118322dd40488bb8805f296407e81e103ce006406c802f16e202445d7402f8032079c06c80fd03c200bc66c8bf701232374486402f805e03f40f489ed0032079c06c81e1001e0464486881b103a450c3fd87f72296342c44182c9030a068c2f2830923d60e948ef81e103d233048eb831b070a070c3ea82dd102500be0178ad701fa31a40f38b8903c216cc5e6402f81fa07840f481e7005e2c24589881716cd00be00c81e701b203f40f0890d1036450c0178cd923d62fda017c0fd03c200640f380d9121a206c8a1809101fa078400c81e701b2243440d9143005e07248f58af8822b04fc0e2857102d900be07e940903c200640f380d9121a207440d9143001e0e2c4b88bf9158a33ac9978579005e17944da9143265e07840f489b1039500be8a588030fee21c4103802f0ebe06240c3803104461f3c03840fd801e07a407e8b1f022a03f40f08019038d03f60f480fd13d904c64748b5c81fb003c0f481e7022a03f45c481190cda26d43c6866f04f2))) (q (q (ReplayFast.packedGroup 6 0x9362de90d90b16075a123c5e50a021e843a88453090a1d0421b832d0456072e0e5827b1046216427282a114c508ae1e6891a839724fc48f8c468267035c9028133045d05d623081ca80bf245c61e894f059a33ba009c1ff0152078400940158a6e3e8a009c79b0a02004c21081ff015207743d287a300be137c15f82e1073e04bc00a86b7276a155c407863b0cea075c13b82a3277500561cf812f09fe0afc17080ed04564b1415685f902ea073c30680fb002a09da115c4df054607dc44781d7070618f44008236844311540a6850a82fb27cc4f7881913bd004e0ff80a903c225a43cd85010f46004c15f81ff01520b841cf81db02fa1adc9da85570c7619d46e980d703ba09dc83787ac82fb004c0ff80a90a0212440be817583b60e7c27f84df057e0b84a318db10d6a1a940ba84ed046e035c6e992050b2a075c15181dd04ee4dfa0bec39f04460afc27f82e10ece18342ff817d045618f4952801501ae0882115c2bf0ece18342ff817d073e088c27f82e101da056c2e48dfd04421a8c06b4221a5c60d0c532417d873e088c27f82e102fa4a941bd417d873e088c27f82e101da056c11081f702f9088e02e809a844307749568e0882fb4814117822b0aca05f41bd401383fe02a4280806f00261e8a106c3df2765049e1c58126840f0bfc55041d98c6a18b457e41cb88d629fa0d3c4cd13b506962668a90828739ac2e0413588d6244a044c07d011104c62648a8282273fe443a885681fb132450d40bd934a289a054c01d236501ee1e88a20803b01ec00e8a1480f701ec00e8a288137146c8b18dd280f703f400e879b0a0201ec0f3809b0f4a1c2c35b82e509fe026c03d81e70a021e6c05e87a50e161ad40f192ad01da316424881a7015224544dd857b073e4c5c11140a98a020b943d280a90f3502f60e587a4813701ec0f3879b0f0e1b6c0f1809b022602f2096c13b025902f652f84cd0179044e27f875301da15043768206813724fc03d81e703c61b6c04d80bd94b628f452b89e30c5a0bcc16780bd027621d43fd88090259026e04d846b14a9026e3cd807b03ce139449f850710f6228c52d83d10a82188404d85e50605026e2a0862103c607644f18a510b52196203dc79b0a02091c03d930b278a04c408987a5276a179404d411389fe230c98581f305ca1d4c0768113057e137c010820d073d04c63cd81310f12093203dc2470f3614040a1807b0f4a4ed409a85e5278a026e52d83d10c5a0c0a03dc247028624fc27f82e514b627f44818a5d14aa28f41e8862d05e60b3c34b887510f621e43fd88a30fa623f432c807900f616941cf80b30135050e44382470f361e24325824d034a4f1452f89fd14ae297451e84e5099a0aec98486d3017a21d443b8879101221748a587d30f6a1f9411f87df0ec63cbc073871f0096050c2fa802b22c9069626d84ff05ca1d4c07691c9034a0e141c182210782004400680a506362134a5e86050d4e158422192a50c6e1662126ca5f13fa29744d58a54848f1e1c3c6811394be296c08989fc84473aec4f1421d953a29240e2c0bd0da610c20c4c2690dde269a0b7c3cd14a1058622f816081fb00740d78a610a0203f40b7818914ba295426482d7135105be26f8a6105ae1e4ca518a5b0bca33ba07ec1af14c20b5c52f84cd02de297407e862b14b503f652e8475099a298416b81e713fa03f40b08a5681fb0aec26681c514aa47ac46c88df2296216418080fd0d0a4e6452841c589ce210a0b7c4cd02de295c230859714c105be0d78a61038a1534528847302dd07165308a5508d605be266859681fb13941e68470804313049b5401d803a284407e8021003a0bdc51a40fd82de0084164801d09ca1e2407e418f86360f020b7c021003a06bc164816f0c0e28ec23a91eb0c6a237c4c688590992142c51783cd224e28aa0b7c4e5059203f64c78a388043008407e801d0f0e28da07ec021003a03f451c84cd056a05bc51a40fd803a1e3451b4021835e007407e8a371476008451891eb11be1e4c42c8bc11469008600e8a3b059200845178635134103f651d84e714720ad4425402189fa1d4407691c90706137c2a7893c803b007407e879b08ea00840c781c51436132410e85c51439087698581cb142627dc16384e5132d0716010818f0f12288409a8a1d07a2522a0c7c0210e2214045138189143613244df82b313ee079c0e24189857e063a010ca250312133415a8021143a138c984810b108621dc5098a1b2296071c26d88f90bca4efc4264021944a0ad4266930b0042284a106c0c3251904c607c8dd30c6e197c0a886a7239903f63cd801d144603f450e84e308c204c43c68a210f0e28940858669142621dc36d914b055627da098c0fd143a118451381311442250c8f48bc082631e4ca528a2481fb189407e87870f1a28942828a21099a1b5207ec62509fa03b451380fd144204c450d84c9106d04c628084db0a9a25241ef8001065a4ed43d040fd89ce284c1638793144a141426682b5021a2074229846b08e6452c50d80c98b7e285a051c0950146024c97d401d81fa1e6c098820d08ea032400e86130e164ed4342842304f6053440e83a509920c2c1829287117d007615f801d09be032427f82e50ea603b413d881f0fa608740f9904311860e7c70280b30186131407283eb012e0e9c2db86b7045e) (ReplayFast.packedGroup 6 0x7b601084cd08c2138c2838881104a21d48a181e103da2984123948683db4f848f58a1482c329743828aa4804305843c4802113b623a452f402182c21e240f080210f1a2a8a010c1610f120aac543894514be1e6c17281ff144a0b2418e8973290e127c25083cd103a51541d182c3141a4fd40f68021240105860b082d102c2138c1588793154e4e8431a81e114490b463c98a5e82c307840b042ab89c618e42648691061a0ff20b0c16114be2a8c39f8aa684a723a452e41618f36181c271816114c22a941588247290e006c41184c910b22a24893839082c31084160816103ce0aaa0b0c2d702c2094c4228a5c84a7132416b84610f361cfc944825314aa236c46f859b10be216416892970652279c0b7416188c2138c28381611102182452e42ab855627f2160c2c114290c7e27f89b90f4907660ec831f158d0f0e48c8bd3059e308a18ec2c906390f063bf844a8773521c8ad9334874750a444b942c87234a5c39f83cd14dd0bf60548a2728820bf21b9ca5b13121e7c316849d06e503ee01680fa838b119c0e2438989b621321bcc4eb07890dce27983b886df105c40a435b88a60d6a1a1c00511d50c1e1658306824707fc05440b189921ee203bc163016101d62aa8122800701dc0018074866f169c570431f83b21f4213fc5f704fd08261048e4c863b138c22f9202861317c4658430785b20b545e94303a28e450c3b842c1858202a214eca2714de2a9c266829c8603324417f8bd885f74c4454942e3893e128429142c1943a1cfc51142ab94161cfc50742a187a2275a14ec2d500fa0f34339428193fa0a0451442958222280a144c4e5105d0a1632c92090e3d0a06991949913c509c651a92d7147509be52d826ba622272a11ac723046a374a12dc6d31131095e53c931d1415093e0f786d0849b18a432b424785920b345134237a3d6250a115c497119507d631481488043130c01041cf92ce2e720bac56705dd055e3468a5482a713fc144414582aa24b2099c7d70b7d04be1c185c081ff0b1c3204013802646ca07dc04b02ca377c0a240158012005206bc2e3046e073c6fe40b58a5214ac1e1401383fe02a40ed801303fe017e0f080a880271e6c0ff80a90026017c35882e101da140405a80d70ea61e1c9618745039e4b4420d946524aa475a06bc013016a1d0c06b85010f41035e0ff80a905c2017c00986b1048e02d413480fb0e2a028c06b81dd07da1c4415f93b50aae17fc3968da92856056c07f81dd275a00940ab8ebb03ea0f340228efb221a3d248878555005214ea07fc47308c2093c64340fb8e8a004a05ac1ff0152004c02f81dd048e1ac417080fb01ae02d43c3839f025e03fc099942b1ba6475431e865d02a104ce35886eb0dca1dfc0a881d71b5239ba07fc7870d621d0407f8cf7081608b207fc3a51b5204ca05ac1ff0152017c00986b101f6077412382e10a0202d40a980ff049a1c5486c938d137a1e820a9c7a102ea4ed205ac1ff01520b8402f80130d62091c07d80d703ba122c05a80ff24960934116938d08160e9207dc15306360294a5e40b58a021e840ff80a905c2017c00986b1048e035c24581dd09b6140415f93b50aae17fc07d9453016a36a415181f70816056c12b822b235e163c0eb4257a066055c431422b845607d212ac30f06e5035e26d831b014a035c259841c849f30fc6408111172107d60fa8b3882a707cc0e3815310c5091e23f820d02f9017e3cd81ff0152078402f41fd869a43e20facb230c4e2d0a0efc4ab25f1072e39d822c82fb0b849d6828081ff0a8c14a943f1ccd02d63d086ab12f641bc116405f802607fc054850100be02d427f86cb03a626e205ac26903e6076c3d082bf09be25ec0ee80fa80bf07fc05481db0026140402f878701fe02d432e819a816b07fc05493ad00be0e7c0ee812f01fe004c3c3875303b60b840768501016a1d1496181cf264e4954968837d00860a040e540b580261e1c1cf81ff01520b8405a80d720de4814116857b0d5e46240eb40b58f0e02d49938133a06605f207fc1ff0152017c1cf80130f0e076c0ee83a5025e4eb467b808d0266035c11181df01fe1d0c47341df99ee455c11681cba8fe0f540be413385c24b7c05a8281063a08da07fc37b06ee1d1439b922a80bf07fc05481db00260b8428087a1057e137c4bd860d03ba04cc02f87430b9a093415180fa80bf07fc05485010f42137c4bd81df02660b8400981db03ba03fc2f2805f039607d408084b507464c1c006833703f907d606b8335260e08aa0bac6ab057e03ec3a482a303ee4e0c387859503ad04ce0ff80a903ba14043d084df12f617fc15f81db002604cc3a185c103ee03ea099c50103fe02a4170801303b61e8426f897b03ba077c07f860d0bca1aac15f837b06fa469c25f8cf703ae0a8c7378133020213840ba83d5049e09ec411885904420a8453f40ff89be1aac15f87510e8a1d0424780fb03ee07d41f580ff020212d41d18cf7114d03fe07680ff26fa0cb41bb41df83fe02a40ee85010f42137c4bd860d0bfe1d4400982e101da13f496f931502b6091c3a28743275e179402f81cb03fa10fc19684a900ce093c13d81df1045093e49f8b2f29422cca123c5010f42137c4bd85ff0c1a004c96f815b06d207fc05482e1262a13f40ee86ab057e076c07680fb054609343a4843b048d)) (q (ReplayFast.packedGroup 6 0x272c054c635130501ee024801113b9012602480c300f6133405484e900222854143881b10460c0ca0e407b818601243cd801101ce289403d8a1d01d21e4c0e88a15142e0f3417e40e98092030c0548011144226944708825050e285203dc02100f61fb2073c0fd05b202a42748a1b13222852061c09900930bfc06180210f3601242668759024600440738a3b15260a744d182b908fa04ca073c1230092133400880e7016e2a22073c2d5002204d460a40c380921334008879f1541012617f8011009229840f3818b141d01260088aa701861e6c5508049154a4f7c9bc8a0e809300440248aa08187004416a80652872244a04cc011144d019600884c91511004600881e100c901e6067844a8023004c0088a3500f2026400881870b2502660088a3500f20f443c38011084628da03cc0111451019600880a8809311d4089401180221e34024405f93a628740c58a0480931e6c0088065236601e49d6839f0166026426680b700922a0c11a80e7151a1184257810b10ee21e4524914b0fa608f447c80e50636179447d4049813213343cd8079275a46cc03282b10092030c07384e507a20bcc0bb88810bca20944b0805e81cf1e6c008847f07be0b8a02fc05f1489030e03281a90131012603c80110f0e01940ed8048813346cc03c839f016600443cd878700ca07fc54f83d10132136c11a827b104621645e0850b1522114c252409b83ba27ca04cd429150e0bcc23580a10c9101e68d9806505621e6c0088079099a02dc04c801b0136030c546409b80221e6c8d98065056201e426680b70132006c272809b02da287200dc4ff01da1d4c00d409b80ca01e426682b1016e02648d9879b09c611840858131142601ec0bb85e500bd026650d814d107101e608d91b309fe03b4032879b00221d4ca2d8a9f04020bcc548801b285101960088a5b00ca1e1c52f88190135019607489cb09fe03b452d879b00221d4c50a811b128a250452f80b714aa262427282f302ee21dc2f285ed0bce452c3b086850d16019452b801b8dda006c2a0406588c210843cd82f310f21f4c43a88090c5a240c00881ff073e02cc02f8abb147a36340f78227059e1b7411d8a5101ce0394435814104a6019404c80790f5d017e02f839e82371e1c00840e994b600442748373142a1e1c52f89892966026e0ed89fc809350a402480b715061a7c50140498b262a7a00dd1c908fe0e0c96e858f24dd0046008801b0f122a7400880e90092006c08d83d10f3609ec4118859115e142c54784530135046e07480490562006c0f684e504f6208c42c89d9151e042428684fb07a2292c059850b0e02114c94040e9803600440748789153903a600d81590b26012652e801b802246cc00d879b0f12012407482f702362a3404d847d079a29a208dc2b112e62a342b9899481d300448d9801b00921e6c3c4820105ee091c4ca8a490e3a09ea04dc4ff01da1d4c1ef91c90d660e0c1c28443031e374c96e94a90b1e057a024c0110f12262400891b30036026c23a878905ca13fc2858a5b14ae21d443d8879233e228c3da828513c603b43cd84ff0ea647241bf878914b603a4272876f0091026e23a879b0f12137417284ff0842138c52d8989252e21d443d887910ba228c3e987b5050a278c04d8a3d04b60de41878a5081371e244c48a5b277e026c02480e98c5a077450a40498f360f5c32c8a510b36279a00dd1b3002207fc3cd81530f120124211814d056211d405086910036128c47f86cd10b501263c48a5b07a20aac23a81270a1629544fe887710f21a4415b886710060c2c3e987b504160ffc07280e90e42046c1af8d1700921f120a9c7890c261c2c0ed91330d82190c6e9861d0749006e26482b10c72480c43b828310064ffa008c79b0a02004405b801b14ba08e48d9831d02a64eb41cf843d08822a14171c0ed09f61d4c8e4818f29520b8c8d6431d816e2a1407684fb14ba13343cd87530ae647241c2818f1446292c27286c902621a1422994a885c7025c34285208473004400d8a5d151e06a626681a880370044266847512aa4cd2008caa30a020e440088a5f128a006c1718a87144a0c1416482388037297c18e8a9123662514985801a802314043cd8a5f063a2a448d980ed09f625143a991c900220e140c782e3072307843d242e38f362894164897307a20e943058a9e802346cc0768a5f063a2a4427d89450f361d4c28084db07be15cc8e483830036054c0be8443073e0044006843d26c60e2200dca0d144a293427282c905c6006a18eca5f0042108c1e8831c86f31a1c79781c50d0a025c25b42858b4e0a1218eca9f0d7a2a72186cfab1eca10ac7cb42c38c42224a155c0a114a90a264fe8a290232278a120d201061e122c1c182412951087606183d1040211842858875228625e450a4201a8b62f04061c4610042138c51080c3153e296c098c2c90219030e1448021003a288423084e30f36296c15882c9290e480c40d881d103e208c24f849b094204c442e87d310b21e1c457821d079a4efc534830f055628249fa839f0166030c0728389040217941cd42ab8c260e92144c01d0042296c27182b11542212c510425388ba0de44238288848f0e7c33a805fa77e030c1c440218042017a0f6c25313b100860f6878d0042133423084e30a0e220441286bd14ba521c16481e11445) (q (ReplayFast.packedGroup 6 0x5b60088b6682c300444f6415f80222d220acc01116c505560088bdc82a7004450f414d80222fca0a0c011179904d60088bf48267004454a413180222bda093c0111919048e0088c688237004465341138022335a086c01117f1042e0088bd681ff174c33240fda026525c80d40eda1e60cd480c40798e0201e2074c6fd2069039e7f18fbb01c23a6a061c7550eae056a05bc4eb07ba115c195842e815300442da83d8814f482432a4099a82a298a03dc07b19f6434203dc68510fa33ec869406f80de01ec78883611e0501ee1b38363222901be785912106ca4432032c0a706b601941ae835921d501961b2944e809313ec1e0402189a24bfa00ec5f10bde2e0a009c63501850046009801d03c2008451a8a29004200740ed89f90022044451d40218092008400e81e108e611ac03282b9099a114c037807b013229a441b8a508133139c15c84cd0f3616fc46888d310b2209428493e1131101ee266879b002229bc55085310b7d01be03284cd01322a0c41b8a5480cb1e6c230847508d611cc5488aa3150e29b41878241065e523a024c021009201bc03280a908c200743cd81e10562137c273845300f64c949d086a9103618842399143032e039c1ef9399084a29a449e885481530124010846101510196010867d08c20192037c049004200743cd806f00f602a40f086a900ca0ac423993e11036046c05b930b2732273205bc01d03b628140888a8c80cb019452b40a980f61e6c33e82cd08ea11cc9f08a8f14d6206c0e8914325ae2a7203dc01d03b607844ab807b08d60a5203dc3ef0a020194206406f88c20082032c06f08d611cc0748a54809300840089439035e118423a847315262a940ea8a6e804301248db80650042139c00e894500f613344a093a10c52078454f407b809201948db8021016e139c16980fd003a0b8431380ed262a02cc12789450f360044283870502c221dc0548a5f2296136c1ef847f00f61d8207ec9db021a272a076ca91021a295a05bc4e7149a28f4166810c8043139c3a7879b003a02dc250802105a607bc31380e701da0b840be931501661b4407e82b127c24e8443f881b0c4204e49d4833881fb24fc52e83df06361aa423f94a681db00740ed89c3139604440f089d681cf00740ed8a57140a04442654021816e13243cd8a3d14860b349f0881b1046450c42c92d70a1629241e68021147e074452240b7803a139c2838881104a4f8451e82d325d618a4058c1e114b501960088a6100ca004455382b9099a012407f8a4e80cb01240088a4f09ca298400e879b03b6004450782b712c20b1c901882300ca216428580ed07a22a4c0108aa0809302c405b8049236e4c2c0d3810a8093012405880b7034a039c52b40b1803a076c05b84e700920784058930b140a295c54682b7126102c600e811303c202c405b80fd05624f8440d882310b2142c150811b8d52450ca3086c7239a00743cd84e7274218840cb81db05b614340ee80b307523dcc0aa815b0aae183435682930e863c4a089c04901621e6c00e81db016e139c8d9930b140a295c54782b7059a4e844b98629079a2a345328607224d03f652d89cb131214ca024c0b10f3600740ed80b709ce008402481dd075203f415893e12742208c42c850b178228244f78119076a3db43a28f7481fb1e6c4c4828080930084273804905621cfc9d086291539012652d8a5d13120122058c0b1016e139c8d9930b14ae0b3407e410b81ce272a07eca7f130e295a058c021003a076c05b84e7044221d44409143104a4f8452a898913fa296c15b92d70506077414480b0816f1e6c00e8011016e026455384db099a0ae407e8a9309ca1ecc2838aa510ee21e48a587d303ba1d844fa868527324c7c3f78a6e81fb133400884af1102209413d8a60819307744fa40b7802202dc5308011003a1e6c0ed8a0f056e0324549930b13ba1004076c01107a20f3455081d114dd0326008802112be2a8205bc01114c20194008801d03c2164c550409980222a2405b8aa680f71a1421240498eee142a00ec011035e01ec024801d0132139c07682b1059a4f8440e88232296216431c8a1b01fa2894266810d08a611cc06440fd80f6012400e809901da4f84273882310b218e450d80111036450c11b82cd056206bc3c982c1144607444b983cd142d03b603d8a14813301ec04c40e785621c12061c629179d02a6440882527c2295405b8a5e80f7039c03d84e70092007405480c3037e00440d7802109ce03b4229847508e647ac46c914b14ba294416882b9099a16fa076c5070a1625040b781d114ad039e00881af00f6139c024801d01ce47ac06188df11c2216441293e11312295c284850b293a25042398a5d01d3075452840c389ce47ac46f88e110b2209406140e78092004410e40c38c724f8452a407b8092007406182b9016e133400881af01d201ec07382c907721d74552881d09ca2a4c23f914b026216fc28140e980222a22061c011035e012400e80ed018601ec07382c905621d7440d8823233e21645498aa709fa1d448e484e506fe0e0c0748aa10f2607445528a6f079a25ca074c3df059200440d783d10c5a25cc28583bf154a114c194890f088d039e0088a6080f7004403d40c380ca0044024801d1512298416484e5132101ee1008a60809301244e280490246271c03d84e70092) (ReplayFast.packedGroup 6 0x3be11a810b06c20d2477a407b83ce078c06581270ba2064426b838b0206076c03d91df074a0e9c49d831909760e0c077878b101e23bc28b864504f201b41e8832524b6193c1cb40ef833a0f1407782770f3a174428b826100f20cd411a818d021604c41a583611de504c61af8e8f126e3c32085c36506c607f2077c35d0ba21e7428b80ef021620d43c2410b88864a52077c4b1046a0ea41b290ac80f7079c0f180cb024e17441c5810303b606742f281b50c260f1403d82a5242a02bc07793710812102c1178279021501ee0f3861303c6032c093800103b6040c1e286030c221744098807b04ee1e7427c814d073a101c1968405045a0f8203dc1f304f219ec3ce82150a2e01ea098c1e70c26078c0658127000206d40d682ad02620b7c3ce4131836a079c30981e30196049c00081ad055a076c08183c50ba204c4173835709f20c6c1ce832d23920f8c030c0d500c2241a093c487061e049c38a41318c26032c08181e703c6076c1e285d102620e740a6c51700c904c606581db020606d40d681e70c26000415682e709f2078c2e882770c06184426b880728f618c41a284c5080601ee03d89f081df180c308838b03ce078c0ce82a5053e03bc261921524020a3c18d8907026209dc085413180ba099449392948217350c6948deb0b463652079c2b5054d032e00c81e703b6053406586210f4a042c0798236821700641cf819b2586374c395833d06f6042c11a84b106c60022079c0cb0c4200640f387a50262076c0798189047218b403e88e5043908e63168a48831306240a0423785a218b411c40cb829a00640f380cb046e42f49618104826305349c2800f0032079c0f181db122a0c7c4dc81ad23be04c211bc0cb029a079c0828019073e4b0c6e9833d1f1e0ebc85840cb8032079c3d2814d03c6076c3c080cb0209062616782d1053a0ad40d040cb801e06241cf80b3019606ba11ac34f046a509a085c0190516042a11ac36706a243d20a6c01903ce1e82098c019046a053400c813105720c720a6c011056a0ba440d881d228e452c0a6823705a105360a685130392055211ac23503a908de11c8709048d08d610e8237046a0504129823a87af114c2468483064a16b403380bb1c2625d21e9ca5b13ae28840e48a9e87a32c5431a8b6c879b3fc43c7917c878f0a2c1e2cb27161e2d040e48aac86e7266c1b9422182ce3b02009c221002631ba1bfcb1506fe2daa17fcaab161a0bfc599426185be08544968260878308bc0f98276877f09dc48a8278877305ac85643a9869a46921aec291240d0d5e1ae891b06ae16ea17bce69045e158c17b43a386e2416a1c8d2bb0f09090e12183428113272c50a89e312060224529437f8392474446e8afc86f318a43168be0854f256c153437396d62da4a0a8b5486bf39fc1a68f4486bb246c1ae835906823bd21aeceed069a4392129c089044d0886009862d17a5049e4be91d906f9042e1298221024e072408542b985721edc167435b94b62a7454682c18e220d6c1ae801904721de4160435d86b62a744eb82cb28e6451c3ee881b11be4b54550878b06b9028651a80a115050d761538a9e86b7040c099431d80320b02178c2cd26710bb640d83df08f633ca158c3cf2786235489c428b8206069a0dfcb5708da2cfa07bc0b71386040c0df40b793fa02dc07b8a0f05161134504428b941603dc5079361140a0b2c0df828b08f61e5c5019415141903de15880f714090ac60df91550f16437a07bc1bf14160b2c3c58a0d282a0a9c501881b228e13cc8ff80f7126627ea05bc1bf016e1e3c50740b7816e27e427a82b1059606fc4749487021214349d08a051036207c4fd80b30c42450c3da8ceb0d8e20a450185c3141a1e5c3ca8a0914162184237869113ee4cb49ea89de816f02dc50484f5037e1e5486f8861021227dc4fd82db04d207cc7899240816f0a2c4fe81bf090612342448a0513fe280c05d80b728e50a2e1458a0313fa0b2c0df82f121be45541768a05103613dc1ef8cf30f22283a178c797037d0a2e4fe82cb037e0a2c50594150f2e2832145c799037d02de8f680b68307060c14582f0861314a49c942e59d4a401c0718fb8839f073c17285f306110b964d68caa85a728042f88a7a837b28244d78a76825b0dec97d808681970b4c13d881b0ff6202414a8153025a0582062c0190f4a0a340f3878d05ca13f408080cb018a0c7437e86f70d8e006415b816f035e061c15a9065037a0e240bb431d80320784185c2b7037e054c12f81ae85fb0adc0c3813307d216e217bc03f064d0bce0088438829b1fcc0a6414585b61c0c0a240118022418a007c011001d0066008801885c700445cc42d980224f62169c0111c010b460088ac4859f00445fb42c18022334215cc01119490ade0088a988557004465142a180220f6214ec011177d0a560088a4685130044617428780222e92142c01115150a0e0088c9a8503004462e425b8022332a129c01115b9093e00889d4848f0044573423b80222b5a11cc01115e908de0088980846b004463342278022312a110c011188108760088c6284170044632420180222e220f7c011175507b60088b5c83ab004459641d180222d920dfc011140d06be0088a588353004454d41a78022299a0d2c0111245061e0088a7482fb0044519417780222a020b7c011152d))))) (q (q (q (ReplayFast.packedGroup 6 0x3ce494c8f46824b0ed482b411f82ca0ed48454107808e011493b81070b9645f408f8165210e0eec849411f80d21efc8de9213023a15540ff84f10d8242fa040c035008e076c0f181e70196040c03d809d001600dc19f838b033a00ec040810780de066a040c4d70062067419f838b01020ed484e4081876a01467aa906d02ca009a01ac1db03c6079c065810300f60274005803707160674040803500a200ec77e8e7f126a0ed42a88f0f0a3a3c32028c0bf00a2041c0a6405180a23bf201ac0cb03b6078c0f3810300f6027400580bf006a01bc01d8051a2fa3bc41dd8f00806b076c0f181e70196040c03d809d001600dc04080bf0716067408f814d1a2239fc7678d0f206601ac019805104f209dc0398233006a1f1c78791530afa08ba08fc1db03c6079c065810300f6027400580bf0076041e8be8192817f184411b403b83ce078c01d408183c6079c0228ebd053600ee2c4828f0b9618441d2403789ae0e2c0ce859b004600ac8198d9100de09e413b81ff010222ac14d83b51d823fc401ac1f30c8a40a42c782df052d00ae1c5802b008a0a6c1da8ec100633fc4814851d0b1e19dc1d3402b8a9624d473c802b2426047c01b81ff015639d2015c57700a21f848a9814700fa2702011c33f0716067402380230056152c05f402b867e0e2c0ce80450972009c7958f2906220c4c01583af1e5900ae0ce838b004e349426b803100560ed47908f35011e0eac814858f1222056a018c39525321f0479a88510a3a0a843298f32804f011c035802912124afa011c59b00de05ac0b48f2900d600a403987c9109e0ebc1508131076a194c01d903680170e2c0ce85d1024e145c0db802313ca40cc75d827904ee07fc11980710016009c0b581691e5201ac01480730f9620b490680e301c240b47df808d1fe5009e0408eb11cee01ac0838073004e00d40188eb51d264b8c9de924c820f15dc02887c70f92454c427814b054201f419b408182ce39e403580332416488a005c00b1cfe3af4035803300e61f343f48125076a1544787803b8a3a14e2005c00b01c60ed47e3906d277a103a005c047020e05940168f3b00d601cc3e387cd00161fa4040803b01c6420c91b8fce80e301c47478f8502ca3dda038c0711d06059c740407182d601c2011c1b70ba2008c11cc0391d1a0d947d6403986c60d847474023836e17441c5819d031240cc75d827904ee0d8c1b0803903fe08cc73f8ecf004601ac0198051001a01cc8da840f0f8e15bc7879153045f07040a541b78ba20e2c0ce804500de279403281fd045e152c49a8e7d06ce3d22094c129036e1ff2117c38b033a3d2c49a85430aa215549719111222a00343099419236907f67458fa506ce3e8a0dbc1290b4a01f458b41ad9f063e947b28fab0a9606da0c6c373165d06261e787fd1565049e1c5819d0a2e17440c4818d13ca049c0858234831b01bc0d6818d03fa05941d78f8483fb0ebc7bb418d82d605a40c641ad853605340b383af1d0506262e8818900de04c4311829a826304c4844816520a904c60b58169205d027606584d70716079c0f181db033a355410a8131013a13e4a128517035a17440c4903d07723b5a0c4c5d1031106b611c837a813b355412384d7042a145c2e88d550716067404e8189843a08bc08589e4813b17446aa8253013a0624085816b064a44020c4c1891d1104c60ed81e70196135c10a81e3026209240d684f90ba207f4a128f8d075e01140b590b883fb09840fe897e84c30ebc1d68e90835b076c0f181e7019604c412485170ba235543228253035a0984132c0ef06963c12130c645064a0ebc74842538c8a25fc11a8324835b17446aa809d075e06b2124cd55048d04c66aa8131048f08e4122c51706f508e697087eb046f0c4493542159af2164432185df074d066e93b8f4b1f4a01a40358908826335541c5819d0ba22794093834d0a2e08d2093c23b046e0ebc77e407b8716032c0f381e303b6067409385d100f63554098819b13ca0d5c10a822f047208ee745834b1d1d08e611b8efd1cfe3af41a489351e0a15542048f10846f0d2c02285a31cf908be77a8e7b1d12168c75b421586ae085410e810b06ca0d7c20490551f3624d42aa9102843b011487a8f970b463d0a10ac215069a0d4c7d24215875e01141c683bb2225066e0988d550ba2066c4bf8045042a05ac87a83bb1f4908566aa8ef103fb0eec745419b826235542e8809d033606b40dace91075a3a220d6c16b1f620eb47cd419b826235542e8838b033a064c016816b075e3d1471290ad1c464404035827904ee09141248073057a0ab43e681ad1136252c87f4193875e06261da8ef6826340a46bc859102a102766aa829b0ba2145c04e8131075e3dd40708f608263355482980e11fed02766aa80d1013a3e3203dc1e703c6032c09385d10322135c0ed807b2066364413c8277101e145c287879d077e230c0d6819302a20e9c49d8529097601e4130833500de04c414d8189205e06361d78f6a831305a47bb83af20a904c6098814d02ce3a0c1d78ec8829b3a3c1d78ef4826305940b58f85075e4222037c0452122500c76540239d7603bc01c810700ca0e2c0ce836306c239fc7478ecf00d600cc02880730f8e1f348a9800b0fd2020409289070a3215442aa805d029614e40378eab0382147495880231fdd) (ReplayFast.packedGroup 6 0x8e7848f0106923bda005c33f0986001c3ce83bf00ce3b6476e83610a2e3b6a003c087098615ac9078059091251943c7821b04221d240f282e68007032c08181e703c6076c0ce80030f2a001c0058023004e1e3c015837f165d00ae322802d076a00ac1d783651dee3b046aa81670a7d00b6322806f12fe35540ec8235060e0f5a013c38b0f1e009c2d4802d00ce3bf2016c5a90c8a0cfc1c5802b03b2193c18380530002019c73f8ebd1e1a3b741eb806b006605c4287806500e63c441ce86990f9a3a7c3f488e2805741b47878165069a14fc6aa9100804f191402582ff009a167c0c48045126a3d32011c00b000e032c00187950206079c0f181db0046009c3c7802b00fa2b8c56993a715c900ae5e386c317b5009e5ec807d15bd008e3ca838b033a1e3c246864506f60df46aa830f004e00b44978035004600aa016c06f0c8a0e2c0ce802d076a00d67878051213900b601186510057088476940278c8a135c1c5819d05fe0dfc0258027004600aa013cf0f004e3d52005c0070196000c3ca81e703c6076c005833f0059002e01d859b0206002c01c878f006a010c17f837f009b013455482b1156d0136025818900fa052458c404b83b201f43148b188087012c02140378b9a4e3401b404b876a1d0c4a9404380860114760834d20ad010e0218ef71e020d2478487471dc1010e0b2908b069a424a01ac035078d00ee1e68644806b1e3c19280348073162c4bb85cd006f15741d24035806a00dc0b2908b075e424a01bc03b1ded00d60259056805b032c00187950716040c0f381e303b606743c7848d0b7a191412088c50b821d0c01c80ab006a0c141ba80431aaa1ca439a81fb120e017401680370f8618cc06f82e4805b3a5c7e0802d1f9100d60018735006a000c2de82410196076c0f3878f0c8a23142e081e3017e1d0c01c80ab01861e54081819d0a1e013415182a503f21a0484f805705260cb40dc40579f963a640168fc2809b000c0ed80cb0f1e16f40f38645118a078c2e087430e52090401c80ab000e1a0c25d8807051e3f541d78fd680730af40fb86a1045100d60f181e70196000c24681db0f1e191446285c1000e0e2c0ce80350e6a00e2025c3af008900ee1d78f008073078c0f380cb000612340ed878f0c8a23142e087430ce216f412080070f2a1c44081819d0a1e1ca40fd80390466202c25d8807051e00ec0ae90b300960ebc88d404b80ae0ebc80f403b80763be41d78f02807700ec0168045075e416201dd095075e423201cc645118a17040ce909f00720a3c18993f700c100e6842904f005a3bba01ac6710e221d0c3228035006f3acc0719040806b025c2aa88e3040a1f9c456869d07ee00d485b806d075a42aa01acd55051e0fd477580271e81001e06580030f2a1c4408181e703c6076c0ce8007006a3554147858900160e94403824112560cfc3c784bb0ce21d0c39487351cd602ac7428039007600dc7b7802d1efd00ee7ac802d1eb500e67bd802d1f1100de3d882051ed900d60ed81e303ce032c00180070f2a067401b88070f1e0e949698103007212242468977006a3a2c7448e911d0e0d041924039874a4b4c081837512ee1cd4a548039006b00d401d40399d163a447438e8d06aa0c9201bc1db03ce032c001878f0c8a00dc0da8e8a806f076c0f381e30196000c08180070aba1e3c32288c50f2a067401b8039091a0c3c2de85c10ce21ca432287110076427c0ae823325ce012c7d08f9f1f323d8c21385ac809719140258fb500ae3da2025c5ad075a0c3201dc645024200b40928044805b00b40b2804d00961efc3de82ff237a454c909811d0a3215544a283f90412232201cc645078e1734192858b0cd500de01b8f9706c60e8c7cc4037869a0d441d18fa2806b0cfc1c583a512ee00d41a683471f2500d67b88f811f2e173c7c8400b851e37c41d240078716067400580451d163c6c7d2802d02d6152c3a59213000e1fa41318069067e07f41a98483043a0cd494a8d550359002e26b838b033a002c6aa8215006a06d401c8037075a3ec201bc03702d622da01bc6f1006d00e67cd8f711e3205ac0834035806a0d941a68f9a806b08ec744400b801600e401a85171d1900d61b285171f59002e038838b033a00dc0058e831f0a041c78b400b80e21c440ce8035001500de3888f77015219447bc878f0c8900d61c5819d005a01343df91bd10e60202005ce811ce6175474740038716032c08181e703c6076c0ce807b013a002c05f803500063a0c7408e73006600dc0388e8f0a9621cc2bb874b0fc2001c8a988c9046609dc74240379d16078c01d917d0369000e01a81db03c6079c065810300f60274005833f0716067400180451f0600dc78d4003806a032c0ed81e303ce040c03d809d001602fc19f838b033a000c01d85cb22fa15bc2c3811f024a0594090c6bb1f01047e08f8121024b22d47b8412180520cfc1c5819d0f8604847ca8f9f1f6a0dc46af8fae82430eb40908f811f3a012c02686130f7a06348a99292823f3c641d68f1e800701c404080031e2e3c54026802d0e49000e0838f6b0096000c95f41078052152c439874b0fd2001c94d40819f0a3c747bb8037809a000e3df87c9000500d606581db03c6079c081807b013a002c05f833f0716067401b80350102041c122917d075e0494016811f004e)) (q (ReplayFast.packedGroup 6 0x184194805682bb0aec07b4157a3d606a20a6c075003f000c0f081af0032437c3c6801f02a6209c0d4414b8cc249520a4d01901a643ca0a3ca5502ae48941fd4141a6f22f4209dca89099e29f2034c33f00d104c619f82a0809b16a4026412d879e0132095c477009904a61ac804c824f1194026412588c60132091c34d009904861b3804c823f0d94026411d86c2013208bc5ab009904362d2804c80f313ec03c40ff8e5203fa085cbc5078500e601c827481d313ec07441078f160062079c03928c503be3ca801881cf003437a40df850a040c4e940cb973e32e465a811118a5031e0a981c9049d03163c7878d00eb01d409940bfa5020f7c4a840bd800607aa05cc18b144102de236804c8153161c2a34095818e0252052d253235602740ad83830fb600940cc8fc4813b0f9437d867926960e140674099a012430c0708edc812f0bd400d408985ca020e47880df01c23a5a040c94d01ce037c0718ea680fb3c2475080df1d5d0196032837d009901ee3b3858c80eb001c082407386560132035c103000e0784099406780ce013201dc37b0076013202bc37700ad018621a84a3086501660e68f7280af0d5c026405196a22c4458385b3155d01360288a6f051627340268a690bf62942026c04d14da1e5c0d34051809a29b43c581a6809b2944028804d14de069c27b8103139a015c53584830bae0134537805914d20b3453184d125fe000c4ff4059834e015c3cc8a6a80af069c08189cd09ee013453782cd0eb245849b482ed013101360d3804d147e1e3c53584f900a21c044ac8103139a0b2c04c847b0532251c2074051834e29943bc8056809b01440d3804d0f2229a2028c1a714de014402bc103139901463ac916124d9013614589cd009a02e405b404d851627340ed81c9142d012e1db84bc8087000c002803d035e0a540d4816f05b24412020c2950276054a01ec2b50576080201dc23501de042c1328ef28073136400c403584ae2a8a019d0411fea0384759401f803e050416b8122803f0b34164810c803718340bc4007835e00e4164801b000a0ad401a81ff00061d3400380f70be206148e88439073620cc14282951036207424c849b0942134401987fb10ba452c0e28339243a07c44828074800f000c07b801f000a00e416492ff0032192c18f93bf006a001c001800509a20fa40bb81c701060e2200fc039000a0ad400f849910c206a200fc005003e00e600381528037001c0a98005005a0b242f880070032192c8e8843905fa206c24c84d1228634c40bb81a90036031201ac005005a001c0d785f102a605f41648185025625aa003c02d035e001c08881a8800f001c016c00301ed001e00781af000a17c40ce802d056a13fc1cf80b305c200643258295000e0b1c72686d710362074410849909361344404885d0fee452c4518177243a1a1401a86211ba60e440c186c7034608fc08b81390e4d00d632a86570b360f3c145939904460a1412a81c5091605ba016c005035e0ad41cf80190c960c7c31081db01ee17c41d08187275a08f4007827b0d3e2074268914b02ee487418d80a50d0a52f2003c64b05c60fa49fc88d3104a1c3414a400580320ada001c007005a000c065810303c6076c0028039006a03cc3db8a248073273c4c58a18806b271438489da8013273ca398a72800f00b400180cb0206076c3c58007142a00245294007933a09ec40d9143000e09ec40d9143017a09ec40d91470e0e268a015c2cb005500b606581e703b600b4510810313ae1e2c103402d83ce032c08189d703b6079c5108a9f0392296a004c7b71395001e96b89dc800b022452f40038012032c26b800303660e9c1c184c3074a15ac0f1920f0356064408181e703b6145c00282c5006a001c01680230f060f4c005d25b0016435432990ce80471e7417381e5004500b601689850f3900b63c783be800f076c0f181e70196040c00181b3074a135c1d383830012145c0c8920f000a0b1401a81ab00820894003878300da0f4c005d25b001619448664007a41e0894020856b0c8a1e7400386a1005a056a01ad20f03661c2c9da878b0afe0104112888d0c8a00b69d7802c800b0e0c26184bb0ad606c40d58005048637f4156821102b6084ca32812d06662232011c79d05ce09a43a4400b8c9e496a004c00b0196135c00181b3074e0e0c26184bb074a15ac0f1920f0206079c0ed803b051e008c2e585d10b0e0dc496e80090e161e2c0208213044a0d0c162802d80da076400985ad0057507c4ba40098196135c00181b3074a079c0f181db02060e9c25d83830016008c2e88371051e15ac2e5858725ba00ec261920f03561e7448a83bf01aa0f4c013802b0012038477083b51d0900ae805864f2019009e8028ed901c242da011c56b241e1e3c01185cd007a0c0456f40238b8207dc35088a48017000c0d983a503c6483c065810303ce076c19f8087101e002c011859b0ba20a3c3c7848905fe0dfc02683cf1d163e8c1a88f968047483c19f8087101e135c0d983a7070606ac0038517004e04a401184770312441a011cb6f156a2cc40e48b168017078c00181b3074a483c19f8087101e032c26b83a70706477c0d5810303ce076c011800a804f08e40fe4023867e021c25d81030ba205ec147878f0aea0164244844728ca025c033802303b2004c2d684650fb1) (ReplayFast.packedGroup 6 0xec2ae85c720c20c9c05e86b105b608b492e805b0e52097201fc421026203e406c8139017603bc0ab8013007e036c001861b218a015e0098157026203bc09c8003018e073ca3980f7228e206c4b7403f8006186c793901920460e4c0e7806d14ed00560098421026204e405d8127002a00ec07c803f08a2417c00180ef0c360e3c53b8421026204e405d81570026049c00a800301de186c02b8061039e01b632791e280c3053478340578006186c0669108802b0c8c03285890676403c80c81291d51004e09880d9027202ec21080f90006001400984890d62028c03a830f024e005419480d3292e0524754811f20410056187812706321224358886f01de1084030803f01aa04fc00a814b0b0a054201fd0152032048c7544023891a0dd2009c00501b2135c0ab813101de04e405d80f9000600fc246801300860c4418980230076171c2de80c300ae0e9c0ef873501520e0c0a14057807603bc30b874301124ef40478dcf0a1e0cb2011c005000603e40988139017603640ab803f01de010c1b683110026123426b842101ce015c1d384c3070601b467b81dd04da38140448211026e008a036c421234e02ec2778087011240cc0c093bd017a46ac101806d2515021e05d84ef04da09a4036928b022e3aec29c806f08b6194c62b406d8596040a02bc421234e03bc184814b0c2e46ac2ee93bd011209b405e8da903ae1ce48ba4043891a0e944038065107604ba009c131000a000c07c8139017603640ab803f091a10843fc80d9000a108407c8451240a04c406d8003027202ec0ab803f091a010c67b81dd060e19144ba806d228e004c40d812480870364002842101f21144902813101b603540f98003027202ec0ab803f091a473c02180b10075010e14880d5067a469c12e403f81de108402b8087007e114406d92050085015e1d28807061220ec1c1823100ae056a01fc1270842021c0a7924f001a00fc44a815902be40541d78f6682bf1d1c0e54159a0321d1c292414f81de05640a7901882b303bc0ac814f2041056608f814f1d51055e062813082a73ab480e8153023e048c3d387f1202d055605b915482a7404480e81291d59053609190fa81b3000c09c814d01b205748aa8131018a04e453086630fba237c07c826e829b03bc09840d994be03648aa41458f16277209cc0f9139604c407780f9000a1e3c09c82b513ae44fc4ee413981f2276a098c0f90262276209ac003000a121c01741338ba20136033804d025a3bf2098c02b14b9049628880f6823703e400189d1170a16cc5e44103816e040a08bcffb1d560594800411581ee17dc5294113a22e44b408e9124820b13dc20f890b0891040608090ba8207466c0ba40cd80060332080cedf0252429a07cc1030009034610f80f2819b06f407b85f305a5031e0018a5f003a2e2c2f8827f14ed02de15980f6807300e478640b5825606fa058c26911cd025e08681250e3d024687988d721e9015e2ac805680eb136c39e406b89ee120ca4040618076015c24492e280b33d2473e81211e950106476941514e100f6268852e80733bf41c98e7e803f061404887ff1021006e09581170cde3c12008c2db020e03bc0a2801119862d6c2d3801b01e600e434281970e36074c363892c8037025c37d801a80234ed435b83e50035001e00180f7000e078453b80b105662a7c0f9806b016a03bc083835b13ae2a8427a850d05e24e8405986c70c4218bc17a8764800f07840038a5b03c2001c0088a9f020e2a82008c00303c2001c07b8a9f057e03bc3a882cd056607cc03581dd03c227bc1ad89d7270e13d440d914319d64cbc36386210a1a02cc0a280590552130c02985e50bc600e2003c06b03ba000c0038a5f01de041c0088b0515722e345c785a7079607d2008c10701de01ac008889f228609ac53040118022297200cc3cb049900462f981dd0702278a003c06b03ba001c0778107005a17cc9a08aa513ba27d416593871042228c1c04007800603dc00190df03c20e2c30d806b03ba17cc4ed89f326d2208445183cb217621a41348aa2800b001403a80070032134401681af03c2007c01e801105e61d6c2fb82aa807b07840f4802d035e001c030825f02a5003e1658438800f00140d78019000e04cc0f08153059213441c584390bca04141d2813303d2000c67b801909a20b24a0a8439007a0bbc41087f510361fec8a193050d121a4c34281e101ee06940b0816f030a17ac007819f008a045443588530262070c03380b702720f54759400f82c2000c67b801907da003c063808d045a09a406880411cf23c8c07183d4818f0e7c0ab406385925052021d1570459001e003824f0006006426881af05964bfc07b401980320adc0d7804303d204cc00381dd018d010e0bb814d000601d40f081050086018400c830a808701d400c800300c607440ea8159007a0334021816d281a07b2066c4db0cde19b41cf828d224e0e9412c833d031e125401d406380ea0334337866d073e0a341d280f900c609dc03b40cd80ea07840018043019a04d40f7820b108a044a066c153035e033400c90df281a06a2066c2870502211412d404389fa010c06682dd020101860f080030556089c1e48155117a206c8a1880910ba01848f5811a80c3057c0f081550cde0e7c14680b30d8e018c3f28289019a0944141807708ce))) (q (q (ReplayFast.packedGroup 6 0x3dc0888a7c8097000c00085f301ed00ce0258a53009600143c5879509b21d44000805b09ee000c029808f079601ec4db830506ea01940198e0f004e378c2ed91c480f72104450801914c1014e000805b00a60f2c77f90bb01c63f9c06880aa80a70f2c884404b800a1e2c000805b01f2000c05b804b04f62084451913f14fa0f2c77f91090cae038489f80831f4e0ef428689dc809700143ca827b103e1f4c41088a3000602dc3c584d90ea2000402d84f7092e20f48dc804b0166014c89f807b154a03942378a8880f703e400180b704f644fc041882500f638cc71b8fa3221a0ef41db850d094e0fc44e8408387960ed41d8854515d501ee13d88211146206c8a380f900f6196c041846f13a20b2c1da80f481070f2c53c407b81c6194478183f70e322a12029c6550b36019401d808d0ac610fc30c85db098a02bc6b980e31ca1012e002878b0006125c3ca805b23721db441e8001009602ac029802700f6020c042900c8107000c01380050f161e543288099100a0774041407ba18e0ed47c54053811e083c17b8032809700143c58003092e46e43b68795107a016c04780010112020413d80331cd2012c01d832900a6058c0ee803f00f6021c04986511fda037481240939fd60374810408786d61944784407b8002016c07c846f13a201ec03e808387960de203dc81b228e03849db8a8880a70f0413c404b82fe2012019c0650dbe2012000ca5b000602dc07c8001018a016c00284f713ae2a849b4881b103a33cc1ed83df150603145509143265e451c9cd84f501d61e540258a9e800303e4001800114b603dc4eb89ef03ba02e2000ca5b000a014c0b1805b00020f7c13c800309aa0dbc07c8a35016e03dc08c803304fa275a029ca9d00020284055805b00a63c9474e8f5d1fc63f64014804704f209cc278817302c608cc7f58fcd072a15dc835405388de2a0a003c2790105000600383df00b600140018a5b010e024c35c820d000213dc04b93b50d6e179403d80a3065a03c402980af004a00fc4a3812b0cca38d408f8e48812f016c0038005000603e452d8087012608341ef879d01ee275c0c584f31442043c9d680791491024e1ef84d514ee024c13d8a9f01222072049d3b50d6e3eca043c3df01f2016c00284f7000609ec40d881d010e29dc0488a9f0f16275c6798aa08123452c98e80f6810f027c017400780b6021c54e8003017a296c05b80f9000e09dc048846f216e3e2c4eb8a4907660422048c0f913a20684618400784f620748a580070d362a0a043c0f900060774043408fa84608ac032408794b603dc05c89d680eb3f947af83b51fdd007e07c800301ee01cc00f89d10316286a039c9db0316289200fd4150596007a036c2eb00c7206c8a189f523d62782030c8070bb602b202dc5170009015e1e58a5314ba001424084f70b4e2954530846f060610543148527117602cc2f2871f03be368a01fc0f9000600fc5988ad9171a07a40ee814118d500fe01f81e913e100fe01f805700b6000c5d8818b17f5016e07c8ab503d22bea02bc1e103ba2da201fc0f9000600fc55f8b0b03ba2dcc05b82f8807f00fc02b80f913b1015e159936909e6062c40d914723fe2c940ee8bc2807f004c07c8003007e2d7c5778ba703ba062c5f6403f9062001401f878b0e0203e44ec827b1036451c00180570fe62dca02bc0f9133e00140c58bfd0b0617c421c80b309a220a45f2403f81f2000c01f8abf02222c0201fc003007e2dcc3838bb4807f09ec40d914702221fcc5ff4035816e0bbc40e914b006900ae56a8b8718be4de45e540239e12442c08f81290246447c877851f21f9007e4ec80631389004e0158013003e000c07c803f0045004e0098791000900ae015801e807f00143cc80128047276401f89dc803f015c00f9361002600143c88a60803f015c05d8013003e29740628a60803f078400180f7003e2852009c0130006008c01f936100ad00fe05b940c804703e401f89cb007e008c02d806101f2000c07b89db0732273a030c03f01f2277400284f901f2008c4ed805b000603dc2f8801304f61a7c40d8821103e126424d84d110ba228c3da81c513a2272416f8135021a029c04b405b8582004a01fc00302aa016c001802314be057405d801308ce1c44210800514c203dc1ad84f90be2018416282d5142a077401f89e314a6169c6cc88cd119e1ed445180a70e3d01860118a5f0006004c388842106b6057405d803f14a6501c6cc403f80261c44210835b0046119c09a803e80b7000c0118a5f02ba1d3405d84ef01d6004c3888421000a298407b835b14aa13e42d0936d206228a446389e30ff621740ee80c124be285451e86c705aa061416f82670f0a0b0c19c405781f2272a01fc421021a01cc096809101da534407e402381f2004c011810714c24d844e54023802603e40018005016e4554a068144802b04b432d401380ae04c40028015091a122400180d901de004c30d81390176108407c815308a2036c1908100802b00fc00280150026055c09880d9027203e4001805701de186c0ff80bb09de108402a80231d5a3624071900b1f7a09b4134821b043e085c10780bd1ffa409c0e681bb0aaa400c07d8165021e4a2a011c45101b6008c02e80d324ba024c02d8065238e08b420c8e6880b70db49a8402381aa07cc06d84510046) (ReplayFast.packedGroup 6 0x2d400e8f0680370044002800109ae016c27b866d074e0e0c26183a504b2077c3cc81e9224e0c6418d801904ee0274067815b0e06112a00cc00103d20784002805b002219bc01d8d550cda0e943cc8077007e001c09590c48023016c00280010f2e07840f480f9000600642f2801b003e1e643c886670cde019401d93af062a0c5c6aa8331004601dc02882ff04f6004440e402384f209dc04a8025070e056c37d942a803f0014000879900320014000879703c2000c0118027003e2a8c2fb80f6804f00040028797000600640118a7b14f203e400080050f220102011c11514bd007608f8092803700040f481e1000a016c337803b1aaa000c0328cf70cce1e6400c85e5000e019c038806f1d76006c08e8ecf00723c3c0e08bde800f00040f481e1000a016c33786670f32000c01f812b00fe0074011811f000e3a32011c3b51f59007601d8d5500ca33dc02c908f008a3e8c0e0819f1605006602d8005000207840f480f9000619b43c8866f00ca00ec67b8d550a720bfc031827a802302444f9400f876a3c3a005c3b500f9001e1da8efa8003001428a80070002016c07c8003000a002c1ed83e707be004400c81df060a17940a5801d018a003c52f815d1396295401e8a60801f001c00080f9000602dc007913f1511003e07b80230222134400789dc804703dc0888aa6803b001c00080f900061e744ac801d016e008c07b8027149a06844ed402789a21a7a011c0f913a213cc0878a42803b297c52a84d114ba11bc0a340118006001c30d800100b600441e5801d019a442477f80e321763f9c3a1923700c90046003800101f2000c0088027018a03340118a7d230e294a008ca5304f629ec40e914b0d3629c2005c00700161e74008801d14a6016c07c8003016e09ec40d9147139e13cc28691ff016601244ac8a40804f2ba462782cb0069007600180070c361e74000805b01f2007413d8027103a00d48a582cb0a262bfa00ec3cb14be00740ae888922123bfc7d3862101c603841dd89591fce407495b90f6804f000c07b827b103a452c289882111460f2c07c89af00e621a404d4011800a000c02d80070032002c3ce800109ee03e4008803f006600ec01b84c307060e141ce8043005204ac237802f06260c4419889d100f2110c01284f30896430404580b304e6013401340298076496477d8fa31e92441c01881d3008e00a4086859d0376423c125806880870014001805b000e006427b800100161e740088033007600dc1ce83850706130c096802f06260c449d7833100f2110c0ad8025089607ec04580b30c3e012c32786530086430c88f821901ae00c2021c03f01f211bc4e884f3009a44c40218f0e809b00c406b81dd055e14344f1404b807600fc00b804d04ee0774018804b1e0e1c5c786404da6864332025c0432246194488e404381c61c5c03a40378ea60e9c26285690bca052c30b829f015e1e142228037025a0c4c1988dce806f38d40708d8080671d4c2ae851f088e1dfc3988443070613147158de28033019403083a48023001c3ce800100b6000c0028163017a03a49d68019002249ac8ca80648023058c67b80108033058c01b804c8023058c189831100f2172c13b81052065002e00280070002016c07c8003018a004400c80230016010a011c3cb0095002e0028003000e031407c805b0002004400c802309ee0e9c12c831306220e0c1b4844706da0cbc198803302b600940fd87390015008e06284f70c360c248dc80430ac60e7418980c30c2e13146e783311c550066002800301f2016c0008007002213dc00c80230bca186c184802f008602342b1839d0186131471a80af01c6359a011c00509ee016c00180f90002001c00880230e861ca4223836d24d6033485d4023800a13dc02d8019000603e40008007018a0044032803b275e0cc40198027011a104c011800a806718fc2ef935b074e033402a4027927249640718fe51fce19347f44023884a453c13491b0802313dc008812d00324a3c02e8065236a103c184893924b2038c0908fe521724ac404691b104d2109200cc963004d004606284f700d6111c07f803a800f0014029878b000203e40018023016e44fc13d881b1042207c8a3914311461ed4003846f1346277451382cb09e615140ee89f50b4e04f43bd87210bca1a140798270800f016c00280190f2a09ec40f87b51036451c0008003016e44fc019878b01f227445d1937909e614348ff8be7016630cc0ee80110156001a011c053006600143c58795000203e401189d118b6046c0ee8b290b4e07d402b812c804700143c58a6100a611bc019805b000a1e2c3ca800101f2000c314802301ee272c9bc8a1503ba278c2d3805703e9008e086812d004622e48834053800a1e2c3ca800114ba000c05b913f154900ce002801900b613dc019800100a604ac086812d216e441c0bf8575017d014e002801900661e54000803f02c604ca019d399061e1d9c935401980a600cc1ef80050f16000402d84f701f2000c03d80f7139629842f98cf3113e006203dc001000603dc2f980050f2a1e2c07c827b103620848a388a300f62a944d183cb144e21a4064407b889a0002019c0050f160004001803300a6133c07b813b02222952029c0050f160004025c00300a6294a019c0330096294c019804b00060004002878b00a7)) (q (ReplayFast.packedGroup 4 0x4ac086871f0d8e0054578818b025a2fbc6da8658802b043413d8821114617c400a4011820e002a006c01300022a32005c01300022a340098001152611340074007800e003a001c0010026295c003800b000a1e3c00980010006032c00080f90026013c001800b000a1e5407b8a8d00422a42003c1e1000d002e0008013151e00040098a7f0016004c00089eb000a00340f08003001e02dc54680df04f640c440d8a9122861e2c17d400f8002004c52b400d8002004c07c800300be295a005c16303d2077401f8001002603e4001802b000a000400980f91152003450e800b01bd0036000835a80171c1c5498a7f0f16505454840078002004c07c800300bd000607c8003000a13dc02d800103d2078400884d70f221e64336866f074e09641d2803b098613041c18e051aaa001c9ac8311275e0cc40ad80a5004a0b9c13b810b27ce01dc157806d05fd001e00d80050002016c337803b0cda1e5c3cc81e9003209dc005800d236a1c0ca0c800f007e001c05a8113002e1c4c88e400f800207a40f0805b002219bc01d8d55000619b41d28cf70cce019c75d807100de0474007400b80b6001400080110f3207a400c827700360784337803b1aaa000c33683a519ee135c12c866725c6033c29491b5277a020400e800700ce002c038401d8a72) (q (ReplayFast.packedGroup 1 0x440078003005a03e4009800104f6206c40e91472296001409a819500110016007800b01f2004c000800d04f6207c3da88211146004400284f9005a) (ReplayFast.packedGroup 0 0x70002004c00580c5151e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32341 : (runProg 6 (evenMask 217) (s32341,get4 s32341 0) p32341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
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
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h39 h64 h72 h76 h78 h80 h88 h103 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32341 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3543,Z7326,(R u1 Z3 1)⟩,⟨Z1315,(R (R Z5093 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2162,(R Z5603 u96 96),Z2162,Z2162⟩,⟨Z2769,Z6534,Z2769,Z2769⟩⟩,⟨⟨Z406,Z3764,(R Z7586 u28 28),Z406⟩,⟨(R u29 Z1472 29),(R (R Z5173 u14 14) u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2273,Z5775,Z2273,Z2273⟩,⟨(R u113 Z2939 113),(R (R Z6734 u68 68) u71 71),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z776 u71 71),(R (R Z4144 u14 14) u78 78),Z7783,(R Z776 u71 71)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5311,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2435,(R Z5992 u68 68),Z2435,Z2435⟩,⟨Z3044,(R (R Z6859 u68 68) u104 104),Z3044,Z3044⟩⟩,⟨⟨(R Z1039 u68 68),(R Z4533 u96 96),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5454 u96 96),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2590 49),(R Z6262 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R u128 Z3245 128),(R Z7098 u71 71),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,Z7377,(R u65 Z31 65)⟩,⟨Z1350,(R (R Z5111 u14 14) u78 78),Z1350,Z1350⟩,⟨Z2189,(R Z5660 u96 96),Z2189,Z2189⟩,⟨Z2787,Z6576,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z475 12),Z3827,(R Z7688 u28 28),(R u12 Z475 12)⟩,⟨(R u93 Z1492 93),(R (R Z5189 u14 14) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2301 45),Z5807,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2976,(R Z6760 u68 68),Z2976,Z2976⟩⟩,⟨⟨Z906,(R (R Z4168 u14 14) u78 78),Z7820,Z906⟩,⟨Z1760,(R Z5352 u96 96),Z1760,Z1760⟩,⟨(R u49 Z2497 49),(R Z6024 u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6903 u70 70),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R Z1116 u24 24),Z4593,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1971 u104 104),Z5489,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2642,(R Z6372 u104 104),Z2642,Z2642⟩,⟨(R u128 (R Z3314 u96 96) 128),(R Z7143 u71 71),(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R Z7515 u28 28),(R u65 Z71 65)⟩,⟨(R Z1385 u28 28),(R (R Z5129 u14 14) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2231,(R Z5712 u96 96),Z2231,Z2231⟩,⟨Z2835,(R Z6614 u104 104),Z2835,Z2835⟩⟩,⟨⟨Z531,Z3864,(R (R Z7710 u28 28) u104 104),Z531⟩,⟨(R u93 Z1535 93),Z5225,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2325 109),Z5846,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2996,(R Z6802 u68 68),Z2996,Z2996⟩⟩,⟨⟨Z953,(R (R Z4188 u14 14) u78 78),Z953,Z953⟩,⟨Z1819,Z5380,Z1819,Z1819⟩,⟨(R u113 Z2521 113),(R Z6120 u71 71),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u128 Z3095 128),(R Z6994 u70 70),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z1167,(R (R Z5057 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u39 Z1999 39),Z5528,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2668,Z6416,Z2668,Z2668⟩,⟨Z3353,(R Z7204 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3722,(R Z7542 u104 104),(R (R Z139 u68 68) u71 71)⟩,⟨Z1410,(R (R (R Z5147 u14 14) u78 78) u96 96),Z1410,Z1410⟩,⟨(R u12 Z2249 12),(R Z5740 u96 96),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u88 Z2870 88),Z6674,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u12 Z574 12),Z3886,(R Z7733 u104 104),(R u12 Z574 12)⟩,⟨(R u93 Z1593 93),Z5274,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2382,Z5938,Z2382,Z2382⟩,⟨Z3021,(R (R Z6835 u28 28) u68 68),Z3021,Z3021⟩⟩,⟨⟨Z988,Z4308,Z988,Z988⟩,⟨Z1835,Z5408,Z1835,Z1835⟩,⟨(R u113 Z2553 113),Z6182,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3181 u64 64),(R Z7054 u71 71),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),(R (R Z5074 u14 14) u78 78),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u109 Z2115 109),Z5558,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2720 113),(R Z6500 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3488,(R Z7246 u28 28),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3572,(R Z7347 u28 28),(R u1 Z11 1)⟩,⟨(R Z1330 u28 28),(R (R Z5098 u14 14) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2176,Z5612,Z2176,Z2176⟩,⟨Z2775,Z6542,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z421 1),Z3773,Z7599,(R u1 Z421 1)⟩,⟨(R u29 Z1476 29),(R (R Z5177 u14 14) u78 78),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2280,Z5779,Z2280,Z2280⟩,⟨Z2952,(R (R Z6739 u68 68) u71 71),Z2952,Z2952⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4148 u14 14) u78 78) u96 96),(R Z7798 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1734,Z5322,Z1734,Z1734⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6000 u68 68) u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3048,(R Z6865 u68 68),Z3048,Z3048⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4550 u96 96),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1920 u103 103),(R Z5459 u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2604 113),Z6276,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R u128 Z3292 128),(R Z7104 u71 71),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,Z7390,(R u1 Z36 1)⟩,⟨Z1355,(R (R (R Z5116 u14 14) u78 78) u96 96),Z1355,Z1355⟩,⟨Z2203,Z5669,Z2203,Z2203⟩,⟨(R u39 Z2795 39),Z6584,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3843,(R Z7693 u28 28),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1496 93),Z5194,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),Z5811,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2984,(R Z6772 u68 68),Z2984,Z2984⟩⟩,⟨⟨Z924,(R (R Z4172 u14 14) u78 78),Z7827,Z924⟩,⟨Z1765,(R Z5366 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2506 113),(R (R Z6058 u28 28) u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u128 Z3083 128),(R Z6946 u70 70),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R Z1121 u24 24),Z4618,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1975 u70 70),Z5499,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2647,Z6382,Z2647,Z2647⟩,⟨Z3318,(R (R Z7148 u71 71) u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3682,(R Z7519 u28 28),(R u1 Z90 1)⟩,⟨Z1391,(R (R Z5134 u14 14) u78 78),Z1391,Z1391⟩,⟨Z2237,(R Z5719 u96 96),Z2237,Z2237⟩,⟨(R Z2839 u103 103),Z6630,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z555,Z3874,(R Z7715 u28 28),Z555⟩,⟨(R u29 Z1555 29),Z5232,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2330 45),Z5855,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3000,(R Z6809 u68 68),Z3000,Z3000⟩⟩,⟨⟨Z960,(R Z4210 u96 96),Z960,Z960⟩,⟨Z1823,Z5385,Z1823,Z1823⟩,⟨(R u49 Z2525 49),(R Z6134 u71 71),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3102,(R (R Z7009 u70 70) u104 104),Z3102,Z3102⟩⟩,⟨⟨(R Z1172 u24 24),(R (R Z5061 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z2032 39),(R Z5535 u96 96),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2675,Z6424,Z2675,Z2675⟩,⟨Z3373,(R Z7216 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3733,Z7548,(R Z164 u8 8)⟩,⟨Z1443,(R (R Z5153 u14 14) u78 78),Z1443,Z1443⟩,⟨Z2254,(R Z5746 u96 96),Z2254,Z2254⟩,⟨(R u128 Z2877 128),Z6684,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z4128 u14 14) u78 78),(R Z7742 u104 104),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5282,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u45 Z2386 45),(R (R Z5956 u68 68) u70 70),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3029,(R (R Z6840 u68 68) u104 104),Z3029,Z3029⟩⟩,⟨⟨Z999,Z4356,Z999,Z999⟩,⟨Z1839,Z5412,Z1839,Z1839⟩,⟨(R u113 Z2557 113),(R Z6204 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u128 Z3196 128),(R Z7064 u71 71),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),(R (R Z5081 u14 14) u78 78),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u109 Z2128 109),Z5572,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2737,(R Z6508 u28 28),Z2737,Z2737⟩,⟨Z3495,(R Z7268 u104 104),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,Z7357,(R u65 Z21 65)⟩,⟨Z1341,(R (R Z5102 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2180,Z5633,Z2180,Z2180⟩,⟨Z2779,Z6552,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z446 65),Z3797,(R Z7606 u104 104),(R u65 Z446 65)⟩,⟨(R u93 Z1484 93),(R (R Z5181 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2291 u76 76),Z5785,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2962,(R (R Z6744 u68 68) u71 71),Z2962,Z2962⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4154 u14 14) u78 78),(R Z7803 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1750,Z5331,Z1750,Z1750⟩,⟨(R u128 Z2473 128),(R Z6008 u68 68),(R u128 Z2473 128),(R u128 Z2473 128)⟩,⟨Z3052,(R Z6871 u68 68),Z3052,Z3052⟩⟩,⟨⟨(R u93 Z1076 93),Z4564,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1937,Z5467,Z1937,Z1937⟩,⟨(R u113 Z2614 113),Z6350,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R u128 Z3298 128),(R Z7128 u71 71),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R Z7493 u104 104),(R u1 Z40 1)⟩,⟨Z1359,(R (R Z5121 u14 14) u78 78),Z1359,Z1359⟩,⟨Z2212,Z5689,Z2212,Z2212⟩,⟨Z2802,Z6596,Z2802,Z2802⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3850,(R Z7701 u28 28),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1501 29),Z5203,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),Z5816,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2988,(R Z6793 u68 68),Z2988,Z2988⟩⟩,⟨⟨Z931,(R (R Z4178 u14 14) u78 78),Z7838,Z931⟩,⟨Z1800,(R Z5370 u96 96),Z1800,Z1800⟩,⟨(R u113 Z2510 113),(R Z6074 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3087,(R Z6953 u70 70),Z3087,Z3087⟩⟩,⟨⟨(R u88 Z1132 88),Z4668,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u39 Z1985 39),Z5503,(R u39 Z1985 39),(R u39 Z1985 39)⟩,⟨Z2651,Z6390,Z2651,Z2651⟩,⟨Z3326,(R Z7159 u71 71),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3691,(R Z7531 u104 104),(R u1 Z100 1)⟩,⟨Z1396,(R (R (R Z5138 u14 14) u78 78) u96 96),Z1396,Z1396⟩,⟨Z2241,(R Z5723 u96 96),Z2241,Z2241⟩,⟨Z2846,Z6638,Z2846,Z2846⟩⟩,⟨⟨(R Z559 u76 76),Z3878,(R Z7720 u28 28),(R Z559 u76 76)⟩,⟨(R u29 Z1565 29),Z5257,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2335 45),Z5864,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3006,(R Z6813 u68 68),Z3006,Z3006⟩⟩,⟨⟨Z971,Z4250,Z971,Z971⟩,⟨Z1827,Z5389,Z1827,Z1827⟩,⟨(R u49 Z2529 49),(R Z6148 u71 71),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7017 u70 70),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u88 Z1179 88),(R (R Z5066 u14 14) u78 78),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u39 Z2038 39),(R Z5539 u96 96),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2679,Z6432,Z2679,Z2679⟩,⟨Z3382,Z7223,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),Z3741,(R Z7578 u28 28),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1461 u96 96),(R (R Z5158 u14 14) u78 78),(R Z1461 u96 96),(R Z1461 u96 96)⟩,⟨Z2259,Z5756,Z2259,Z2259⟩,⟨Z2893,Z6696,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4134 u14 14) u78 78),Z7761,(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5301,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z5966 u68 68),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3033,(R (R Z6848 u68 68) u104 104),Z3033,Z3033⟩⟩,⟨⟨Z1019,Z4401,Z1019,Z1019⟩,⟨Z1858,Z5426,Z1858,Z1858⟩,⟨(R u49 Z2576 49),Z6216,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3211,(R Z7086 u71 71),Z3211,Z3211⟩⟩,⟨⟨(R u29 Z1267 29),(R (R Z5085 u14 14) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2146,Z5576,Z2146,Z2146⟩,⟨Z2749,(R Z6514 u28 28),Z2749,Z2749⟩,⟨Z3505,Z7285,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R Z7370 u104 104),(R u65 Z25 65)⟩,⟨Z1346,(R (R Z5106 u14 14) u78 78),Z1346,Z1346⟩,⟨Z2185,Z5646,Z2185,Z2185⟩,⟨Z2783,Z6564,Z2783,Z2783⟩⟩,⟨⟨(R u12 Z462 12),Z3813,Z7614,(R u12 Z462 12)⟩,⟨(R u93 Z1488 93),(R (R Z5185 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2297 45),Z5800,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2967,(R Z6754 u68 68),Z2967,Z2967⟩⟩,⟨⟨Z894,(R (R Z4163 u14 14) u78 78),(R Z7810 u104 104),Z894⟩,⟨Z1755,Z5339,Z1755,Z1755⟩,⟨(R u49 Z2490 49),(R Z6016 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3066,(R (R Z6892 u70 70) u71 71),Z3066,Z3066⟩⟩,⟨⟨(R u93 Z1088 93),Z4582,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1945,Z5476,Z1945,Z1945⟩,⟨Z2626,Z6362,Z2626,Z2626⟩,⟨(R u128 Z3307 128),(R Z7138 u71 71),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,Z7498,(R u1 Z44 1)⟩,⟨Z1380,(R (R Z5125 u14 14) u78 78),Z1380,Z1380⟩,⟨Z2223,Z5697,Z2223,Z2223⟩,⟨Z2822,(R Z6604 u104 104),Z2822,Z2822⟩⟩,⟨⟨(R u12 Z518 12),Z3857,(R (R Z7706 u28 28) u104 104),(R u12 Z518 12)⟩,⟨(R u29 Z1507 29),(R Z5211 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2321 109),Z5842,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2992,(R (R Z6798 u68 68) u104 104),Z2992,Z2992⟩⟩,⟨⟨Z936,(R (R Z4183 u14 14) u78 78),Z936,Z936⟩,⟨(R Z1814 u103 103),Z5376,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2514 113),(R Z6084 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u128 Z3091 128),(R Z6962 u70 70),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R Z1146 u70 70),Z4690,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u39 Z1995 39),Z5516,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z2659,(R Z6406 u28 28),Z2659,Z2659⟩,⟨Z3339,(R Z7177 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3713,Z7536,(R u1 Z104 1)⟩,⟨Z1406,(R (R (R Z5143 u14 14) u78 78) u96 96),Z1406,Z1406⟩,⟨Z2245,(R Z5735 u96 96),Z2245,Z2245⟩,⟨(R (R Z2865 u24 24) u64 64),Z6658,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z563 u76 76),Z3882,(R Z7725 u28 28),(R Z563 u76 76)⟩,⟨(R u29 Z1569 29),(R Z5265 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2358 109),Z5868,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3015,(R (R (R Z6831 u28 28) u68 68) u104 104),Z3015,Z3015⟩⟩,⟨⟨Z983,Z4280,Z983,Z983⟩,⟨Z1831,Z5401,Z1831,Z1831⟩,⟨(R u113 Z2549 113),(R Z6160 u71 71),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3158,(R Z7039 u71 71),Z3158,Z3158⟩⟩,⟨⟨(R u88 Z1228 88),(R (R Z5070 u14 14) u78 78),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2056 u8 8),Z5547,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u113 Z2708 113),Z6444,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3463,(R Z7241 u28 28),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u39 Z316 39),Z3760,(R Z7582 u28 28),(R u39 Z316 39)⟩,⟨(R (R Z1465 u76 76) u96 96),(R (R Z5162 u14 14) u78 78),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨Z2263,Z5769,Z2263,Z2263⟩,⟨(R u113 Z2927 113),(R (R Z6718 u68 68) u70 70),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4139 u14 14) u78 78),Z7776,(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5306,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2411 109),(R Z5980 u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3038,(R Z6853 u68 68),Z3038,Z3038⟩⟩,⟨⟨(R u88 Z1026 88),Z4510,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1868 u68 68),Z5441,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u49 Z2586 49),Z6238,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R Z3233 u64 64),(R Z7091 u71 71),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u93 Z1293 93),(R (R Z5089 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,Z5580,Z2156,Z2156⟩,⟨Z2756,(R Z6522 u28 28),Z2756,Z2756⟩,⟨Z3531,(R Z7312 u104 104),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3564,Z7327,(R u1 Z4 1)⟩,⟨Z1316,(R (R Z5095 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2164,(R Z5604 u96 96),Z2164,Z2164⟩,⟨Z2770,Z6536,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z408 1),Z3765,Z7591,(R u1 Z408 1)⟩,⟨(R u29 Z1473 29),(R (R Z5174 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2274,Z5776,Z2274,Z2274⟩,⟨Z2942,(R (R Z6735 u68 68) u71 71),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R (R Z4145 u14 14) u78 78) u96 96),Z7784,(R u80 (R u72 Z812 72) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5313,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2456 u64 64),(R Z5994 u68 68),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3045,(R (R Z6860 u68 68) u104 104),Z3045,Z3045⟩⟩,⟨⟨Z1042,(R Z4534 u96 96),Z1042,Z1042⟩,⟨(R u109 Z1905 109),(R Z5455 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2591 49),Z6266,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R u128 Z3246 128),(R (R Z7099 u71 71) u104 104),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,Z7378,(R u65 Z32 65)⟩,⟨Z1352,(R (R Z5112 u14 14) u78 78),Z1352,Z1352⟩,⟨Z2197,(R Z5662 u96 96),Z2197,Z2197⟩,⟨Z2789,Z6578,Z2789,Z2789⟩⟩,⟨⟨Z495,Z3829,(R Z7690 u28 28),Z495⟩,⟨(R u93 Z1493 93),(R (R Z5190 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2302 45),Z5808,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2978,(R Z6766 u68 68),Z2978,Z2978⟩⟩,⟨⟨Z907,(R (R Z4169 u14 14) u78 78),Z7823,Z907⟩,⟨Z1761,Z5353,Z1761,Z1761⟩,⟨(R u49 Z2500 49),(R Z6036 u70 70),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u128 Z3079 128),(R Z6904 u70 70),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R Z1117 u24 24),Z4608,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5493,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2644,Z6374,Z2644,Z2644⟩,⟨(R u128 (R Z3315 u96 96) 128),(R (R Z7145 u71 71) u104 104),(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3675,(R Z7516 u28 28),(R (R Z87 u68 68) u70 70)⟩,⟨Z1386,(R (R Z5131 u14 14) u78 78),Z1386,Z1386⟩,⟨Z2233,(R Z5713 u96 96),Z2233,Z2233⟩,⟨(R Z2836 u103 103),(R Z6616 u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z550,Z3866,(R Z7712 u28 28),Z550⟩,⟨(R (R Z1552 u78 78) u96 96),Z5229,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u109 Z2326 109),Z5851,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2997,(R Z6803 u68 68),Z2997,Z2997⟩⟩,⟨⟨Z954,Z4190,Z954,Z954⟩,⟨Z1820,Z5381,Z1820,Z1820⟩,⟨Z2522,(R (R Z6126 u28 28) u71 71),Z2522,Z2522⟩,⟨(R u128 Z3096 128),(R (R Z7001 u70 70) u104 104),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R Z1169 u24 24),(R (R Z5058 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z2001 39),Z5529,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2669,(R Z6418 u104 104),Z2669,Z2669⟩,⟨Z3357,Z7205,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3724,(R Z7543 u104 104),(R u12 Z155 12)⟩,⟨Z1411,(R (R Z5150 u14 14) u78 78),Z1411,Z1411⟩,⟨Z2250,(R Z5743 u96 96),Z2250,Z2250⟩,⟨(R u128 Z2871 128),Z6676,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4122 u14 14) u78 78),Z7734,(R u12 Z580 12)⟩,⟨(R u93 Z1594 93),Z5275,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2383 45),Z5942,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3023,(R (R Z6836 u28 28) u68 68),Z3023,Z3023⟩⟩,⟨⟨Z989,Z4310,Z989,Z989⟩,⟨Z1836,Z5409,Z1836,Z1836⟩,⟨(R u113 Z2554 113),(R Z6190 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3182 u64 64),(R Z7059 u71 71),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R (R (R Z5077 u14 14) u78 78) u96 96),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u109 Z2116 109),Z5567,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2731,(R (R Z6502 u28 28) u104 104),Z2731,Z2731⟩,⟨Z3489,(R Z7265 u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R Z7348 u28 28),(R u1 Z18 1)⟩,⟨(R Z1333 u28 28),(R (R Z5099 u14 14) u78 78),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2177,Z5614,Z2177,Z2177⟩,⟨Z2776,Z6544,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z434 65),Z3774,Z7601,(R u65 Z434 65)⟩,⟨(R u29 Z1477 29),(R (R Z5178 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2282,Z5780,Z2282,Z2282⟩,⟨Z2953,(R (R (R Z6740 u68 68) u71 71) u104 104),Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4150 u14 14) u78 78),(R Z7799 u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,Z5324,Z1735,Z1735⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6002 u68 68),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3049,(R Z6866 u68 68),Z3049,Z3049⟩⟩,⟨⟨(R u29 Z1056 29),Z4553,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1924,(R Z5460 u96 96),Z1924,Z1924⟩,⟨(R u113 Z2605 113),Z6278,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R u128 Z3293 128),(R (R Z7121 u28 28) u71 71),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R Z7490 u28 28),(R u1 Z37 1)⟩,⟨Z1356,(R (R Z5117 u14 14) u78 78),Z1356,Z1356⟩,⟨Z2209,Z5670,Z2209,Z2209⟩,⟨Z2796,Z6586,Z2796,Z2796⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3845,(R Z7698 u28 28),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1498 93),(R Z5197 u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2314 109),Z5813,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2985,(R Z6773 u68 68),Z2985,Z2985⟩⟩,⟨⟨Z926,(R (R Z4174 u14 14) u78 78),Z7828,Z926⟩,⟨(R u39 Z1770 39),(R Z5367 u96 96),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2507 113),(R (R Z6060 u28 28) u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u128 Z3084 128),(R Z6949 u70 70),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u88 Z1122 88),Z4620,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5500,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2648,Z6384,Z2648,Z2648⟩,⟨Z3319,(R (R Z7150 u71 71) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,(R Z7520 u28 28),(R u1 Z91 1)⟩,⟨Z1392,(R (R Z5135 u14 14) u78 78),Z1392,Z1392⟩,⟨Z2238,(R Z5720 u96 96),Z2238,Z2238⟩,⟨Z2840,Z6632,Z2840,Z2840⟩⟩,⟨⟨Z556,Z3875,(R Z7716 u28 28),Z556⟩,⟨(R u29 Z1556 29),Z5234,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2331 45),Z5856,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3002,(R (R Z6810 u68 68) u104 104),Z3002,Z3002⟩⟩,⟨⟨Z962,Z4234,Z962,Z962⟩,⟨Z1824,Z5386,Z1824,Z1824⟩,⟨(R u49 Z2526 49),(R Z6136 u71 71),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3105,(R (R Z7010 u70 70) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R Z1173 u24 24),(R (R (R Z5062 u14 14) u78 78) u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z2033 39),(R Z5536 u96 96),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2676,Z6426,Z2676,Z2676⟩,⟨Z3375,Z7217,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3735,Z7552,(R u1 Z195 1)⟩,⟨Z1448,(R (R Z5154 u14 14) u78 78),Z1448,Z1448⟩,⟨(R u12 Z2255 12),(R Z5747 u96 96),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u88 Z2879 88),Z6690,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4130 u14 14) u78 78),Z7748,(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5284,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z5958 u68 68) u71 71),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3030,(R Z6841 u68 68),Z3030,Z3030⟩⟩,⟨⟨Z1005,Z4364,Z1005,Z1005⟩,⟨Z1846,Z5413,Z1846,Z1846⟩,⟨(R u113 Z2558 113),Z6206,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u128 Z3198 128),(R Z7082 u71 71),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R (R u88 Z1249 88) u96 96),(R (R Z5082 u14 14) u78 78),(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,⟨Z2133,Z5573,Z2133,Z2133⟩,⟨Z2743,(R Z6510 u28 28),Z2743,Z2743⟩,⟨Z3498,Z7272,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R Z7362 u104 104),(R u65 Z22 65)⟩,⟨Z1342,(R (R Z5103 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2182,Z5635,Z2182,Z2182⟩,⟨Z2780,Z6554,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z447 65),Z3799,(R Z7608 u104 104),(R u65 Z447 65)⟩,⟨(R u93 Z1485 93),(R (R Z5182 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2292 u76 76),Z5787,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2963,(R Z6750 u68 68),Z2963,Z2963⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4155 u14 14) u78 78),(R Z7804 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1751,Z5335,Z1751,Z1751⟩,⟨(R u80 Z2474 80),(R Z6010 u68 68),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3054,(R Z6876 u68 68),Z3054,Z3054⟩⟩,⟨⟨(R u93 Z1077 93),Z4565,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1940,Z5468,Z1940,Z1940⟩,⟨(R u113 Z2615 113),Z6352,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨(R u128 Z3301 128),(R (R Z7129 u71 71) u104 104),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,Z7494,(R u1 Z41 1)⟩,⟨Z1360,(R (R Z5122 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2213,Z5692,Z2213,Z2213⟩,⟨(R u39 Z2803 39),(R Z6601 u104 104),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z512,Z3854,(R Z7702 u28 28),Z512⟩,⟨(R u29 Z1502 29),Z5204,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),Z5838,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2989,(R (R Z6795 u28 28) u68 68),Z2989,Z2989⟩⟩,⟨⟨Z932,(R (R Z4179 u14 14) u78 78),Z7844,Z932⟩,⟨Z1801,(R Z5372 u96 96),Z1801,Z1801⟩,⟨(R u113 Z2511 113),(R Z6076 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3088,(R Z6954 u70 70),Z3088,Z3088⟩⟩,⟨⟨(R u88 Z1134 88),Z4670,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u39 Z1986 39),Z5505,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2652,Z6392,Z2652,Z2652⟩,⟨Z3331,(R Z7165 u71 71),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3694,Z7532,(R u1 Z101 1)⟩,⟨Z1400,(R (R (R Z5139 u14 14) u78 78) u96 96),Z1400,Z1400⟩,⟨Z2242,(R Z5732 u96 96),Z2242,Z2242⟩,⟨Z2852,Z6648,Z2852,Z2852⟩⟩,⟨⟨(R Z560 u76 76),Z3879,(R Z7721 u28 28),(R Z560 u76 76)⟩,⟨(R u29 Z1566 29),(R Z5258 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2337 45),Z5865,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3009,(R Z6814 u68 68),Z3009,Z3009⟩⟩,⟨⟨Z979,(R Z4270 u96 96),Z979,Z979⟩,⟨Z1828,Z5398,Z1828,Z1828⟩,⟨(R u49 Z2530 49),(R Z6150 u71 71),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7018 u70 70),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u88 Z1181 88),(R (R Z5067 u14 14) u78 78),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2042,(R Z5541 u96 96),Z2042,Z2042⟩,⟨Z2680,Z6434,Z2680,Z2680⟩,⟨Z3434,(R Z7238 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3756,(R Z7579 u28 28),(R Z270 u8 8)⟩,⟨(R (R Z1462 u76 76) u96 96),(R (R Z5159 u14 14) u78 78),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u12 Z2260 12),Z5757,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u49 Z2895 49),(R (R (R Z6713 u68 68) u70 70) u71 71),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z724,(R (R Z4135 u14 14) u78 78),(R Z7769 u104 104),Z724⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5302,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z5974 u68 68),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3034,(R Z6849 u68 68),Z3034,Z3034⟩⟩,⟨⟨(R u88 Z1020 88),Z4418,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1865 u104 104),Z5428,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2577 49),Z6218,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3228,(R (R Z7087 u71 71) u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u93 Z1281 93),(R (R Z5086 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2150,Z5577,Z2150,Z2150⟩,⟨Z2750,(R Z6516 u28 28),Z2750,Z2750⟩,⟨Z3506,Z7307,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R Z7371 u104 104),(R u65 Z26 65)⟩,⟨Z1347,(R (R Z5108 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2186,(R Z5653 u96 96),Z2186,Z2186⟩,⟨Z2784,(R Z6570 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u12 Z463 12),Z3816,Z7618,(R u12 Z463 12)⟩,⟨(R u93 Z1489 93),(R (R Z5186 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2298 45),Z5802,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2968,(R (R Z6756 u68 68) u104 104),Z2968,Z2968⟩⟩,⟨⟨Z900,(R (R Z4164 u14 14) u78 78),(R Z7815 u104 104),Z900⟩,⟨Z1756,(R Z5341 u96 96),Z1756,Z1756⟩,⟨(R u49 Z2492 49),(R Z6018 u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R (R Z6893 u70 70) u71 71) u104 104),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z1091,Z4583,Z1091,Z1091⟩,⟨Z1948,Z5478,Z1948,Z1948⟩,⟨Z2628,Z6366,Z2628,Z2628⟩,⟨(R u128 Z3311 128),(R Z7139 u71 71),(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R Z7512 u28 28),(R u1 Z45 1)⟩,⟨(R Z1381 u28 28),(R (R Z5126 u14 14) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2224,Z5701,Z2224,Z2224⟩,⟨Z2828,(R Z6608 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u12 Z519 12),Z3858,(R (R Z7707 u28 28) u104 104),(R u12 Z519 12)⟩,⟨(R u29 Z1509 29),Z5212,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2322 109),Z5843,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2993,(R Z6799 u68 68),Z2993,Z2993⟩⟩,⟨⟨Z941,(R (R Z4184 u14 14) u78 78),Z941,Z941⟩,⟨Z1815,Z5377,Z1815,Z1815⟩,⟨(R u113 Z2515 113),(R Z6088 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3092,(R Z6965 u70 70),Z3092,Z3092⟩⟩,⟨⟨Z1148,Z4706,Z1148,Z1148⟩,⟨(R u39 Z1996 39),(R Z5521 u96 96),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2660,(R Z6408 u28 28),Z2660,Z2660⟩,⟨Z3341,(R Z7180 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3715,(R Z7539 u104 104),(R u65 Z128 65)⟩,⟨Z1407,(R (R (R Z5144 u14 14) u78 78) u96 96),Z1407,Z1407⟩,⟨(R u12 Z2246 12),(R Z5737 u96 96),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6660,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z564,Z3883,(R Z7727 u28 28),Z564⟩,⟨(R u93 Z1590 93),Z5271,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2360 109),Z5871,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3018,(R (R Z6832 u28 28) u68 68),Z3018,Z3018⟩⟩,⟨⟨Z984,Z4288,Z984,Z984⟩,⟨Z1832,Z5402,Z1832,Z1832⟩,⟨(R u113 Z2550 113),(R Z6164 u71 71),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3176,(R Z7040 u71 71),Z3176,Z3176⟩⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R (R Z5071 u14 14) u78 78),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2083,Z5550,Z2083,Z2083⟩,⟨(R u113 Z2713 113),(R Z6494 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3464,(R Z7243 u28 28),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u39 Z319 39),Z3761,(R Z7583 u28 28),(R u39 Z319 39)⟩,⟨(R u29 Z1468 29),(R (R Z5163 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2269,Z5770,Z2269,Z2269⟩,⟨(R u113 Z2928 113),(R (R Z6722 u68 68) u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z750,(R (R Z4140 u14 14) u78 78),Z7777,Z750⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5307,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2420 109),(R (R Z5986 u28 28) u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3041,(R (R Z6856 u68 68) u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u88 Z1028 88),(R Z4515 u96 96),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R Z1869 u68 68) u104 104),Z5450,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u49 Z2587 49),(R Z6250 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R Z3234 u64 64),(R Z7092 u71 71),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u93 Z1299 93),(R (R Z5090 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2157,Z5581,Z2157,Z2157⟩,⟨Z2757,(R Z6524 u28 28),Z2757,Z2757⟩,⟨Z3536,Z7314,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,(R (R Z7345 u28 28) u104 104),(R u1 Z6 1)⟩,⟨Z1327,(R (R Z5096 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2170,(R Z5605 u96 96),Z2170,Z2170⟩,⟨Z2772,(R Z6538 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z414 1),Z3767,Z7594,(R u1 Z414 1)⟩,⟨(R u29 Z1474 29),(R (R Z5175 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2276,Z5777,Z2276,Z2276⟩,⟨Z2946,(R (R (R Z6737 u28 28) u68 68) u71 71),Z2946,Z2946⟩⟩,⟨⟨(R (R u80 (R (R Z826 u76 76) u78 78) 80) u96 96),(R (R (R Z4146 u14 14) u78 78) u96 96),Z7789,(R (R u80 (R (R Z826 u76 76) u78 78) 80) u96 96)⟩,⟨Z1712,(R Z5316 u96 96),Z1712,Z1712⟩,⟨(R Z2457 u16 16),(R Z5996 u68 68),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3046,(R Z6863 u68 68),Z3046,Z3046⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4538 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),(R Z5457 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2602 113),Z6270,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3263,(R Z7101 u71 71),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,Z7379,(R u65 Z34 65)⟩,⟨Z1353,(R (R Z5113 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2198,Z5667,Z2198,Z2198⟩,⟨(R u39 Z2790 39),Z6580,(R u39 Z2790 39),(R u39 Z2790 39)⟩⟩,⟨⟨Z505,Z3830,(R Z7691 u28 28),Z505⟩,⟨(R u93 Z1494 93),(R (R Z5191 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2305 45),Z5809,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2979,(R (R Z6768 u28 28) u68 68),Z2979,Z2979⟩⟩,⟨⟨Z908,(R (R Z4170 u14 14) u78 78),Z7824,Z908⟩,⟨Z1762,Z5360,Z1762,Z1762⟩,⟨(R u49 Z2502 49),(R Z6046 u70 70),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3080,(R Z6910 u70 70),Z3080,Z3080⟩⟩,⟨⟨(R Z1118 u24 24),Z4612,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R Z1973 u70 70) u104 104),Z5494,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2645,Z6378,Z2645,Z2645⟩,⟨(R u128 (R Z3316 u96 96) 128),(R (R Z7146 u71 71) u104 104),(R u128 (R Z3316 u96 96) 128),(R u128 (R Z3316 u96 96) 128)⟩⟩⟩,⟨⟨⟨Z88,Z3677,(R Z7517 u28 28),Z88⟩,⟨Z1388,(R (R Z5132 u14 14) u78 78),Z1388,Z1388⟩,⟨Z2235,(R Z5715 u96 96),Z2235,Z2235⟩,⟨(R Z2837 u103 103),(R Z6620 u104 104),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z551,Z3868,(R Z7713 u28 28),Z551⟩,⟨Z1553,Z5230,Z1553,Z1553⟩,⟨(R u109 Z2328 109),Z5853,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2998,(R (R Z6807 u28 28) u68 68),Z2998,Z2998⟩⟩,⟨⟨Z957,Z4196,Z957,Z957⟩,⟨Z1821,Z5383,Z1821,Z1821⟩,⟨(R u49 Z2523 49),(R (R Z6128 u28 28) u71 71),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u128 Z3097 128),(R Z7003 u70 70),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R Z1170 u24 24),(R (R Z5059 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z2002 39),Z5531,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2671,(R Z6420 u104 104),Z2671,Z2671⟩,⟨Z3359,(R Z7207 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3726,(R Z7544 u104 104),(R u12 Z156 12)⟩,⟨Z1412,(R (R Z5151 u14 14) u78 78),Z1412,Z1412⟩,⟨(R u12 Z2251 12),(R Z5744 u96 96),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u88 Z2873 88),Z6680,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z4123 u14 14) u78 78),Z7735,(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1595 93),Z5276,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5946,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3026,(R (R Z6837 u28 28) u68 68),Z3026,Z3026⟩⟩,⟨⟨Z992,(R Z4328 u96 96),Z992,Z992⟩,⟨Z1837,Z5410,Z1837,Z1837⟩,⟨(R u113 Z2555 113),(R Z6192 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3183,(R (R Z7060 u71 71) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u88 Z1240 88),(R (R Z5078 u14 14) u78 78),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u109 Z2121 109),Z5569,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2734,(R (R Z6504 u28 28) u104 104),Z2734,Z2734⟩,⟨Z3491,(R Z7266 u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R Z7349 u28 28),(R u65 Z19 65)⟩,⟨Z1335,(R (R Z5100 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2178,Z5615,Z2178,Z2178⟩,⟨Z2777,Z6548,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z440 65),Z3793,Z7602,(R u65 Z440 65)⟩,⟨(R u29 Z1478 29),(R (R Z5179 u14 14) u78 78),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2285,Z5781,Z2285,Z2285⟩,⟨Z2958,(R (R Z6741 u68 68) u71 71),Z2958,Z2958⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4151 u14 14) u78 78),(R Z7800 u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1736,(R Z5329 u96 96),Z1736,Z1736⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6004 u68 68),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3050,(R Z6869 u68 68),Z3050,Z3050⟩⟩,⟨⟨(R u29 Z1057 29),Z4556,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1930,(R Z5461 u96 96),Z1930,Z1930⟩,⟨(R u113 Z2612 113),Z6282,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R u128 Z3295 128),(R (R Z7122 u28 28) u71 71),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,Z7491,(R u1 Z38 1)⟩,⟨Z1357,(R (R Z5118 u14 14) u78 78),Z1357,Z1357⟩,⟨Z2210,Z5671,Z2210,Z2210⟩,⟨(R u39 Z2797 39),Z6588,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R Z509 u76 76),Z3847,(R Z7699 u28 28),(R Z509 u76 76)⟩,⟨(R u93 Z1499 93),Z5198,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2315 109),Z5814,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2986,(R Z6774 u68 68),Z2986,Z2986⟩⟩,⟨⟨Z927,(R (R Z4175 u14 14) u78 78),Z7834,Z927⟩,⟨Z1789,(R Z5368 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2508 113),(R Z6064 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 Z3085 128),(R Z6950 u70 70),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u88 Z1125 88),Z4652,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u39 Z1983 39),Z5501,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2649,Z6386,Z2649,Z2649⟩,⟨Z3320,(R Z7152 u71 71),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3688,(R Z7523 u104 104),(R u1 Z92 1)⟩,⟨Z1394,(R (R Z5136 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2239,(R Z5721 u96 96),Z2239,Z2239⟩,⟨Z2841,Z6634,Z2841,Z2841⟩⟩,⟨⟨Z557,Z3876,(R Z7718 u28 28),Z557⟩,⟨(R u29 Z1557 29),Z5242,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2332 45),Z5859,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3003,(R Z6811 u68 68),Z3003,Z3003⟩⟩,⟨⟨Z967,Z4238,Z967,Z967⟩,⟨Z1825,Z5387,Z1825,Z1825⟩,⟨(R u49 Z2527 49),(R (R Z6138 u71 71) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7012 u70 70) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u88 Z1175 88),(R (R Z5063 u14 14) u78 78),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u39 Z2035 39),(R Z5537 u96 96),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2677,Z6428,Z2677,Z2677⟩,⟨Z3378,Z7220,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3738,Z7553,(R (R Z244 u70 70) u71 71)⟩,⟨Z1454,(R (R Z5155 u14 14) u78 78),Z1454,Z1454⟩,⟨(R u12 Z2257 12),(R Z5748 u96 96),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u128 (R u88 Z2881 88) 128),Z6692,(R u128 (R u88 Z2881 88) 128),(R u128 (R u88 Z2881 88) 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4131 u14 14) u78 78),Z7749,(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5293,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2394 45),(R (R Z5960 u68 68) u71 71),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3031,(R Z6842 u68 68),Z3031,Z3031⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z4366,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1847,Z5414,Z1847,Z1847⟩,⟨Z2574,Z6210,Z2574,Z2574⟩,⟨(R u128 Z3199 128),(R (R Z7084 u28 28) u71 71),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z1254,(R (R Z5083 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2136,Z5574,Z2136,Z2136⟩,⟨Z2745,(R Z6512 u28 28),Z2745,Z2745⟩,⟨Z3500,Z7274,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,Z7363,(R u65 Z23 65)⟩,⟨Z1344,(R (R (R Z5104 u14 14) u78 78) u96 96),Z1344,Z1344⟩,⟨Z2183,Z5637,Z2183,Z2183⟩,⟨Z2781,Z6556,Z2781,Z2781⟩⟩,⟨⟨Z455,Z3800,(R Z7609 u104 104),Z455⟩,⟨(R u93 Z1486 93),(R (R Z5183 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2293 u76 76),Z5788,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2964,(R Z6751 u68 68),Z2964,Z2964⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4156 u14 14) u78 78),(R Z7805 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1752,Z5336,Z1752,Z1752⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6012 u68 68),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3055,(R (R Z6887 u70 70) u71 71),Z3055,Z3055⟩⟩,⟨⟨(R u93 Z1082 93),Z4568,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1941,Z5472,Z1941,Z1941⟩,⟨(R u113 Z2616 113),(R Z6358 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R u128 Z3302 128),(R Z7133 u71 71),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z7496,(R u1 Z42 1)⟩,⟨Z1375,(R (R Z5123 u14 14) u78 78),Z1375,Z1375⟩,⟨Z2214,Z5694,Z2214,Z2214⟩,⟨(R u39 Z2807 39),(R Z6602 u104 104),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u12 Z513 12),Z3855,(R Z7703 u28 28),(R u12 Z513 12)⟩,⟨(R u29 Z1504 29),Z5205,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2319 109),Z5839,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2990,(R Z6796 u68 68),Z2990,Z2990⟩⟩,⟨⟨Z933,(R (R Z4180 u14 14) u78 78),Z7846,Z933⟩,⟨(R Z1812 u103 103),Z5373,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2512 113),(R Z6080 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u128 Z3089 128),(R Z6955 u70 70),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u88 Z1136 88),Z4674,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u39 Z1987 39),Z5507,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2653,Z6394,Z2653,Z2653⟩,⟨Z3333,(R Z7168 u71 71),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3708,Z7533,(R u1 Z102 1)⟩,⟨Z1402,(R (R (R Z5141 u14 14) u78 78) u96 96),Z1402,Z1402⟩,⟨Z2243,(R Z5733 u96 96),Z2243,Z2243⟩,⟨(R (R Z2862 u24 24) u64 64),Z6654,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z561 u76 76),Z3880,(R Z7723 u28 28),(R Z561 u76 76)⟩,⟨(R u29 Z1567 29),(R Z5262 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2356 109),Z5866,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3011,(R (R Z6829 u28 28) u68 68),Z3011,Z3011⟩⟩,⟨⟨Z980,Z4276,Z980,Z980⟩,⟨Z1829,Z5399,Z1829,Z1829⟩,⟨(R u49 Z2531 49),(R Z6154 u71 71),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7023 u70 70),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u88 Z1183 88),(R (R Z5068 u14 14) u78 78),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2044,Z5545,Z2044,Z2044⟩,⟨Z2681,Z6436,Z2681,Z2681⟩,⟨Z3436,(R Z7239 u28 28),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u14 14),Z3758,(R (R Z7580 u28 28) u104 104),(R (R Z271 u8 8) u14 14)⟩,⟨(R Z1463 u76 76),(R (R Z5160 u14 14) u78 78),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u12 Z2261 12),Z5759,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u49 Z2901 49),(R (R Z6714 u68 68) u70 70),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4136 u14 14) u78 78),(R Z7770 u104 104),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5303,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2398 45),(R Z5976 u68 68),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3035,(R Z6850 u68 68),Z3035,Z3035⟩⟩,⟨⟨(R u88 Z1022 88),Z4490,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5432 u96 96),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2578 49),Z6224,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3229,(R Z7088 u71 71),Z3229,Z3229⟩⟩,⟨⟨(R u93 Z1286 93),(R (R Z5087 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,Z5578,Z2151,Z2151⟩,⟨Z2752,(R Z6518 u28 28),Z2752,Z2752⟩,⟨Z3512,(R Z7309 u28 28),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R Z7372 u104 104),(R u65 Z27 65)⟩,⟨Z1348,(R (R Z5109 u14 14) u78 78),Z1348,Z1348⟩,⟨Z2187,(R Z5658 u96 96),Z2187,Z2187⟩,⟨Z2785,(R Z6572 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u12 Z473 12),Z3823,Z7619,(R u12 Z473 12)⟩,⟨(R u93 Z1490 93),(R (R Z5187 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),Z5803,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2970,(R Z6757 u68 68),Z2970,Z2970⟩⟩,⟨⟨Z904,(R (R Z4166 u14 14) u78 78),Z7818,Z904⟩,⟨Z1757,Z5342,Z1757,Z1757⟩,⟨(R u49 Z2493 49),(R Z6020 u68 68),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z6895 u70 70) u71 71),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z1095,Z4586,Z1095,Z1095⟩,⟨Z1956,Z5480,Z1956,Z1956⟩,⟨Z2633,Z6368,Z2633,Z2633⟩,⟨(R u128 (R Z3312 u96 96) 128),(R Z7140 u71 71),(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R Z7513 u28 28),(R u65 Z69 65)⟩,⟨(R Z1383 u28 28),(R (R (R Z5127 u14 14) u78 78) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2225,(R Z5710 u96 96),Z2225,Z2225⟩,⟨Z2831,(R Z6610 u104 104),Z2831,Z2831⟩⟩,⟨⟨(R u12 Z522 12),Z3860,(R (R Z7708 u28 28) u104 104),(R u12 Z522 12)⟩,⟨(R u93 Z1531 93),Z5217,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2323 109),Z5844,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2994,(R Z6800 u68 68),Z2994,Z2994⟩⟩,⟨⟨Z942,(R (R Z4186 u14 14) u78 78),Z942,Z942⟩,⟨(R Z1817 u103 103),Z5378,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2516 113),(R Z6092 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3093,(R (R (R Z6984 u28 28) u70 70) u104 104),Z3093,Z3093⟩⟩,⟨⟨Z1161,Z4716,Z1161,Z1161⟩,⟨(R u39 Z1997 39),Z5523,(R u39 Z1997 39),(R u39 Z1997 39)⟩,⟨Z2662,Z6412,Z2662,Z2662⟩,⟨Z3351,Z7183,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,(R Z7540 u104 104),(R u65 Z129 65)⟩,⟨Z1408,(R (R (R Z5145 u14 14) u78 78) u96 96),Z1408,Z1408⟩,⟨Z2247,(R Z5738 u96 96),Z2247,Z2247⟩,⟨Z2867,Z6664,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z567 12),Z3884,(R Z7728 u28 28),(R u12 Z567 12)⟩,⟨(R u93 Z1591 93),Z5272,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2361 109),(R Z5910 u28 28),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3019,(R (R Z6833 u28 28) u68 68),Z3019,Z3019⟩⟩,⟨⟨Z985,Z4300,Z985,Z985⟩,⟨Z1833,Z5403,Z1833,Z1833⟩,⟨(R u113 Z2551 113),Z6170,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3179 u64 64),(R Z7046 u71 71),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R (R Z5072 u14 14) u78 78),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u45 Z2084 45),Z5554,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2714 113),(R Z6496 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3465,(R Z7244 u28 28),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u39 Z320 39),Z3762,(R Z7584 u28 28),(R u39 Z320 39)⟩,⟨(R u29 Z1470 29),(R (R Z5164 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2270,Z5773,Z2270,Z2270⟩,⟨(R u113 Z2933 113),(R (R (R Z6723 u68 68) u70 70) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4142 u14 14) u78 78),Z7778,(R u80 Z756 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5309,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2421 109),(R (R Z5988 u28 28) u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3042,(R (R Z6857 u68 68) u104 104),Z3042,Z3042⟩⟩,⟨⟨Z1030,(R Z4516 u96 96),Z1030,Z1030⟩,⟨(R (R Z1870 u68 68) u104 104),Z5452,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u49 Z2588 49),(R Z6252 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R Z3235 u64 64),(R (R Z7096 u28 28) u71 71),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1304,(R (R (R Z5091 u14 14) u78 78) u96 96),Z1304,Z1304⟩,⟨Z2159,Z5584,Z2159,Z2159⟩,⟨Z2763,(R Z6526 u28 28),Z2763,Z2763⟩,⟨Z3540,Z7315,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3570,(R Z7346 u28 28),(R u1 Z8 1)⟩,⟨(R Z1328 u28 28),(R (R Z5097 u14 14) u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2171,(R Z5606 u96 96),Z2171,Z2171⟩,⟨Z2774,(R Z6540 u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z415 1),Z3771,(R Z7597 u104 104),(R u1 Z415 1)⟩,⟨(R u29 Z1475 29),(R (R Z5176 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2279,Z5778,Z2279,Z2279⟩,⟨Z2947,(R (R Z6738 u68 68) u71 71),Z2947,Z2947⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4147 u14 14) u78 78) u96 96),(R Z7797 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1733,Z5318,Z1733,Z1733⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5998 u68 68) u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3047,(R Z6864 u68 68),Z3047,Z3047⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4540 u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z1917 109),(R Z5458 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2603 113),Z6274,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R u128 Z3291 128),(R Z7103 u71 71),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z7389,Z35⟩,⟨Z1354,(R (R Z5114 u14 14) u78 78),Z1354,Z1354⟩,⟨Z2199,Z5668,Z2199,Z2199⟩,⟨Z2791,Z6582,Z2791,Z2791⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3842,(R Z7692 u28 28),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1495 93),(R (R Z5192 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2312 45),Z5810,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2982,(R (R Z6771 u68 68) u104 104),Z2982,Z2982⟩⟩,⟨⟨Z920,(R (R Z4171 u14 14) u78 78),Z7825,Z920⟩,⟨Z1763,(R Z5363 u96 96),Z1763,Z1763⟩,⟨(R u49 Z2505 49),(R Z6052 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3082,(R Z6925 u70 70),Z3082,Z3082⟩⟩,⟨⟨(R Z1119 u24 24),Z4616,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5496,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2646,Z6380,Z2646,Z2646⟩,⟨Z3317,(R (R Z7147 u71 71) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3680,(R Z7518 u28 28),(R u1 Z89 1)⟩,⟨Z1389,(R (R Z5133 u14 14) u78 78),Z1389,Z1389⟩,⟨Z2236,(R Z5716 u96 96),Z2236,Z2236⟩,⟨(R Z2838 u103 103),(R Z6624 u104 104),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z554,Z3873,(R Z7714 u28 28),Z554⟩,⟨(R u29 Z1554 29),Z5231,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2329,Z5854,Z2329,Z2329⟩,⟨Z2999,(R Z6808 u68 68),Z2999,Z2999⟩⟩,⟨⟨Z959,Z4198,Z959,Z959⟩,⟨Z1822,Z5384,Z1822,Z1822⟩,⟨(R u49 Z2524 49),(R Z6132 u71 71),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3098,(R Z7005 u70 70),Z3098,Z3098⟩⟩,⟨⟨(R Z1171 u24 24),(R (R Z5060 u14 14) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z2031 39),(R Z5532 u96 96),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2674,Z6422,Z2674,Z2674⟩,⟨Z3372,Z7209,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3729,Z7546,(R u12 Z161 12)⟩,⟨Z1441,(R (R Z5152 u14 14) u78 78),Z1441,Z1441⟩,⟨(R u12 Z2252 12),(R Z5745 u96 96),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u128 (R u88 Z2875 88) 128),Z6682,(R u128 (R u88 Z2875 88) 128),(R u128 (R u88 Z2875 88) 128)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z4126 u14 14) u78 78),(R Z7741 u104 104),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R Z1604 u96 96),Z5280,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u45 Z2385 45),(R (R Z5954 u68 68) u70 70),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3028,(R Z6839 u68 68),Z3028,Z3028⟩⟩,⟨⟨Z993,Z4336,Z993,Z993⟩,⟨Z1838,Z5411,Z1838,Z1838⟩,⟨(R u113 Z2556 113),(R Z6202 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u128 Z3195 128),(R Z7061 u71 71),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R (R Z5079 u14 14) u78 78),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u109 Z2122 109),Z5571,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2736,(R Z6506 u28 28),Z2736,Z2736⟩,⟨Z3493,(R Z7267 u104 104),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,Z7355,(R u65 Z20 65)⟩,⟨Z1336,(R (R Z5101 u14 14) u78 78),Z1336,Z1336⟩,⟨Z2179,Z5620,Z2179,Z2179⟩,⟨Z2778,Z6550,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z441 65),Z3794,(R Z7605 u104 104),(R u65 Z441 65)⟩,⟨(R u29 Z1483 29),(R (R Z5180 u14 14) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2290 u76 76),Z5782,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2959,(R (R Z6742 u68 68) u71 71),Z2959,Z2959⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4152 u14 14) u78 78),(R Z7801 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1749,Z5330,Z1749,Z1749⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6006 u68 68),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3051,(R Z6870 u68 68),Z3051,Z3051⟩⟩,⟨⟨(R u93 Z1070 93),Z4563,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1936,(R Z5463 u96 96),Z1936,Z1936⟩,⟨(R u113 Z2613 113),Z6286,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R u128 Z3296 128),(R (R Z7124 u28 28) u71 71),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,Z7492,(R u1 Z39 1)⟩,⟨Z1358,(R (R Z5120 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2211,Z5675,Z2211,Z2211⟩,⟨(R u39 Z2801 39),Z6592,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z510 u78 78),Z3848,(R Z7700 u28 28),(R Z510 u78 78)⟩,⟨Z1500,Z5199,Z1500,Z1500⟩,⟨(R u109 Z2316 109),Z5815,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2987,(R Z6775 u68 68),Z2987,Z2987⟩⟩,⟨⟨Z930,(R (R Z4176 u14 14) u78 78),Z7835,Z930⟩,⟨Z1799,(R Z5369 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2509 113),(R (R Z6072 u70 70) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3086,(R (R Z6951 u70 70) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z1128,Z4664,Z1128,Z1128⟩,⟨(R u39 Z1984 39),Z5502,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2650,Z6388,Z2650,Z2650⟩,⟨Z3325,(R Z7154 u71 71),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3690,Z7528,(R u1 Z99 1)⟩,⟨Z1395,(R (R Z5137 u14 14) u78 78),Z1395,Z1395⟩,⟨Z2240,(R Z5722 u96 96),Z2240,Z2240⟩,⟨Z2843,Z6636,Z2843,Z2843⟩⟩,⟨⟨Z558,Z3877,(R Z7719 u28 28),Z558⟩,⟨(R u29 Z1564 29),Z5248,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2334 45),Z5863,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3005,(R Z6812 u68 68),Z3005,Z3005⟩⟩,⟨⟨Z969,Z4240,Z969,Z969⟩,⟨Z1826,Z5388,Z1826,Z1826⟩,⟨(R u49 Z2528 49),(R (R Z6140 u71 71) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7016 u70 70),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u88 Z1178 88),(R (R Z5064 u14 14) u78 78),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u39 Z2036 39),(R Z5538 u96 96),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2678,Z6430,Z2678,Z2678⟩,⟨Z3380,Z7221,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),Z3739,Z7559,(R (R Z268 u8 8) u14 14)⟩,⟨(R (R Z1460 u76 76) u96 96),(R (R Z5156 u14 14) u78 78),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u12 Z2258 12),(R Z5749 u96 96),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u128 (R u88 Z2884 88) 128),Z6694,(R u128 (R u88 Z2884 88) 128),(R u128 (R u88 Z2884 88) 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4132 u14 14) u78 78),Z7750,(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5300,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2395 45),(R Z5962 u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3032,(R Z6845 u68 68),Z3032,Z3032⟩⟩,⟨⟨(R u88 Z1016 88),(R Z4378 u96 96),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1852,Z5415,Z1852,Z1852⟩,⟨Z2575,Z6212,Z2575,Z2575⟩,⟨Z3209,(R Z7085 u71 71),Z3209,Z3209⟩⟩,⟨⟨(R u29 Z1255 29),(R (R Z5084 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2144,Z5575,Z2144,Z2144⟩,⟨Z2748,(R Z6513 u28 28),Z2748,Z2748⟩,⟨Z3503,Z7279,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,Z7364,(R u65 Z24 65)⟩,⟨Z1345,(R (R Z5105 u14 14) u78 78),Z1345,Z1345⟩,⟨Z2184,Z5645,Z2184,Z2184⟩,⟨Z2782,Z6560,Z2782,Z2782⟩⟩,⟨⟨Z459,Z3811,Z7612,Z459⟩,⟨(R u93 Z1487 93),(R (R Z5184 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2294 u76 76),Z5798,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2965,(R (R Z6753 u28 28) u68 68),Z2965,Z2965⟩⟩,⟨⟨Z883,(R (R Z4162 u14 14) u78 78),(R Z7809 u104 104),Z883⟩,⟨Z1753,Z5337,Z1753,Z1753⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6014 u68 68),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3060,(R (R Z6888 u70 70) u71 71),Z3060,Z3060⟩⟩,⟨⟨(R u93 Z1083 93),Z4574,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1943,Z5474,Z1943,Z1943⟩,⟨(R u113 Z2617 113),(R Z6360 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R u128 Z3304 128),(R (R Z7137 u71 71) u104 104),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,Z7497,(R u1 Z43 1)⟩,⟨Z1378,(R (R Z5124 u14 14) u78 78),Z1378,Z1378⟩,⟨Z2219,Z5695,Z2219,Z2219⟩,⟨Z2818,(R Z6603 u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u12 Z516 12),Z3856,(R (R Z7705 u28 28) u104 104),(R u12 Z516 12)⟩,⟨(R u29 Z1505 29),Z5207,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2320 109),Z5840,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2991,(R Z6797 u68 68),Z2991,Z2991⟩⟩,⟨⟨Z934,(R (R Z4182 u14 14) u78 78),Z934,Z934⟩,⟨(R Z1813 u103 103),Z5375,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2513 113),(R Z6082 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u128 Z3090 128),(R (R Z6960 u28 28) u70 70),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z1139,Z4684,Z1139,Z1139⟩,⟨(R u39 Z1993 39),Z5508,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2654,Z6396,Z2654,Z2654⟩,⟨Z3335,Z7175,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3710,Z7535,(R u1 Z103 1)⟩,⟨Z1403,(R (R (R Z5142 u14 14) u78 78) u96 96),Z1403,Z1403⟩,⟨Z2244,(R Z5734 u96 96),Z2244,Z2244⟩,⟨(R (R Z2864 u24 24) u64 64),Z6656,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z562 u76 76),Z3881,(R Z7724 u28 28),(R Z562 u76 76)⟩,⟨(R u29 Z1568 29),(R Z5263 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2357 109),Z5867,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3012,(R (R Z6830 u28 28) u68 68),Z3012,Z3012⟩⟩,⟨⟨Z981,Z4277,Z981,Z981⟩,⟨Z1830,Z5400,Z1830,Z1830⟩,⟨(R u49 Z2532 49),(R Z6156 u71 71),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7029 u70 70),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z1200 u71 71),(R (R Z5069 u14 14) u78 78),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2047,Z5546,Z2047,Z2047⟩,⟨(R u49 Z2682 49),Z6440,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3460,(R (R Z7240 u28 28) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u14 14),Z3759,(R Z7581 u28 28),(R (R Z273 u8 8) u14 14)⟩,⟨(R (R Z1464 u76 76) u96 96),(R (R Z5161 u14 14) u78 78),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u12 Z2262 12),Z5768,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u113 Z2921 113),(R (R Z6717 u68 68) u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4138 u14 14) u78 78),(R Z7771 u104 104),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5305,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2409 109),(R Z5978 u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3037,(R Z6852 u68 68),Z3037,Z3037⟩⟩,⟨⟨Z1024,Z4492,Z1024,Z1024⟩,⟨(R (R Z1867 u68 68) u104 104),Z5438,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u49 Z2579 49),Z6228,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3232 u64 64),(R Z7089 u71 71),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u93 Z1287 93),(R (R Z5088 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2152,Z5579,Z2152,Z2152⟩,⟨Z2754,(R Z6520 u28 28),Z2754,Z2754⟩,⟨Z3528,Z7311,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3616,(R Z7374 u104 104),(R u65 Z29 65)⟩,⟨Z1349,(R (R Z5110 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2188,(R Z5659 u96 96),Z2188,Z2188⟩,⟨Z2786,Z6574,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z474 12),Z3826,Z7625,(R u12 Z474 12)⟩,⟨(R u93 Z1491 93),(R (R Z5188 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2300 45),Z5805,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2975,(R Z6758 u68 68),Z2975,Z2975⟩⟩,⟨⟨Z905,(R (R Z4167 u14 14) u78 78),Z7819,Z905⟩,⟨Z1759,Z5347,Z1759,Z1759⟩,⟨(R u49 Z2494 49),(R Z6022 u68 68),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z6897 u70 70) u71 71),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z1114,Z4587,Z1114,Z1114⟩,⟨Z1967,Z5488,Z1967,Z1967⟩,⟨Z2640,(R Z6370 u104 104),Z2640,Z2640⟩,⟨(R u128 (R Z3313 u96 96) 128),(R Z7141 u71 71),(R u128 (R Z3313 u96 96) 128),(R u128 (R Z3313 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3660,(R (R Z7514 u28 28) u104 104),(R u65 Z70 65)⟩,⟨(R Z1384 u28 28),(R (R Z5128 u14 14) u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2230,(R Z5711 u96 96),Z2230,Z2230⟩,⟨(R Z2834 u103 103),(R Z6612 u104 104),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z524,Z3861,(R (R Z7709 u28 28) u104 104),Z524⟩,⟨(R u93 Z1533 93),Z5219,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2324 109),Z5845,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2995,(R Z6801 u68 68),Z2995,Z2995⟩⟩,⟨⟨Z943,(R (R Z4187 u14 14) u78 78),Z943,Z943⟩,⟨Z1818,Z5379,Z1818,Z1818⟩,⟨(R u113 Z2517 113),(R Z6114 u71 71),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3094,(R (R Z6987 u28 28) u70 70),Z3094,Z3094⟩⟩,⟨⟨Z1165,Z4726,Z1165,Z1165⟩,⟨(R u39 Z1998 39),Z5527,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2663,Z6414,Z2663,Z2663⟩,⟨Z3352,Z7202,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R Z7541 u104 104),(R u65 Z130 65)⟩,⟨Z1409,(R (R (R Z5146 u14 14) u78 78) u96 96),Z1409,Z1409⟩,⟨Z2248,(R Z5739 u96 96),Z2248,Z2248⟩,⟨(R u128 Z2868 128),Z6668,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u12 Z569 12),Z3885,(R Z7730 u28 28),(R u12 Z569 12)⟩,⟨(R u93 Z1592 93),Z5273,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2363 109),(R Z5922 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3020,(R (R Z6834 u28 28) u68 68),Z3020,Z3020⟩⟩,⟨⟨Z986,Z4304,Z986,Z986⟩,⟨Z1834,Z5405,Z1834,Z1834⟩,⟨(R u113 Z2552 113),Z6178,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3180 u64 64),(R Z7047 u71 71),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u88 Z1234 88),(R (R Z5073 u14 14) u78 78),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u109 Z2110 109),Z5556,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2719 113),(R Z6498 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3467,(R Z7245 u28 28),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3763,(R Z7585 u28 28),(R Z321 u8 8)⟩,⟨(R u29 Z1471 29),(R (R Z5172 u14 14) u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2271,Z5774,Z2271,Z2271⟩,⟨(R u113 Z2934 113),(R (R Z6725 u68 68) u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4143 u14 14) u78 78),Z7782,(R u80 Z757 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5310,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2424 109),(R Z5990 u68 68),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3043,(R (R Z6858 u68 68) u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u88 Z1033 88),(R Z4520 u96 96),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1871,Z5453,Z1871,Z1871⟩,⟨(R u49 Z2589 49),Z6254,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R u128 Z3242 128),(R Z7097 u71 71),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z1307,(R (R Z5092 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2160,Z5585,Z2160,Z2160⟩,⟨Z2768,(R Z6528 u28 28),Z2768,Z2768⟩,⟨Z3542,Z7325,Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32341 ok32341)
