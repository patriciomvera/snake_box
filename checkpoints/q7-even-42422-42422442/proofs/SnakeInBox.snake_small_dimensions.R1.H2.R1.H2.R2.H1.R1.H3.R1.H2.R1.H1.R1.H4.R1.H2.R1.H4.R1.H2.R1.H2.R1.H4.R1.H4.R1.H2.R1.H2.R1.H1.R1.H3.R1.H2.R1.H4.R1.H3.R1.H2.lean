import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s17959 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 131951059927056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288702993) (lf 1144014369366540342) (lf 3288702993) (lf 3288702993)) (lf 7047258181) (lf 3342711)) (node (node (lf 112709673787531) (lf 112160655638556) (lf 112709673787531) (lf 112709673787531)) (node (lf 1564843) (lf 1144046255204073556) (lf 1564843) (lf 1564843)) (lf 140203907735727) (lf 878296495940796446)) (node (node (lf 10671546503) (lf 9298077834343338311710) (lf 10671546503) (lf 10671546503)) (node (lf 13356253318) (lf 8707800026287440527368) (lf 13356253318) (lf 13356253318)) (lf 70926889558125) (lf 131954482479176)) (node (node (lf 7046750245) (lf 9372080991117006307372) (lf 7046750245) (lf 7046750245)) (node (lf 12618104422856248672326) (lf 8560172045895129923620) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3424565) (lf 8855139796094808195088))) (node (node (node (lf 2483134469) (lf 6715326497336932417564) (lf 2483134469) (lf 2483134469)) (node (lf 8929043885775664726162) (lf 1144026463994478664) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 15638257863) (lf 3506559)) (node (node (lf 1171471) (lf 85768350122012) (lf 1171471) (lf 1171471)) (node (lf 12685058205) (lf 747687700647411739) (lf 12685058205) (lf 12685058205)) (lf 111225898279995991999184944) (lf 1080950779503992862)) (node (node (lf 1286173) (lf 1144001175227121694) (lf 1286173) (lf 1286173)) (node (lf 12175328511995280900106) (lf 8560226075896518934540) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 1148555360443678910) (lf 786499)) (node (node (lf 3154485291) (lf 9298077843139431333934) (lf 3154485291) (lf 3154485291)) (node (lf 1827027) (lf 8781713118765142343716) (lf 1827027) (lf 1827027)) (lf 3293509) (lf 774698305577123856))) (node (node (node (lf 4764917767) (lf 9297933718055750565916) (lf 4764917767) (lf 4764917767)) (node (lf 1499191) (lf 112155958083660) (lf 1499191) (lf 1499191)) (lf 15906726059) (lf 107212048072720)) (node (node (lf 5435957263) (lf 9297933719155262193694) (lf 5435957263) (lf 5435957263)) (node (lf 12819292335) (lf 936856480001851419) (lf 12819292335) (lf 12819292335)) (lf 16443662515) (lf 11544059948)) (node (node (lf 8191210140077751713934) (lf 810742495758942252) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 130306155323595) (lf 7231862348601457147924) (lf 130306155323595) (lf 130306155323595)) (lf 3195149) (lf 139646433132611)) (node (node (lf 103915728511141) (lf 819754093865517108) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832738461) (lf 1062940780115361830) (lf 14832738461) (lf 14832738461)) (lf 3359063) (lf 6715425569931664982032))) (node (node (node (lf 79174032212100) (lf 810733701276532764) (lf 79174032212100) (lf 79174032212100)) (node (lf 171527639580724) (lf 16107044948) (lf 171527639580724) (lf 171527639580724)) (lf 139104127590573) (lf 878301993364799516)) (node (node (lf 14161191059) (lf 810734800788160542) (lf 14161191059) (lf 14161191059)) (node (lf 1630403) (lf 8707601867903835865096) (lf 1630403) (lf 1630403)) (lf 13798732086116386390070) (lf 12080144436)) (node (node (lf 6778363941) (lf 918828888426643500) (lf 6778363941) (lf 6778363941)) (node (lf 53331750395921) (lf 7674593222366639472676) (lf 53331750395921) (lf 53331750395921)) (lf 3473695) (lf 1144046257687216240)) (node (node (lf 91277957943850287122137102) (lf 131953475846196) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 106994141370981130044981282) (lf 936856483223175236) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260771) (lf 9371765723749927010320)))) (node (node (node (node (lf 1335429) (lf 1080943082922999824) (lf 1335429) (lf 1335429)) (node (lf 16174686383) (lf 12214599734) (lf 16174686383) (lf 16174686383)) (lf 15638241445) (lf 3375485)) (node (node (lf 112709673787525) (lf 8855355975473992138780) (lf 112709673787525) (lf 112709673787525)) (node (lf 1548349) (lf 1144046255204073558) (lf 1548349) (lf 1548349)) (lf 9372026984762366017710) (lf 810734798842003486)) (node (node (lf 819742003734659206) (lf 10603986974) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 44535120453701) (lf 8781713103371979554824) (lf 44535120453701) (lf 44535120453701)) (lf 114852565098911132447113276) (lf 13691805772)) (node (node (lf 7046897703) (lf 819750794525327406) (lf 7046897703) (lf 7046897703)) (node (lf 778333) (lf 8560181053094384680996) (lf 778333) (lf 778333)) (lf 3424567) (lf 6420178585559972954128))) (node (node (node (lf 11074084997) (lf 711654508803112988) (lf 11074084997) (lf 11074084997)) (node (lf 64324987412517) (lf 131948912312392) (lf 64324987412517) (lf 64324987412517)) (lf 16577781959) (lf 878288798419763216)) (node (node (lf 9961376916589078724614) (lf 1080949679992864796) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16980091037) (lf 891802894427799588) (lf 16980091037) (lf 16980091037)) (lf 132507192107185) (lf 1134996726899245086)) (node (node (lf 846763051944411276) (lf 9298239963929923944478) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 44535388921925) (lf 6051207674188580175886) (lf 44535388921925) (lf 44535388921925)) (lf 70927023841393) (lf 16107724912)) (node (node (lf 8633859947400709554314) (lf 11677728814) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9224371956932425629850) (lf 8781442903887011250214) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3293511) (lf 8855211853688846254096))) (node (node (node (lf 11208302727) (lf 95667980976156) (lf 11208302727) (lf 11208302727)) (node (lf 65424633258023) (lf 1144026463994544204) (lf 65424633258023) (lf 65424633258023)) (lf 68727060930637) (lf 1080971122617221136)) (node (node (lf 97316511015049) (lf 95668115193886) (lf 97316511015049) (lf 97316511015049)) (node (lf 17114325167) (lf 1044943973456347206) (lf 17114325167) (lf 17114325167)) (lf 68727329169461) (lf 1080971124496269356)) (node (node (lf 6509797393) (lf 8855247897879028072492) (lf 6509797393) (lf 6509797393)) (node (lf 130305886822541) (lf 6125057705276382412822) (lf 130305886822541) (lf 130305886822541)) (lf 3260687) (lf 139646433148995)) (node (node (lf 6936768500368374268044) (lf 98961684234292) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510338135) (lf 7674737344151785357360) (lf 6510338135) (lf 6510338135)) (lf 3359067) (lf 810727103401459728))) (node (node (node (lf 11476770955) (lf 819740898920677404) (lf 11476770955) (lf 11476770955)) (node (lf 499739) (lf 16107044950) (lf 499739) (lf 499739)) (lf 9298240007368015970476) (lf 10469531676)) (node (node (lf 46732801187861) (lf 7527091324072197799966) (lf 46732801187861) (lf 46732801187861)) (node (lf 46734412161093) (lf 8560036922513145774088) (lf 46734412161093) (lf 46734412161093)) (lf 17114783927) (lf 1144021519816441908)) (node (node (lf 1026919682161262724) (lf 11543511084) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 62128917192721) (lf 792723698129174564) (lf 62128917192721) (lf 62128917192721)) (lf 3260711) (lf 1144052852273938499)) (node (node (lf 131403519221903) (lf 1144013269855010868) (lf 131403519221903) (lf 131403519221903)) (node (lf 1876163) (lf 936857582734803014) (lf 1876163) (lf 1876163)) (lf 3375473) (lf 1080943082922901520)))) (node (node (node (node (lf 1335431) (lf 1134986279256850448) (lf 1335431) (lf 1335431)) (node (lf 16174686353) (lf 1080963973644025910) (lf 16174686353) (lf 16174686353)) (lf 16443547845) (lf 3473789)) (node (node (lf 112710479093893) (lf 10469687324) (lf 112710479093893) (lf 112710479093893)) (node (lf 4094009373) (lf 9372081028500401651824) (lf 4094009373) (lf 4094009373)) (lf 1144045712696983726) (lf 918841536971112478)) (node (node (lf 10067542152) (lf 86867190644766) (lf 10067542152) (lf 10067542152)) (node (lf 57729259986953) (lf 7231862344203410636812) (lf 57729259986953) (lf 57729259986953)) (lf 1139548160517701820) (lf 1080976073842098252)) (node (node (lf 7046832165) (lf 918829986596061230) (lf 7046832165) (lf 7046832165)) (node (lf 778315) (lf 8781587017975575740452) (lf 778315) (lf 778315)) (lf 3440955) (lf 86871082516496))) (node (node (node (lf 13221601413) (lf 9371657643955939688476) (lf 13221601413) (lf 13221601413)) (node (lf 93091568025198314593337364) (lf 1144046255204073544) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 7584161865) (lf 878300893047848976)) (node (node (lf 96217938911371) (lf 9372026939125384740892) (lf 96217938911371) (lf 96217938911371)) (node (lf 8523341879) (lf 1071946879522947108) (lf 8523341879) (lf 8523341879)) (lf 132507057660081) (lf 1144003926154002462)) (node (node (lf 8117414155484147122316) (lf 783720897994670124) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535388872717) (lf 7231862345302922264590) (lf 44535388872717) (lf 44535388872717)) (lf 3260675) (lf 17046683715)) (node (node (lf 90671650296583557193433100) (lf 1135002771931185198) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8389402717) (lf 91268055498790) (lf 8389402717) (lf 8389402717)) (lf 3440973) (lf 783705504831881232))) (node (node (node (lf 13355835527) (lf 9297942725255005323292) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407855638) (lf 1144026463994560588) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 68726792233005) (lf 1143993478645571600)) (node (node (lf 114910844559497) (lf 8855220868584682405918) (lf 114910844559497) (lf 114910844559497)) (node (lf 12752224432) (lf 6124958618387998687240) (lf 12752224432) (lf 12752224432)) (lf 16980549813) (lf 1144008871808360492)) (node (node (lf 352291) (lf 7527091331768779194412) (lf 352291) (lf 352291)) (node (lf 8707854109071898132620) (lf 7305649325995941199894) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3391773) (lf 138546787385411)) (node (node (lf 1433647) (lf 1144013269854912564) (lf 1433647) (lf 1433647)) (node (lf 6376054815) (lf 1062977062656868408) (lf 6376054815) (lf 6376054815)) (lf 3490139) (lf 9371756716550672252944))) (node (node (node (lf 1155085) (lf 819740900531290140) (lf 1155085) (lf 1155085)) (node (lf 417819) (lf 16912449632) (lf 417819) (lf 417819)) (lf 62129856929839) (lf 1080953531236483100)) (node (node (lf 12147925125) (lf 9297978755151535980574) (lf 12147925125) (lf 12147925125)) (node (lf 97926681115941660810297348) (lf 936823494652919816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16510779624) (lf 107214598209590)) (node (node (lf 100617059360903) (lf 94564443127852) (lf 100617059360903) (lf 100617059360903)) (node (lf 131955422757008) (lf 891802890870915108) (lf 131955422757008) (lf 131955422757008)) (lf 3440941) (lf 6420169578360718196752)) (node (node (lf 8781505959783715651726) (lf 1135006070466150452) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1892547) (lf 8781713142954398154832) (lf 1892547) (lf 1892547)) (lf 3178869) (lf 918813494458548240)))) (node (node (node (node (lf 1597579) (lf 9372080975723843518480) (lf 1597579) (lf 1597579)) (node (lf 3691405331) (lf 13690830920) (lf 3691405331) (lf 3691405331)) (lf 7449927751) (lf 3383707)) (node (node (lf 7527046280383705464964) (lf 139648446742556) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1548461) (lf 747674506507804684) (lf 1548461) (lf 1548461)) (lf 62129856913457) (lf 86867056287774)) (node (node (lf 1286299) (lf 1144001175227105310) (lf 1286299) (lf 1286299)) (node (lf 57729796874249) (lf 747674507715854348) (lf 57729796874249) (lf 57729796874249)) (lf 115457138711704186634747966) (lf 1144026468625399884)) (node (node (lf 3825606665) (lf 918829987132964910) (lf 3825606665) (lf 3825606665)) (node (lf 1827037) (lf 8707908128071660404772) (lf 1827037) (lf 1827037)) (lf 3350935) (lf 9297870661063897497616))) (node (node (node (lf 1105927) (lf 94568469331996) (lf 1105927) (lf 1105927)) (node (lf 1098981675319574692) (lf 13690994764) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1925227) (lf 10939924496)) (node (node (lf 783713206178758790) (lf 774706002963824670) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564855) (lf 891803993939427366) (lf 1564855) (lf 1564855)) (lf 1085498367650955440) (lf 878297596391964716)) (node (node (lf 855771350710796430) (lf 783720899605282860) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 100344827885064449117683724) (lf 9002749776382260445198) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 3482023) (lf 131948912214083)) (node (node (lf 90673421238057828838834188) (lf 9298239972726016966702) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6241820701) (lf 936839990548758566) (lf 6241820701) (lf 6241820701)) (lf 3391829) (lf 783705506442493968))) (node (node (node (lf 1122313) (lf 7527082315773431414812) (lf 1122313) (lf 1122313)) (node (lf 1107989974220161174) (lf 9298239989218691383372) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 139104396091621) (lf 774708756574732316)) (node (node (lf 936845489248256136) (lf 810734799177547806) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 581699) (lf 6125057697579801018376) (lf 581699) (lf 581699)) (lf 69826975260759) (lf 819754092724666420)) (node (node (lf 1400995) (lf 1080958476085690412) (lf 1400995) (lf 1400995)) (node (lf 53331750395977) (lf 6494001601647080685604) (lf 53331750395977) (lf 53331750395977)) (lf 3522845) (lf 139651063988320)) (node (node (lf 91276186993368266130636814) (lf 9298077846437966217268) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8657838175) (lf 130850474541112) (lf 8657838175) (lf 8657838175)) (lf 3473761) (lf 819734302656217104))) (node (node (node (lf 42334217707533) (lf 85768350007324) (lf 42334217707533) (lf 42334217707533)) (node (lf 1548459) (lf 139654889193596) (lf 1548459) (lf 1548459)) (lf 69826438291503) (lf 1144003926019784732)) (node (node (lf 10256632915856606773254) (lf 918821191039942686) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125357547602052) (lf 7674728314962298044424) (lf 125357547602052) (lf 125357547602052)) (lf 2089211) (lf 1135014320695902262)) (node (node (lf 1035927981061849222) (lf 1135001672419639340) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12544308438262509879364) (lf 1071946878650089508) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3408175) (lf 7526974222785304559632)) (node (node (lf 62125695688749) (lf 9372080995515052818484) (lf 62125695688749) (lf 62125695688749)) (lf 1925283) (lf 3162487) (lf 9371864802941729341456))))) (node (node (node (node (node (lf 1106053) (lf 138548129792016) (lf 1106053) (lf 1106053)) (node (lf 7583703085) (lf 918834385984782390) (lf 7583703085) (lf 7583703085)) (lf 7852564549) (lf 3449251)) (node (node (lf 95118293049483) (lf 918820091528314908) (lf 95118293049483) (lf 95118293049483)) (node (lf 1564827) (lf 1144052852273938516) (lf 1564827) (lf 1564827)) (lf 140203773485231) (lf 783715955963707422)) (node (node (lf 12282224791) (lf 9371864810638310735902) (lf 12282224791) (lf 12282224791)) (node (lf 126457193447558) (lf 936823497874341896) (lf 126457193447558) (lf 126457193447558)) (lf 114852675792889672658419804) (lf 138551552344136)) (node (node (lf 3825606695) (lf 810743595270570030) (lf 3825606695) (lf 3825606695)) (node (lf 12617996332616565440534) (lf 9002893903664964468772) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3522869) (lf 9297861653864642740240))) (node (node (node (lf 4630618117) (lf 7526983236581629083676) (lf 4630618117) (lf 4630618117)) (node (lf 1482805) (lf 786504) (lf 1482805) (lf 1482805)) (lf 15638257831) (lf 3539327)) (node (node (lf 25840603766799) (lf 1080949679992782876) (lf 25840603766799) (lf 25840603766799)) (node (lf 16980091061) (lf 747687706351681572) (lf 16980091061) (lf 16980091061)) (lf 111225344864161882050265136) (lf 1080953531370700830)) (node (node (lf 1946329101) (lf 1080950779504492574) (lf 1946329101) (lf 1946329101)) (node (lf 13758980235) (lf 8707800028486463782924) (lf 13758980235) (lf 13758980235)) (lf 1148555360443547838) (lf 1597536)) (node (node (lf 11745468587) (lf 9371864819434403758126) (lf 11745468587) (lf 11745468587)) (node (lf 1827019) (lf 1062939680603734052) (lf 1827019) (lf 1827019)) (lf 3162439) (lf 94567664025616))) (node (node (node (lf 4765048839) (lf 9371720694350722990108) (lf 4765048839) (lf 4765048839)) (node (lf 31339772698647) (lf 112156629172300) (lf 31339772698647) (lf 31339772698647)) (lf 16040943819) (lf 107212048089104)) (node (node (lf 1140957193) (lf 9371720695450234617886) (lf 1140957193) (lf 1140957193)) (node (lf 12819292319) (lf 936856482887630916) (lf 12819292319) (lf 12819292319)) (lf 2007157) (lf 94568939520044)) (node (node (lf 2080612369) (lf 7527082324569524437036) (lf 2080612369) (lf 2080612369)) (node (lf 130305886871693) (lf 7305649324896429572116) (lf 130305886871693) (lf 130305886871693)) (lf 3244301) (lf 139651063988308)) (node (node (lf 97318390243469) (lf 819754094670823476) (lf 97318390243469) (lf 97318390243469)) (node (lf 16980353181) (lf 1071947979370119206) (lf 16980353181) (lf 16980353181)) (lf 3408215) (lf 810727102596153360))) (node (node (node (lf 1006739467) (lf 8855247889082935050268) (lf 1006739467) (lf 1006739467)) (node (lf 516157) (lf 16912449620) (lf 516157) (lf 516157)) (lf 139104127393965) (lf 107212853280796)) (node (node (lf 14161207443) (lf 8855247890182446678046) (lf 14161207443) (lf 14161207443)) (node (lf 1663171) (lf 738665114269679624) (lf 1663171) (lf 1663171)) (lf 13798700558169410289718) (lf 107214464008244)) (node (node (lf 810742502000967812) (lf 9298077842039919706156) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 62127843418129) (lf 8560036937906308562980) (lf 62127843418129) (lf 62127843418129)) (lf 3490079) (lf 1144046255204073539)) (node (node (lf 105015240155303) (lf 138550545711156) (lf 105015240155303) (lf 105015240155303)) (node (lf 1892581) (lf 1044942874280263748) (lf 1892581) (lf 1892581)) (lf 3309923) (lf 918813493921644560)))) (node (node (node (node (lf 1597573) (lf 1134986279256752144) (lf 1597573) (lf 1597573)) (node (lf 132503030849681) (lf 131953610063926) (lf 132503030849681) (lf 132503030849681)) (lf 16443613413) (lf 3391869)) (node (node (lf 95118293082253) (lf 9298077833243826683932) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094074925) (lf 1144052852273938518) (lf 4094074925) (lf 4094074925)) (lf 1080995317913796782) (lf 878300893987373086)) (node (node (lf 1237141) (lf 131951999451166) (lf 1237141) (lf 1237141)) (node (lf 57729259987013) (lf 6051171644292049518604) (lf 57729259987013) (lf 57729259987013)) (lf 1139548161054703836) (lf 112155823800387)) (node (node (lf 7046750217) (lf 819750795330633774) (lf 7046750217) (lf 7046750217)) (node (lf 761931) (lf 9002902910864219226148) (lf 761931) (lf 761931)) (lf 3211577) (lf 6641539514444890226704))) (node (node (node (lf 13221568645) (lf 711654509474201628) (lf 13221568645) (lf 13221568645)) (node (lf 64325255864341) (lf 138546787385416) (lf 64325255864341) (lf 64325255864341)) (lf 16577781927) (lf 878296495001272336)) (node (node (lf 87420906365067) (lf 1134992876326617116) (lf 87420906365067) (lf 87420906365067)) (node (lf 1564735) (lf 936838892849070116) (lf 1564735) (lf 1564735)) (lf 132507192074417) (lf 1134993975838007326)) (node (node (lf 990878240020267148) (lf 9372026940224896368670) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535388921869) (lf 6125057700878335901710) (lf 44535388921869) (lf 44535388921869)) (lf 70927023841377) (lf 16912769148)) (node (node (lf 1417261) (lf 138550143057966) (lf 1417261) (lf 1417261)) (node (lf 1810525) (lf 936839987327336486) (lf 1810525) (lf 1810525)) (lf 3293515) (lf 9297933711458680799248))) (node (node (node (lf 13355786375) (lf 783712102841171996) (lf 13355786375) (lf 13355786375)) (node (lf 65424633159703) (lf 112156629188684) (lf 65424633159703) (lf 65424633159703)) (lf 68727060930605) (lf 1134986279256612880)) (node (node (lf 114910844559503) (lf 783713202218582046) (lf 114910844559503) (lf 114910844559503)) (node (lf 17114325151) (lf 1098987168514752539) (lf 17114325151) (lf 17114325151)) (lf 13724904574675183108148) (lf 1135001675037114412)) (node (node (lf 158331687895056) (lf 9297969755648862617644) (lf 158331687895056) (lf 158331687895056)) (node (lf 8707854109071898132676) (lf 6493992586751244533782) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3391763) (lf 131952334995552)) (node (node (lf 8707709976289488486564) (lf 98961818452020) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8523620447) (lf 8560226095687728234544) (lf 8523620447) (lf 8523620447)) (lf 3391835) (lf 810727104206766096))) (node (node (node (lf 13624254603) (lf 7527091322972686172188) (lf 13624254603) (lf 13624254603)) (node (lf 516139) (lf 16912449622) (lf 516139) (lf 516139)) (lf 9298226494919463764140) (lf 13087506460)) (node (node (lf 10537312403) (lf 819741999371829278) (lf 10537312403) (lf 10537312403)) (node (lf 55531042086981) (lf 8707610875103090622472) (lf 55531042086981) (lf 55531042086981)) (lf 1144050111280365750) (lf 918834384642531382)) (node (node (lf 8412526040113556504708) (lf 131952938975276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16107839692) (lf 7305703376888051138596) (lf 16107839692) (lf 16107839692)) (lf 3375401) (lf 1144052856904466556)) (node (node (lf 131403384938639) (lf 98962489655348) (lf 131403384938639) (lf 131403384938639)) (node (lf 1876131) (lf 8707908152260916215888) (lf 1876131) (lf 1876131)) (lf 3408241) (lf 1134986279256653840)))) (node (node (node (node (lf 1597575) (lf 1143993478645809168) (lf 1597575) (lf 1597575)) (node (lf 1080961229026328720) (lf 1135007169977778230) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 16443547813) (lf 3506557)) (node (node (lf 112711552966797) (lf 10469769244) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107757) (lf 747672307484549128) (lf 8389107757) (lf 8389107757)) (lf 1974385) (lf 10940039198)) (node (node (lf 237595) (lf 86867861733406) (lf 237595) (lf 237595)) (node (lf 57729796874309) (lf 7305649320498383061004) (lf 57729796874309) (lf 57729796874309)) (lf 9335178535360133824700) (lf 1135019267223158860)) (node (node (lf 3825508361) (lf 95663954657326) (lf 3825508361) (lf 3825508361)) (node (lf 778267) (lf 9002947946860493013028) (lf 778267) (lf 778267)) (lf 3473723) (lf 711647911599128592))) (node (node (node (lf 11074183301) (lf 6641602571436743295004) (lf 11074183301) (lf 11074183301)) (node (lf 134702322573461) (lf 1144052852273938504) (lf 134702322573461) (lf 134702322573461)) (lf 16175145191) (lf 878301992559493136)) (node (node (lf 96217938911367) (lf 9372080982320913285148) (lf 96217938911367) (lf 96217938911367)) (node (lf 4228243487) (lf 91263223513115) (lf 4228243487) (lf 4228243487)) (lf 132506789224625) (lf 1144001175226966046)) (node (node (lf 1302559) (lf 7527055302971760164908) (lf 1302559) (lf 1302559)) (node (lf 59928820162573) (lf 7305649321597894688782) (lf 59928820162573) (lf 59928820162573)) (lf 3293443) (lf 17047249022)) (node (node (lf 90673421238059478307651620) (lf 1080959575597514798) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510321693) (lf 7674728331454972461094) (lf 6510321693) (lf 6510321693)) (lf 3457357) (lf 7527055287578597376016))) (node (node (node (lf 11208417415) (lf 9371729701549977747484) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730988573316399126) (lf 1080976068271931468) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 139104396091627) (lf 1144021517400522768)) (node (node (lf 792713258540826760) (lf 9297942726354516951070) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1556656) (lf 8707502788712033533960) (lf 1556656) (lf 1556656)) (lf 16443547829) (lf 1144021519279570988)) (node (node (lf 417827) (lf 819749696624312364) (lf 417827) (lf 417827)) (node (lf 8707854107422429315212) (lf 7674584207470803320854) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3440925) (lf 138551552344160)) (node (node (lf 26941189316623) (lf 918833285802065972) (lf 26941189316623) (lf 26941189316623)) (node (lf 8523603999) (lf 127551939608632) (lf 8523603999) (lf 8523603999)) (lf 3318163) (lf 819734301850910736))) (node (node (node (lf 24740957888523) (lf 9297978754052024352796) (lf 24740957888523) (lf 24740957888523)) (node (lf 94905178124558540946620442) (lf 17046683744) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 62129856897071) (lf 1080971123422527516)) (node (node (lf 810733704834072708) (lf 9371765731446508404766) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 125358017388738) (lf 1044909887320424456) (lf 125358017388738) (lf 125358017388738)) (lf 1024123) (lf 100066497658934)) (node (node (lf 819750800901554310) (lf 94564443144236) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5839167571) (lf 936838887815708708) (lf 5839167571) (lf 5839167571)) (lf 3457325) (lf 6641530507245635469328)) (node (node (lf 1450033) (lf 1144013269855109172) (lf 1450033) (lf 1450033)) (node (lf 1892515) (lf 1062963869859545168) (lf 1892515) (lf 1892515)) (lf 3195253) (lf 918813495263854608)))) (node (node (node (node (lf 1597587) (lf 6346391615862070296604) (lf 1597587) (lf 1597587)) (node (lf 7717969971) (lf 112156629106760) (lf 7717969971) (lf 7717969971)) (lf 7986798663) (lf 3408255)) (node (node (lf 7527046286980976582794) (lf 85768350105628) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1548445) (lf 1098955282677194764) (lf 1548445) (lf 1548445)) (lf 70926084202577) (lf 107212987596830)) (node (node (lf 1302683) (lf 86867861749790) (lf 1302683) (lf 1302683)) (node (lf 1663051) (lf 7674593209172499939340) (lf 1663051) (lf 1663051)) (lf 115457138711704186634616894) (lf 688195)) (node (node (lf 7046897713) (lf 918829987267182638) (lf 7046897713) (lf 7046897713)) (node (lf 1810643) (lf 9003056033251550101540) (lf 1810643) (lf 1810643)) (lf 3547567) (lf 9371657637358869921808))) (node (node (node (lf 4764803079) (lf 774704903452196892) (lf 4764803079) (lf 4764803079)) (node (lf 1098981675319574676) (lf 131955086458956) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 7449976939) (lf 9664225296)) (node (node (lf 1187857) (lf 774706003098042398) (lf 1187857) (lf 1187857)) (node (lf 1564847) (lf 107756703383579) (lf 1564847) (lf 1564847)) (lf 7986913395) (lf 107213927022636)) (node (node (lf 999886538786652302) (lf 8855220876281263800364) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 100344827939109294114947084) (lf 747675607227482126) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3514795) (lf 131954482479188)) (node (node (lf 90673421238059478307602444) (lf 9372026949020989390894) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8389369933) (lf 8707908129171172032550) (lf 8389369933) (lf 8389369933)) (lf 3424597) (lf 8855220860888101011472))) (node (node (node (lf 4899086345) (lf 98966515908636) (lf 4899086345) (lf 4899086345)) (node (lf 1107986125593821334) (lf 9372026965513663807564) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 139104396091597) (lf 878296495806578716)) (node (node (lf 1543675923) (lf 7527082316872943042590) (lf 1543675923) (lf 1543675923)) (node (lf 614467) (lf 738665109437841416) (lf 614467) (lf 614467)) (lf 69826975162455) (lf 878301994975412276)) (node (node (lf 1466531) (lf 1135001672419442732) (lf 1466531) (lf 1466531)) (node (lf 62127843418185) (lf 747687701855387684) (lf 62127843418185) (lf 62127843418185)) (lf 3359007) (lf 1135039058432458864)) (node (node (lf 91277957943850287122169894) (lf 9371864822732938641460) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8657838161) (lf 7674737355146901635140) (lf 8657838161) (lf 8657838161)) (lf 3490145) (lf 819734303461523472))) (node (node (node (lf 42334217805837) (lf 1080949679992668188) (lf 42334217805837) (lf 42334217805837)) (node (lf 1548443) (lf 138546787385428) (lf 1548443) (lf 1548443)) (lf 13503521126143666995246) (lf 1144021518205829148)) (node (node (lf 10256777044238822162438) (lf 918821191174160414) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12027736542807803314182) (lf 882780302345797640) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 2056435) (lf 112163272884296)) (node (node (lf 8486322024707295297670) (lf 1144008871808598060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12544200348022960848916) (lf 90168543871012) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3457327) (lf 85771570872336)) (node (node (lf 3288719377) (lf 918834384642572342) (lf 3288719377) (lf 3288719377)) (lf 1990851) (lf 3252619) (lf 9664364560))))) (node (node (node (node (node (lf 1138821) (lf 139647641436176) (lf 1138821) (lf 1138821)) (node (lf 11879702701) (lf 8855355989767643299894) (lf 11879702701) (lf 11879702701)) (lf 15906709733) (lf 3187075)) (node (node (lf 112710479093899) (lf 918820091662532636) (lf 112710479093899) (lf 112710479093899)) (node (lf 2056383) (lf 138546787385430) (lf 2056383) (lf 2056383)) (lf 140203773452463) (lf 783713201077731358)) (node (node (lf 12282159239) (lf 10603888670) (lf 12282159239) (lf 12282159239)) (node (lf 126457193447558) (lf 8707908112678497615880) (lf 126457193447558) (lf 126457193447558)) (lf 114852675792889672658288700) (lf 139651063988296)) (node (node (lf 7046832167) (lf 98967723868206) (lf 7046832167) (lf 7046832167)) (node (lf 12618104422856248672278) (lf 9076680879959936892964) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3359031) (lf 9371648630159615164432))) (node (node (node (lf 4630683653) (lf 86871887822876) (lf 4630683653) (lf 4630683653)) (node (lf 31339638579221) (lf 16107044936) (lf 31339638579221) (lf 31339638579221)) (lf 16577847527) (lf 878287698908119056)) (node (node (lf 25840603750411) (lf 1134992876326535196) (lf 25840603750411) (lf 25840603750411)) (node (lf 12684992669) (lf 90163711868955) (lf 12684992669) (lf 12684992669)) (lf 111225898279995991998988336) (lf 1080950779504255006)) (node (node (lf 85837127663780156267462668) (lf 1134993975838244894) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1053954476615417994) (lf 936825696897597452) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1148555359906676926) (lf 16107462768)) (node (node (lf 11745452171) (lf 11677630510) (lf 11745452171) (lf 11745452171)) (node (lf 2056415) (lf 1071946879858491428) (lf 2056415) (lf 2056415)) (lf 3211591) (lf 774698306382430224))) (node (node (node (lf 9597689991) (lf 783712101901647900) (lf 9597689991) (lf 9597689991)) (node (lf 65424767508519) (lf 1080976068271833164) (lf 65424767508519) (lf 65424767508519)) (lf 9224444023324234301610) (lf 89619862126608)) (node (node (lf 5435957261) (lf 783713201413275678) (lf 5435957261) (lf 5435957261)) (node (lf 17114325175) (lf 1044942872669356059) (lf 17114325175) (lf 17114325175)) (lf 68727329415253) (lf 94564442988588)) (node (node (lf 6509813789) (lf 98967589650476) (lf 6509813789) (lf 6509813789)) (node (lf 114912724033677) (lf 7674584206371291693076) (lf 114912724033677) (lf 114912724033677)) (lf 3162383) (lf 131948912230467)) (node (node (lf 130304007577765) (lf 918833285130944564) (lf 130304007577765) (lf 130304007577765)) (node (lf 138553297830044) (lf 936845484885475376) (lf 138553297830044) (lf 138553297830044)) (lf 3424599) (lf 7527082309176361648144))) (node (node (node (lf 5033287691) (lf 9297969746852769595420) (lf 5033287691) (lf 5033287691)) (node (lf 499763) (lf 17046683732) (lf 499763) (lf 499763)) (lf 9298240007368016167084) (lf 918841536836894748)) (node (node (lf 7748434236364146507923) (lf 9297969747952281223198) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1728707) (lf 747672308692598792) (lf 1728707) (lf 1728707)) (lf 17114783987) (lf 98966986031156)) (node (node (lf 1026919682631049378) (lf 11543412780) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 62128917192777) (lf 8707610890496253411364) (lf 62128917192777) (lf 62128917192777)) (lf 3211553) (lf 1144046259834699888)) (node (node (lf 97318524477583) (lf 139650057355316) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925349) (lf 8560226107782356140102) (lf 1925349) (lf 1925349)) (lf 3285391) (lf 9664266256)))) (node (node (node (node (lf 1138823) (lf 1143993478645710864) (lf 1138823) (lf 1138823)) (node (lf 11879686289) (lf 138550679928886) (lf 11879686289) (lf 11879686289)) (lf 15906676933) (lf 3416479)) (node (node (lf 112710479126669) (lf 9371864809538799108124) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094074909) (lf 1135039055815114848) (lf 4094074909) (lf 4094074909)) (lf 1144046262788374702) (lf 819744752982736926)) (node (node (lf 1237129) (lf 138549069316126) (lf 1237129) (lf 1237129)) (node (lf 40136939708425) (lf 6051207673089068548108) (lf 40136939708425) (lf 40136939708425)) (lf 1139548161054703804) (lf 112156629106755)) (node (node (lf 3825606693) (lf 819750796135940142) (lf 3825606693) (lf 3825606693)) (node (lf 761883) (lf 8560226089090658467876) (lf 761883) (lf 761883)) (lf 3359035) (lf 6715326490739862650896))) (node (node (node (lf 10000375941) (lf 8855148809891132719132) (lf 10000375941) (lf 10000375941)) (node (lf 93089501971846011145191444) (lf 139646433230920) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 15503777959) (lf 878297594512916496)) (node (node (lf 87420906365063) (lf 1144000075715575836) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228309039) (lf 1130517866685792292) (lf 4228309039) (lf 4228309039)) (lf 132507191877809) (lf 1135014319085289502)) (node (node (lf 990895282651873428) (lf 9372080983420424912926) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 42336231399437) (lf 6493992582353198022670) (lf 42336231399437) (lf 42336231399437)) (lf 70927023743073) (lf 16912449603)) (node (node (lf 59926672416805) (lf 95663954755630) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510321749) (lf 1044926379994841126) (lf 6510321749) (lf 6510321749)) (lf 3375437) (lf 9371720687753653223440))) (node (node (node (lf 10134610055) (lf 783712103512260636) (lf 10134610055) (lf 10134610055)) (node (lf 93694038668630720082395158) (lf 1080976068271849548) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 62129722466349) (lf 1135014318145765392)) (node (node (lf 97316510998665) (lf 783713202352799774) (lf 97316510998665) (lf 97316510998665)) (node (lf 12752224432) (lf 1098992666072973339) (lf 12752224432) (lf 12752224432)) (lf 16980549875) (lf 1135001672419401772)) (node (node (lf 1297089471254331408) (lf 9371756731943835041836) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 8117504253868195217548) (lf 738672806019235862) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3277079) (lf 131954482479200)) (node (node (lf 8707709976289488486540) (lf 98962489540660) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510338079) (lf 8707800048277673082928) (lf 6510338079) (lf 6510338079)) (lf 3440987) (lf 8855247882485865283600))) (node (node (node (lf 13624270987) (lf 100066027552796) (lf 13624270987) (lf 13624270987)) (node (lf 516123) (lf 17046683734) (lf 516123) (lf 516123)) (lf 9298240007367613317292) (lf 107212853395484)) (node (node (lf 10537312389) (lf 819742000042917918) (lf 10537312389) (lf 10537312389)) (node (lf 46734412128261) (lf 747672313524437000) (lf 46734412128261) (lf 46734412128261)) (lf 2023657) (lf 12214362166)) (node (node (lf 3691372583) (lf 138550008840236) (lf 3691372583) (lf 3691372583)) (node (lf 14027423888) (lf 7674638258362913259556) (lf 14027423888) (lf 14027423888)) (lf 3375405) (lf 5829873768000938803216)) (node (node (lf 7010555477762724118670) (lf 1080962874132316212) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1925351) (lf 8781695128555888640080) (lf 1925351) (lf 1925351)) (lf 3457393) (lf 1143993478645612560)))) (node (node (node (node (lf 1204363) (lf 9298239956233342550032) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 1144014369366736950) (lf 1466419) (lf 1466419)) (lf 15369543845) (lf 3539325)) (node (node (lf 6346382602072256233604) (lf 131951865233436) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8389107741) (lf 1098953083653939208) (lf 8389107741) (lf 8389107741)) (lf 70926084202605) (lf 10603749406)) (node (node (lf 253979) (lf 1080950779504394270) (lf 253979) (lf 253979)) (node (lf 44535120437257) (lf 8560027917512914272268) (lf 44535120437257) (lf 44535120437257)) (lf 2089087) (lf 1135019264605519939)) (node (node (lf 7046897701) (lf 1080959575597318190) (lf 7046897701) (lf 7046897701)) (node (lf 680011) (lf 9076734923155465437220) (lf 680011) (lf 680011)) (lf 3506491) (lf 711647912404434960))) (node (node (node (lf 13221666949) (lf 6715389547731715719196) (lf 13221666949) (lf 13221666949)) (node (lf 134702322458773) (lf 13690896460) (lf 134702322458773) (lf 134702322458773)) (lf 16175145189) (lf 107212047974416)) (node (node (lf 6420178585566483398790) (lf 7527046288075924013086) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8523341871) (lf 91267719954470) (lf 8523341871) (lf 8523341871)) (lf 1085498367919587536) (lf 1144021518340046878)) (node (node (lf 2080563215) (lf 95669054717996) (lf 2080563215) (lf 2080563215)) (node (lf 59928551661581) (lf 7674584203072756809742) (lf 59928551661581) (lf 59928551661581)) (lf 3318163) (lf 13086933076)) (node (node (lf 90673421184014633310388236) (lf 1135002771931267118) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6241820749) (lf 8560226090190170095654) (lf 6241820749) (lf 6241820749)) (lf 3490125) (lf 95667175669776))) (node (node (node (lf 13355901063) (lf 6715425576528734748700) (lf 13355901063) (lf 13355901063)) (node (lf 855784546461073558) (lf 1135019264605683788) (lf 855784546461073558) (lf 855784546461073558)) (lf 139104127639757) (lf 734173611149213724)) (node (node (lf 936828446616682632) (lf 9371729702649489375262) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1540272) (lf 9002650693891923230728) (lf 1540272) (lf 1540272)) (lf 1135041812513980596) (lf 11678277678)) (node (node (lf 1351843) (lf 918828887084433452) (lf 1351843) (lf 1351843)) (node (lf 8707854109071898083468) (lf 8560027923010472411158) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3473693) (lf 139648916504672)) (node (node (lf 61026049810471) (lf 918833286473154612) (lf 61026049810471) (lf 61026049810471)) (node (lf 17114587295) (lf 1071986461069115448) (lf 17114587295) (lf 17114587295)) (lf 3375457) (lf 7527091316375616405520))) (node (node (node (lf 24740957921293) (lf 9371765730346996776988) (lf 24740957921293) (lf 24740957921293)) (node (lf 1564861) (lf 138554572243056) (lf 1564861) (lf 1564861)) (lf 69826572574767) (lf 1134996726765027356)) (node (node (lf 1237015) (lf 918821190503039006) (lf 1237015) (lf 1237015)) (node (lf 112163408068740) (lf 1062924286098341896) (lf 112163408068740) (lf 112163408068740)) (lf 1040507) (lf 100062001127478)) (node (node (lf 1035927981531652258) (lf 1080958476085805100) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 133055068520594) (lf 1044925280483213348) (lf 133055068520594) (lf 133055068520594)) (lf 3506477) (lf 6715317483540607893520)) (node (node (lf 3288719405) (lf 9298239976024551850036) (lf 3288719405) (lf 3288719405)) (node (lf 1990891) (lf 8781713156148537688168) (lf 1990891) (lf 1990891)) (lf 3277173) (lf 8855355968876922372112)))) (node (node (node (node (lf 7158066364012550996100) (lf 6420178592157042720796) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282405043) (lf 1080976068271767624) (lf 12282405043) (lf 12282405043)) (lf 6912794663) (lf 3441023)) (node (node (lf 7527046286980775231620) (lf 1080949679992766492) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 2072765) (lf 882783600545136654) (lf 2072765) (lf 2072765)) (lf 70926084186217) (lf 89620801650718)) (node (node (lf 1269907) (lf 1080950779504410654) (lf 1269907) (lf 1269907)) (node (lf 7181279307) (lf 1071933684510556172) (lf 7181279307) (lf 7181279307)) (lf 115457138711704186097745982) (lf 704579)) (node (node (lf 7046897673) (lf 918829987938271278) (lf 7046897673) (lf 7046897673)) (node (lf 1810635) (lf 9076843009546522525732) (lf 1810635) (lf 1810635)) (lf 3195205) (lf 6641602564839673528336))) (node (node (node (lf 1543626759) (lf 774704904257503260) (lf 1543626759) (lf 1543626759)) (node (lf 1098977826827436180) (lf 138552156323916) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 16040960235) (lf 13087408144)) (node (node (lf 9346855575561) (lf 774706003769131038) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564831) (lf 891820483057057819) (lf 1564831) (lf 1564831)) (lf 16577896691) (lf 918828892922937388)) (node (node (lf 999903581552459926) (lf 9297942734051098345516) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 100344827939107644646129676) (lf 1062927585975828494) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3547567) (lf 138546787287107)) (node (node (lf 97318390292645) (lf 9372080992216517935150) (lf 97318390292645) (lf 97318390292645)) (node (lf 8389369885) (lf 1044926381605847078) (lf 8389369885) (lf 8389369885)) (lf 3473749) (lf 9297942718657935556624))) (node (node (node (lf 9731907719) (lf 810733700471226396) (lf 9731907719) (lf 9731907719)) (node (lf 1107989974220062870) (lf 9372081008709192351820) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 139104396091565) (lf 783715955829489692)) (node (node (lf 82814444134824463330082835) (lf 98966650126366) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 680003) (lf 7674584199774221926408) (lf 680003) (lf 680003)) (lf 69826975031351) (lf 918833285130903604)) (node (node (lf 1351717) (lf 1144008871808401452) (lf 1351717) (lf 1351717)) (node (lf 44535388905489) (lf 7231871364596804927524) (lf 44535388905489) (lf 44535388905489)) (lf 3408159) (lf 1135039055815114819)) (node (node (lf 91277957880799342247591950) (lf 12080300084) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12987084341976450695248) (lf 8560226106682844512324) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3514795) (lf 8855256889685120040976))) (node (node (node (lf 81000833945388945089052676) (lf 1134992876326420508) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 2056381) (lf 139646433230932) (lf 2056381) (lf 2056381)) (lf 140203907735787) (lf 774708756708950046)) (node (node (lf 10671546515) (lf 918821191845249054) (lf 10671546515) (lf 10671546515)) (node (lf 98531217821732469624815622) (lf 7674737322161552801800) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2056427) (lf 1335368)) (node (node (lf 3825524773) (lf 9298239971626505338924) (lf 3825524773) (lf 3825524773)) (node (lf 12544308438262509879316) (lf 7305793448880598712356) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3375413) (lf 702640712344371216)) (node (node (lf 7583703087) (lf 100062001168438) (lf 7583703087) (lf 7583703087)) (lf 1990819) (lf 3277175) (lf 9664380944))))) (node (node (node (node (node (lf 1204357) (lf 79171280338960) (lf 1204357) (lf 1204357)) (node (lf 11879702673) (lf 12214501430) (lf 11879702673) (lf 11879702673)) (lf 15638241477) (lf 3219847)) (node (node (lf 86321394720901) (lf 918820092333621276) (lf 86321394720901) (lf 86321394720901)) (node (lf 9224227824150015983770) (lf 1135039055815114838) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1144046262788374758) (lf 878297595452440606)) (node (node (lf 100615985488007) (lf 10603905054) (lf 100615985488007) (lf 100615985488007)) (node (lf 126457193447558) (lf 1044909888931430408) (lf 126457193447558) (lf 126457193447558)) (lf 114852675792889672121417788) (lf 13690830915)) (node (node (lf 3825524745) (lf 810743596881182766) (lf 3825524745) (lf 3825524745)) (node (lf 103367511432038389123694614) (lf 7674737337554715590692) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3408183) (lf 6346391609265000529936))) (node (node (node (lf 9463472261) (lf 711654508668895260) (lf 9463472261) (lf 9463472261)) (node (lf 29140480991253) (lf 131948912214088) (lf 29140480991253) (lf 29140480991253)) (lf 16040911015) (lf 711647910458277904)) (node (node (lf 25840603750407) (lf 1144000075715493916) (lf 25840603750407) (lf 25840603750407)) (node (lf 16980091053) (lf 90168208326692) (lf 16980091053) (lf 16980091053)) (lf 111225898279994892218925104) (lf 1080971123556745246)) (node (node (lf 121506572181645) (lf 1144001175227203614) (lf 121506572181645) (lf 121506572181645)) (node (lf 1679437) (lf 6051198666989325418510) (lf 1679437) (lf 1679437)) (lf 9408965512754617893054) (lf 16107044931)) (node (node (lf 15772016811) (lf 11677646894) (lf 15772016811) (lf 15772016811)) (node (lf 1826971) (lf 1098968477622763556) (lf 1826971) (lf 1826971)) (lf 3260743) (lf 774698307187736592))) (node (node (node (lf 10134560903) (lf 7527055294175667142684) (lf 10134560903) (lf 10134560903)) (node (lf 65424767508503) (lf 1135019264605585484) (lf 65424767508503) (lf 65424767508503)) (lf 1941613) (lf 79171280199696)) (node (node (lf 97316511015053) (lf 7527055295275178770462) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819226783) (lf 1098986069003108379) (lf 12819226783) (lf 12819226783)) (lf 68727329300565) (lf 1080958479508570156)) (node (node (lf 6509813777) (lf 810742497369554988) (lf 6509813777) (lf 6509813777)) (node (lf 130306155323533) (lf 8560027921910960783380) (lf 130306155323533) (lf 130306155323533)) (lf 3211535) (lf 138551552344150)) (node (node (lf 130304007577741) (lf 12080185396) (lf 130304007577741) (lf 130304007577741)) (node (lf 1826911) (lf 7674728336952530599984) (lf 1826911) (lf 1826911)) (lf 3490135) (lf 98965710602256))) (node (node (node (lf 9597722763) (lf 9371756723147742019612) (lf 9597722763) (lf 9597722763)) (node (lf 499755) (lf 786518) (lf 499755) (lf 499755)) (lf 8855504637150434525356) (lf 10940022812)) (node (node (lf 1220629) (lf 9371756724247253647390) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 7674593206973476683784) (lf 1613893) (lf 1613893)) (lf 17114783975) (lf 98962489499700)) (node (node (lf 1026915284114751620) (lf 11543429164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53331750363153) (lf 747687706687225892) (lf 53331750363153) (lf 53331750363153)) (lf 3277089) (lf 1144052854756982908)) (node (node (lf 131403519221927) (lf 1080962874132299828) (lf 131403519221927) (lf 131403519221927)) (node (lf 1990885) (lf 8707800060372300988486) (lf 1990885) (lf 1990885)) (lf 3309935) (lf 79171280240656)))) (node (node (node (node (lf 1204359) (lf 1080943082923098128) (lf 1204359) (lf 1204359)) (node (lf 16174686381) (lf 100062001266742) (lf 16174686381) (lf 16174686381)) (lf 15906676901) (lf 3441021)) (node (node (lf 95118293049477) (lf 10469670940) (lf 95118293049477) (lf 95118293049477)) (node (lf 8389107765) (lf 1144052852273938528) (lf 8389107765) (lf 8389107765)) (lf 1144046262788341934) (lf 918821190502998046)) (node (node (lf 1220745) (lf 139648580960286) (lf 1220745) (lf 1220745)) (node (lf 57729796874311) (lf 738667308461096972) (lf 57729796874311) (lf 57729796874311)) (lf 1139548161054572732) (lf 1080976071694614604)) (node (node (lf 3288637449) (lf 9297978763947629002798) (lf 3288637449) (lf 3288637449)) (node (lf 778323) (lf 8707800041680603316260) (lf 778323) (lf 778323)) (lf 3391803) (lf 7526983229984559317008))) (node (node (node (lf 11074117765) (lf 9297870667660967264284) (lf 11074117765) (lf 11074117765)) (node (lf 93091568025198314593337380) (lf 1135039055815114824) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1908841) (lf 810727102260609040)) (node (node (lf 96217938927759) (lf 9298239962830412316700) (lf 96217938927759) (lf 96217938927759)) (node (lf 4228309023) (lf 1062939680268189732) (lf 4228309023) (lf 4228309023)) (lf 132507057856689) (lf 1144001175226703902)) (node (node (lf 990895282651873420) (lf 6715398563727063498796) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 59928551710733) (lf 738668407972724750) (lf 59928551710733) (lf 59928551710733)) (lf 70926889525345) (lf 17046986878)) (node (node (lf 59926403915789) (lf 1080959575597432878) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510321741) (lf 1062940778772758566) (lf 6510321741) (lf 6510321741)) (lf 3391821) (lf 6715398548333900709904))) (node (node (node (lf 11208351879) (lf 8855220867485170778140) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407855654) (lf 1135019264605601868) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 68726792429613) (lf 1143993478645309456)) (node (node (lf 114910844559501) (lf 783713203023888414) (lf 114910844559501) (lf 114910844559501)) (node (lf 1556668) (lf 7674476113383164837896) (lf 1556668) (lf 1556668)) (lf 16980549861) (lf 1135014320024813612)) (node (node (lf 319523) (lf 819749695013699628) (lf 319523) (lf 319523)) (node (lf 8707800064226900869260) (lf 7231862349700968775702) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3326231) (lf 138549404860512)) (node (node (lf 8707709974640019669132) (lf 1080962874132201524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8523604055) (lf 1044949469739221048) (lf 8523604055) (lf 8523604055)) (lf 3473755) (lf 9297969740255699828752))) (node (node (node (lf 7453250302387237781643) (lf 819740899860201500) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 417835) (lf 16107044960) (lf 417835) (lf 417835)) (lf 1957999) (lf 89620667432988)) (node (node (lf 12147990677) (lf 8855256897381701435422) (lf 12147990677) (lf 12147990677)) (node (lf 97926681079912863791333380) (lf 7674638242969750470664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2007273) (lf 100061195821110)) (node (node (lf 88859811120685952352403462) (lf 139649520484396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16107839632) (lf 8560081973902582349860) (lf 16107839632) (lf 16107839632)) (lf 3391789) (lf 6346382602065745772560)) (node (node (lf 8781505959783715651750) (lf 1080962874132398132) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1990887) (lf 1044949471350030416) (lf 1990887) (lf 1990887)) (lf 3482023) (lf 112159850332176)))) (node (node (node (node (lf 1335435) (lf 9372026932528314974224) (lf 1335435) (lf 1335435)) (node (lf 3691421747) (lf 9372080996614564446262) (lf 3691421747) (lf 3691421747)) (lf 7047274567) (lf 3359103)) (node (node (lf 7526974222789667537028) (lf 138548935098396) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1548469) (lf 738667312957390860) (lf 1548469) (lf 1548469)) (lf 62129856946225) (lf 13087522846)) (node (node (lf 221203) (lf 1134993975838146590) (lf 221203) (lf 221203)) (node (lf 57729259970569) (lf 738667313292935180) (lf 57729259970569) (lf 57729259970569)) (lf 70927023792239) (lf 1135019269370642508)) (node (node (lf 7046733833) (lf 1144009971320029230) (lf 7046733833) (lf 7046733833)) (node (lf 104576584825608356753915930) (lf 936838891037130788) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522875) (lf 8855148803294062952464))) (node (node (node (lf 13221798021) (lf 774704902646890524) (lf 13221798021) (lf 13221798021)) (node (lf 846776247694688404) (lf 13690912844) (lf 846776247694688404) (lf 846776247694688404)) (lf 131957033582820) (lf 918841536031588368)) (node (node (lf 783705509597364358) (lf 94568603549726) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8523341855) (lf 882796790993436699) (lf 8523341855) (lf 8523341855)) (lf 1085498367919390896) (lf 783720897659125804)) (node (node (lf 86441664369572064459407374) (lf 783720898934194220) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 100344237589254090412032012) (lf 8560027918612425900046) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3449251) (lf 6443139139)) (node (node (lf 90673421238059478307651596) (lf 1144009971320225838) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8389369941) (lf 8707800042780114944038) (lf 8389369941) (lf 8389369941)) (lf 3375445) (lf 783705505637187600))) (node (node (node (lf 13356032135) (lf 810733699665920028) (lf 13356032135) (lf 13356032135)) (node (lf 1107989974220161190) (lf 1144026463994642508) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 139104127639725) (lf 878288799225069596)) (node (node (lf 936845489248256140) (lf 6715425577628246376478) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 565315) (lf 639585922467348488) (lf 565315) (lf 565315)) (lf 2023543) (lf 95668451147822)) (node (node (lf 1368227) (lf 94564443029548) (lf 1368227) (lf 1368227)) (node (lf 1712209) (lf 9002749780780306956310) (lf 1712209) (lf 1712209)) (lf 3490077) (lf 139646433230915)) (node (node (lf 61026049777679) (lf 8855355988668131672116) (lf 61026049777679) (lf 61026049777679)) (node (lf 17047478430) (lf 129750962896952) (lf 17047478430) (lf 17047478430)) (lf 3408225) (lf 100065222246416))) (node (node (node (lf 42333143965709) (lf 85767544700956) (lf 42333143965709) (lf 42333143965709)) (node (lf 1548467) (lf 139654083887216) (lf 1548467) (lf 1548467)) (lf 69826438324271) (lf 1135014318951071772)) (node (node (lf 47832447049751) (lf 10603790366) (lf 47832447049751) (lf 47832447049751)) (node (lf 1026932878448541828) (lf 74775381082120) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2072827) (lf 1135007169977540662)) (node (node (lf 1035923583015338118) (lf 1080958476085887020) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327135043605) (lf 1062939679261130788) (lf 64327135043605) (lf 64327135043605)) (lf 3359023) (lf 702640711539064848)) (node (node (lf 26941189365777) (lf 9372026952319524274228) (lf 26941189365777) (lf 26941189365777)) (node (lf 1925315) (lf 1071986462277091436) (lf 1925315) (lf 1925315)) (lf 3309941) (lf 9298077826646756917264)))) (node (node (node (node (lf 1409392645) (lf 6641539521041959993372) (lf 1409392645) (lf 1409392645)) (node (lf 12282388627) (lf 1135019264605519944) (lf 12282388627) (lf 12282388627)) (lf 16040927463) (lf 3473791)) (node (node (lf 7527046286980976582788) (lf 1134992876326518812) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12685058221) (lf 81372451397652) (lf 12685058221) (lf 12685058221)) (lf 70926084186193) (lf 86867861594142)) (node (node (lf 1269899) (lf 1134993975838162974) (lf 1269899) (lf 1269899)) (node (lf 5167996939) (lf 7674737324360576057356) (lf 5167996939) (lf 5167996939)) (lf 115457101795695841518534718) (lf 1335392)) (node (node (lf 10920724719606016802824) (lf 8855355985369596788782) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 2056413) (lf 1044925282094219300) (lf 2056413) (lf 2056413)) (lf 3227973) (lf 6715389541134645952528))) (node (node (node (lf 4764852231) (lf 8855211860285916020764) (lf 4764852231) (lf 4764852231)) (node (lf 1098981675319459988) (lf 139651667968076) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 15906726091) (lf 79170474893328)) (node (node (lf 1140973581) (lf 8855211861385427648542) (lf 1140973581) (lf 1140973581)) (node (lf 2089151) (lf 891820486613844036) (lf 2089151) (lf 2089151)) (lf 16443662547) (lf 918841537910636588)) (node (node (lf 999903581552459918) (lf 9371729710346070769708) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 100344827939109294114897932) (lf 6051207677487115059220) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3178765) (lf 138551552344148)) (node (node (lf 130303739125901) (lf 100067638165556) (lf 130303739125901) (lf 130303739125901)) (node (lf 16980353229) (lf 8781713119864653971494) (lf 16980353229) (lf 16980353229)) (lf 3539285) (lf 9371729694952907980816))) (node (node (node (lf 9731907717) (lf 810733700605444124) (lf 9731907717) (lf 9731907717)) (node (lf 3825655861) (lf 704596) (lf 3825655861) (lf 3825655861)) (lf 139104127590605) (lf 878297595318222876)) (node (node (lf 12013707411) (lf 810734800117071902) (lf 12013707411) (lf 12013707411)) (node (lf 1614019) (lf 8560027915313891016712) (lf 1614019) (lf 1614019)) (lf 65427854778423) (lf 12080930868)) (node (node (lf 3557138469) (lf 918828887755554860) (lf 3557138469) (lf 3557138469)) (node (lf 62128917192781) (lf 7305658340891777351716) (lf 62128917192781) (lf 62128917192781)) (lf 3440927) (lf 1135039060579942512)) (node (node (lf 91277957943850287122169870) (lf 12080382004) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 843877) (lf 8707800059272789360708) (lf 843877) (lf 843877)) (lf 3195235) (lf 9297978747454954586128))) (node (node (node (lf 86321394720907) (lf 1144000075715379228) (lf 86321394720907) (lf 86321394720907)) (node (lf 1564851) (lf 1135039055815114836) (lf 1564851) (lf 1564851)) (lf 140203907735783) (lf 774706001822973982)) (node (node (lf 12282159251) (lf 8855355976573503766558) (lf 12282159251) (lf 12282159251)) (node (lf 12027736550504384708614) (lf 8560226073697495678984) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2072701) (lf 1597512)) (node (node (lf 2617548809) (lf 9372026947921477763116) (lf 2617548809) (lf 2617548809)) (node (lf 65426780905495) (lf 7674728330355460833316) (lf 65426780905495) (lf 65426780905495)) (lf 3391797) (lf 702640713149677584)) (node (node (lf 62125695688721) (lf 1080963973643829302) (lf 62125695688721) (lf 62125695688721)) (lf 8929278100447367282850) (lf 3309943) (lf 9664462864))))))
set_option maxRecDepth 524288 in
private def p17959 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe601c820b02f201245a98041085a2e1a01cc20b02f20124216803882f305e45b042458b3a3102120c40d0b5105e61208b7281f7155c13985dd0b2900e601c810f0415011e25d837f049603ea01ccb73168a00e45c384170416011c1858b7f18b62e4c11e822b021a2d4c06d825d172a05e4105810d16a600ac55580490856018412280c9166a05ec09a88dc84bb12ec123837f01f703ec27185990a9d05e60c48b60808f082c023810d16a5011e5b98b45170e082c06d8179172a09045b08049008e0912120c1890071011e5c3842b008d05e616c8304808f055c0bc8177048207940238b350b4e04d42f2854d01f109165b9803903362db20bdc15702f604e2105c03915ba06745b941998bae05be30685b881c712fc07183a880af0b5c178404783ce1062021c3970b8a180c2e6403b85c2097201cc039171a1084170825d00760bec5b0403b971a00e421082e100ae0c0a01ccb73008600ec56e804916c2011c5a98243170e107401c82d9171a13b42778b9517260dfc25d84e30bfa17942d382fe8077010c0018013170e00ec5c6830d16fe101c17c404396e62e1c5c684ed09de2e545c9841b0976066456e820b16da043c5a2823d0456132c5bf82610be218142fc80430846107c5b08b91048a17fa021c4ef172608ac5c384ed172a106c16c852116c2010c122814f09da2e542778b930976100c13085f50be2179430285e10ad217e41f0816f0bfe138421c81d11722145425584888a432e5c5ca815718c205e45c88c350a2e2792105cb8d03062d842118b8d09da2e542778b930976055c0bc810f04822d14115820b04c22dfc265c4071875098620183770995082e5c684ef1726043c5a2822b0be6181c2c5826083332e4c5b9803b171a0c345bf84070b1a2d1411e822b03322db40c38b6108462e5c5ca803b171a2ab463085f71722078c21b85170a42082c02d87d08a8b18142a2458d880e319217ec6190b1a09ca01dc03b05fa015c5b0804b05f70bec56e447b857e0b4217ecb8d00762e1c17e804713962d4a17ecb8715ba2dcc17e8053030e2d8217ecb7305b200e45a984ed09de2e545c9841b06fe091c17e84bb08f50c161bf8247060900ee5c68c3300762b745c6810d16a62e1c4e5cb7309da13bc0878b95172608f45a2837f0456272a300c2df05f1177e15c825504ee0b322d4c2df0062177a23dc5a908f6138a2ffc4ed09de2e5c5ca8b930a2e12ec27045e783ca17da2efc34905ed10665c884191881168627283fe80772e3401d8b73080a061c0cc8b6116da108c25784368b33166430045358c0e177c1f0447b8ba617fa21dc5350b4100ee6198b8f170e00ec2118b6105f7061c5b9403b80760b642768b97172a2dcc20d818703322d845b6815702ee31840e88b9105f610ec24a85a908f6174c2f34c67887a122a632c2df006a0be2631c15702f131860f385f68b4b0b2c1ea813c8b3b16742d24c5f87460d2a61cc2e11871317602b842c860b0bf418280fa98b7104461d448f85be123a182c23f0b4d0bf620d837f05f90976025830484b7096c13f825c847f17942a6423d847e09dc11e4c5989d230d2236c155005e058a234c46d07ca11a262bc4f3077601e419f8451036e315630885738bde15ca629c1a103bd314620a816a80cf019c04a4c4f80f22c8a0bdc2c3058e05ea626c3e307ca1222625c1df180b13d4602462380ce02da09fc11b073204fa2cbc62304e6166c2cb4c498c3a16263018588827f02dc09f412f823204ba623c2bb0911311615d82cc988700441ff4c4185b20bea071c0e306e930fe1bc8c3d8c1e16ee30185ba98770b7c61cc02b05f1168e454880f0286248a27dc3b109f50bbe16b82ee8a0718142d144fb89e6140a25fc4fb097d100616b840106260bba25fc4bf0751027e1ea82cb0a49026e04d8005013d301e1618c0687170afc27c84e50a450cfe14984510a0d04f608d813c86730ce41c5833e97fb0eb41ee4511877611245fe44bd857e1492183c3bf0a210b5627b850f0a2212f420583fe85a70b5413a82d280ab01541834c1797f61752214c205182d0c1e1708429060d30de0ab8176986b0b1461045f782ae108c0bb417382ae05ca29ac5350bed30ce2108c2c823f0074037c11f00dd0c061708300986314b4295897c8a4f13e40bd84270856149a617c15702f530b61708306885b0b842168306984b04646124c2b85360b422fdc299059d150e2fd854298470a7416845838232308a29ec53d0b0530a627b85108b3b181c2ce45c18c321702613c5510bad15be306856e8b8f17742e345378a6e171260fc119183d30961e08c23853604ba049c3c10125307e1e18c1e984313e42904c1f855204ba60ec43d08c9185e30b84a498371604301860e83df068c0f746178c2e18642f445ed894a14e629c85ec981b0a446064c1997f6182260bc299059930560ac815b050d30262798c088aa318342a8457f8c1a15fa609c2e305ca0ea2608c3730709303e22581b6981b0ef4225850698170a84077812c98130ef42824c078236040c09e448f88220be2246c48d07da123a602c51d1807187c2bdc5ef0af530060ef85e90aef18642bb4bff823604fa5fec4a50a0e17ac305c60d0c15156e30c855a8ac718842ee856297f7186430b4bf9852e0b32049c11901260a94097453b8a76155a096c1190259) (ReplayFast.packedGroup 6 0x15ec0ed440389ea137410b8402885b0a74200441b983608c220bcc190a09102626882fa880f16ec1bc435580f60d52201c5970a3910061038c4487cf0aec0f843df89ba146a1d0c21705f90d56174837f06aa0ce21bfc28b076a01ec1bbc0e902490d562718554869f171c3104331811604ba187c03302c50c2615b81370a3603d426b8258860310240b242f582ca058c1f18003186d0bbe15c82ce824f00b40798119024e0ea208fc04f023d09160ef857b0841007e1bb801e81f3013c07c424385fa15b40db423f805e059a11ec41302c908d600181688457130411041eb8066104c11a816883c7170c1c040e181c20b920dfc035091d06a619d84e30955069e2dd83968337104c0b44185850207320c1c41502cd05ee0148162829f03bc15083c1025905362c3825082830d3c1ce8354823f07ac2138c2e81f307ac29340e5899a0ffa031c1bf0882018a06dc21d046d02a62158c3680d3069c1ff406380d206a202bc3290889011e15e82d080830f04060403d859600ae1ea8bfe803f100c02b4001821a0004015810f003e2c9c597803d00ba033402080db008e2cdc21184ef186e318c11e8b39058208ac46c82cd139a0a6c0a28856808f2cbc0cd8b2c80832cbc5968183165500f600f802b0002009c0318b2b021e2cbc0c48b37165e2c9c277823d167208ac4e3401f821e00ac000810d003e00f40668047008213bc2c5823d0b0a271a023c0a9026a01f447b401f804e007c0248063019a011c2c580db82720b0c1638172803f00f4066801e81830a6c09640a9969a2d240c18b4a808f2d345aa819b169500f62ac803880570004013810d007200ac01e8063019a0b4a01ec10f0486152c05480cd09de152c27682450ace00f402340a9848a159c09a80c10f2201f615e8138808f15a41848b41170a2d745c180db0836011a015c001004e00e4015807d0282153a03ec04b186610b411f8b3680c70124030402b821e00aa020c049084605ea015c001004e050462d823d048600e42ab80c10056017402483df061e16045a3402b98b6043401c8243047a155c07c81350182078c09d800102720e8413f80e505860f5416f802718760bd41f383eb07c613ac00e817b01020f7c18787fd06fe2e72011c35911fd007e2988b7516b606145b44001821a00e4000810f003e090c0118b0b16622ca45938b2f166600ac59b84ef167208f41158377139100ae020802a804700e40868001021e007c299824300461bf43f286ff00be017408f4023961a2d445a7830100c6008c198803f00fa14fc2a185030b3e0bba00fc533003e15340a78566803f090c122803d08020c245888b4100c6007c09181350152151c2a484bb097a01f41ac814c880300f45be8b13080e008c1988063026a01f42a2853e848b2d441848b4e8057008c20084170489000601580010b1a2c2c0878c5b164e2cbc59c823d024608ac42b812b07820bd22a2c54501511636000802b05be043401c810f18b614cc11e87e50dfa271c02e8585023f047c2c5c13511ed047e09d83a1023d161659f8b4d04562d5a180c3011619101e589812316850c060918b3e8487012c180414f809630ca000c02b000205062038600823f04e409d827f05020e8c072811e81af0f540a04001821a00e406b804b009200042a740d7805600e403080d7029e2cdc2a7842d047f2cbc0c48b2a829f043401c8301021e316c2ab823d000203e409a814f03c708fc1878b4303c62e2a11fcb9b168e078e11588dc829f04e40f182c302e503e65aa830f16a100062ab810f07be0b64187803f16aa2c545b18b470486036c09a8063003e053c07c823f000116065cd822b0f8d0f7e5c4855703122d7a177c2ef07be31022b4cb5f16e2060c5b5456796660c24598454b8a962e241898b7c8ab303043f2455796ea0c3c5b8454f966e0c3c599454d966e0c4c5984401866210022a5c30f06122e022a0c07f003914ce06080c5161514c62988b6f03062d8a298c18903362d620f3c1e70a4f109c61b4525828621e2071cc1301c51446279851082f7046c0bd45238526315a290c1570a4d147e1498c0e867f13cc19f450989e61422092c113024904de08a81368a3313d428c451d89ea147a28dc4f50a3514562798c0c8a0b13cc282450789e6141a289c4f50a39143e2cd85588873177421c450d8bba176a285c5dd0b690c862e98320883b174c20e44e38bde16ca270c6030b0110a63068428883f183420f40dd8c1a0372265c60d0b5d111630c8444897f18642c244bd8bca159a25dc6070a810f862f183e0872f17341cb44ab8b9e0e5a222c5c9072d10e62e883968853172c1cb43218b560c82139c59104e510862c98272883f163c13940dd8a960372000c53100011076299800088330554628430789ee0c1a1bac2bb0851047627c84bc81cb047407241a982b206a2192c4f90a450c1627c852482eb055c0ba430385c60c92094c119025104ae08c812a82630464098416b82aa05aa0b4c15502d105960aa816482cf05540b342f585be0bd217fc4fd08890bee27b850e85f313dc28642f789ee142a110c15b04410b96172837482c705540b1413b823604ea0a0c11b028104e608d813885e713dc28942f1852a302212ec2df05ed092e16f82f28417013c2f3409f89f2027a0bbc01d07e205da01cc039021a082a0bcc0fd0039)) (q (ReplayFast.packedGroup 6 0x10440df8601012204c20dac1bb04ce06d218acbdd15fe0c345f24313862a0c4c583431997c22bec18c8be289a70f0c26946178786185615482fa8b370f0c2cd4571878615c2306c4c306f912ee15084ba867f0ebc298833e8c0f07d40d081b68bff120416483048afb187428d457181de134a292c08d183d134e154812c897f0aa460f8347060d0dae25f857c82d305a447b836b0a4a0a6c26945258a4a0b4a269c2d309a625644ab8211028e1e82269c1f3022a134c0388c1f0252309407680ef02c6181c0a386150c1a0acc0d0828b02be15c45138a2f143a114426481b318aa16722b8c15f051607cc10885ff0fd61f8c2b684510365134e0f98571025a0f0c1e084d3028e28a45158a1b04120a4c228899305de0acc0d080a313fa06dc0b6856d0aee0762269c12d0786045430a82b309a60a4c51782110fd5134e09683c1078604a430b860d0be209fc2a4823709a608fa30bc615034207cc0af81b10ada15cc2ff8611144e28bc50e84c90b3915c608a80e701da03bc0b18607028e183430a828b034215c230ac6150fd2081c4ca4615842208243d8460d939e08443e145718ae20aac167457183e6057c0d8856d0ae213842ff8615042e183230ac22d04be183617789fe8bff07cc10885ff05de1fac3e984f30741181e0f98a29139a0824145815f13260bbc0d089fd0c0b085c0b6825f0c072a9c21045ff85360f0c60f812d00e20bbc2f980e701de1f4c22385970f85149629282111452051443d45f5885605d2291c1a103ee148a118c4c904610dae47b836b0be917f616985f98576084a2fac7e5028e288a2f9c29d1851158e1e982b709ba158a2f8c297059d17b602781728bcf07e40d0844d00f606da2f2c1a102da076a2c9c5930c1d178e23a85d3856e0f4c289454389c208ba204c2bf059d0dae47b816905a607cc103836b057e0b3c144829b053a0a5c2f684090342288c0a2887d10ae0ec4225852f02be12ac283440993260514422436b85a6081c249840906d624c44c98997028a14b4422829b0b560f0c177899108d22624226835f17ae2fcc12f80cf130612ee077812886d710241d582d303e602ec24984bb0b560f0c23485430ba628cc516836b1441150e159849307a611d42a1895712b630c44aa85cb8892152e1af84c08a8711d42a1844b0526172a2a1ca2b143e14b422685e289770acc16981f3022a179c2f684f507a611d40d084bb05de0b3c2a5827f0a86051414885f10bca178626882f901e308ec11c80f1081f103c0b3454388ea21e40b6852d180a076a204c2d3040e07cc05d85e10a86179c2f684bb05de152c2f9829305160a4443e840910ad17ce0d084f508ea0acc08a85e505f613442f881450882215a2f8c4411399179623a82b30bca21e451585ef877a112c2e5c5290b95179623a82b30bc912ee144829d052e12ea2f6c957028a20da2f3c87f028a28b225dc1a1056611d425d85e5828a14b443e83b10896172e2508506897721e44e68a2b02be12ea2a1c2b301760a6c2d5812f025a0bbc077854313fa28044a789fb079a14b42e585e28a8704b4073812f0bca255c4ae894104be14b42a145e580e2172c2cb82b3139a27444e283cd0a5a178e1af85d08bc324c44c98145108a0a6c097812d05de01c42e580e701de26242cb89828bbb057c12f8b788b4f0aec2d3450f85220dfc264850f0c2a16722edc3bb0a0d174e3f6895d0b56113451045d183f214fa2e7cc490a39158e07b851d0ac604da2e6c2fd0ada06ca2e5c4470896113461487eb011a287a1b5c35f0a5e0dac5f945978516085c12f815f045a165c0dd45c9881e05922e3c4e90649140e0b68421855e045413984210b1215ec28145c58b1209ca2dcc16d03b1089e11381248b6b306c117439186760e441ee45b385360b3a250c1a10c1218442bb85730a72076c0d981810941165622582930a2a01d42ca45af8826103c17945ab811a30922d4c2bb04120b422d3c20717f1167e0d081f9036d167622883bb0a11166e1548c288b330eec19f459789c215c22cacc550375164e2dd837c8b230a3c264850482d305a447b458f869e0e1225ec4c1094a0e4425e85ea8b1b0a642aa82d28b1711d4288447b841e11ea2c2c4750a2516061d18350865311142dd832906f115a620686008acf10e430945599892146a20dc28f083614122a7c5890abd1516213817482d30a642a2820d08f605a20e4c08b0391140e126813503b10726094854f039905a62a28503145a083414c814510fe022c09480ef01da0a641688281039a05a40e445458a0615142abc2bf0bf5151651681470fd9140e14c854506ea0b4c0f9820d0a061554292c525028e05143bb45258a4a1f9a2aacc1f0786071c61445038aaa1f9c51585290a0515561e982b7028e051429687b10fd61ddc23a80930a261f8c30f835f089217b22a7c1c901da05a620781688a9303bc11d450387a60adc0a1814710f2264c515809308ea07fc50d83630a0515162a485448a9b022c60f454b93fa0514434424f82da093a2a4c1471452151e10782d28a8b0b4c107820d0fd1150e10b83d3056e11d40fe816d0a26187430f85890af6093409a81e08a7f11d4260453386c61442298c6130a4f14341ee45038892130630b8512897b132c19d42cd85720b3225dc52908961454255cc550365110610b816d0842) (ReplayFast.packedGroup 6 0xb4c0f9824914de14a406288bd02860adc1e9883d05360b3c4b882bb127211d405185850c36187c305857b0b22077c4a38267029e14cc42240c5849229bc4f58595018a0aec2f882cf11c20a6c57d40c588960a4c29482d303e62cbc14d82cf04fe2aac062898701de12ec2a4823700e228b40ae89d09557270c4c68a0f029e2aac5014b2f852614a42f480c515ff21c40a188ec8b2b27ac537844b0a520b4c0f980bb0446084c15d82cf0536057c59a859504be21c24f5c24905720bbc2f8829b13d62bf64708afb828621824f5c2ef053609dc15c8a6f0a520b4c0f9824902be165441583d30a5216542258afd036a02fc4f58aff061127ae57d861a93a331540da45e9919e050c4264249849229c2201c1a10805092615e82cf053609242f88a6f0a5227444e189eb128e17a443049d194de0af412485f112d214a42258a0902be097c59a45e993a21452124c0bb05de0b4c13b8b2f0425031623a84f508960684124856d0bd2167c06284a4966f057c4bb45f98bf20b3a59acbd70b922dea599c23d0b920be2598c52914e12cbe12a81e50c0104ae23a81a108810246048812a86470e8c1914b2d83420a2c20f40478536011a52ac28f0a1125061eb83a8845315bc20f82290365147628e8a5512f21134546451d8a3a11244a0451d8a3a25da231c2a708c51e8615387a09497005c00880b4816f005400780b687430ab41d0419b88ba066c17c422f842e08ba2e7c2b10b9e094a450ca4b00ee2282594c4d509e1025e00a809683e30f3c0f84b2788ea158a58ac28f0bb517ee15e85fa962729cc4d4847514dd087e10f825885ef116c17b45438a8609ca22fc3bf08bd07a604f81e900792c4622385f288bf117c22ac4cf05ed03961df830705f6115422f80e4961b09dc12c4b0b89c209ca50fca1f131a0ac44db4403855a11d41e784028bbf040c2ef4a1b8c02040c50d825495ff157457dc60b15f52bf62b9861115f7164444d4aed8a5227ca135c52908ea2f620f0c46f18b107760f0826b03b92ba61b7803895cb03a4118458b832e2f4a2a9c55309c208b20e6c25f1761072e1b1858a833707340e5802f03352b7615d820918452b5e15182ce890b0aec2aa44838906121256ac00d00060262569c01900160252529c2a114a500a62098029046d294e077823f097521164228a528a9f0624576451d88a2294a219c52912f510ae219842a849b153c1264413846e104c0b3442798aa06e20f8c4dd0a3907b60f881ed084e318a556c003016d264e1e181190b36264c21e809e955701e422683b5097908fe209823f046d264626189908b8f0b142e34413846e104c11d435d86ba288a519cc550a1128b62618509076e26b22a4c54904fe17c2124c2b50aee0922515c1a1036128a615f85f0944f0ad423a81de94430af45ff4a1f855a0ad450a4a1b809e0962500c2b3056a249a4ffcae515b20654574410982120442215c42b09e112f61b181ff056a11d425e41c3838608da4c9c4f7106e027c1ea84251325121e1f883f7090d0a7e14f84d10b3a071411c49fd8746020c03749fb86162bf24e4c9c915ad013609e804d17fd274630489cf97f6092a311c623027126564ca8aec809f10ac02749cd85ca0ea24e5c529136d272656a850115a5271e5d88aed03262d9a4e2c21d09d2095a27ec2e509f917d62a285f51841265e1e7858486670eec1998506932b2b8c0c08b0687bf135c1ef447d88ba1672115c09f08fa08aa4c9cc1305a926460ae823880570b2c1ea802a9313116c18349838016059a4aec35d12b70ba419c458187321602027c04f186d092612481da82f304040bc4959889606840d94957821604f2059c1d904de094a058c0b3016124c60ae82368a430f546034323864623da015c521009e00aa422c5db12c221144984955884e09860298c36816302c400e401f84c2007a4a7c239047600cc0b3474d8e961d341ff494188962582178c4c30a0a0bc41db889a9263290c2cc897080d33054034828691ef04f45ff804d016d1f0e3e18bb6809301240b9487f906e1f8c04f4845876e112c2834485890a0ffa0dbc451036d176e22485da836f01e40db45d1856a17420ddc4110375161615a85848fdb0af4422469d879230422aac29d059d15261508548822f0a9c2aa40dd822e0372190c2db06410f7e1e983de84970ac4125459d85461fb22c8c3b70b21009614e8408803f009400f433185261672119c2a50661037e11980de8307104434e4037806e060a20cc037083121ee09786fd01310f7e15b851a84970f3c1ef41bb84960f040dd4879811612ea28cc4e904b10e4e240809e84932fec28985190726092417e4845841a0b4241bc3d505960c9212ac103058609523f6c4d105f11fae14e87e9857a0b3a3f3c3c1025d118e23183068fcb0b242408c208b43139c2d0422b85960f5404f832508fe168206bc2cb01ad037e06f822a8d3b00d412e465d8dae1a0c0a2865c8877004c621426188760982337c66f02861a72202c4af080a119a3f1c4250915103e0e2840e8fa709ec14182ce804f009c03047c3830200e23d8c3bd052a141a24cc4990e011e8626682fa8eef0fb4235461585520f0c30a8c29099a116227ec4fd08860ea237ecc1f005a134a30cc3cb09ea044c1d9842888b3116422983fe8c030b0c0818138820f0b0c08381388377))) (q (q (ReplayFast.packedGroup 6 0x196c22586768d5b1a0422586ac8d931b243af86cf089a1c5a35cc6ad028e1932243c629090d0c4e18983188d6b0f2c1e686b48ccb194c32bc1470d6919261fb83e905c60b7c569834d02820efc232427b84f619241b087108c4b0f04597436f86de18940a3865686df05141b74629811a1c8a18ac0af007909ee1af8afc811b084c0468191062a18a427c82bf05a60b3c2aa820d04f60f1460983c7155a08cc35c86770cb61994297833e8d73051434b42338d4e0514339408d83220c5431483f707e20fa400d801300160fec16f808d057e0b4c2f88a1f0aaa10dc10684d509e21194274810901a2246a046c08d183e08ca314c3f707e200f4579809e86df0524314431185c20b7c188431590f627ec16583d503220dbc17082df027a0434394863d0dfe0da4188c6b9062a0c2c1888af893f713b441b487b8d2e051c31e46b985c20b7c5ed89fb17c9064657786b8831b06440c646b98c7a21ec0a38696840308040fd86b890f7006458e445d8b36117441183c305520064577887a966b053c04c84ba8a330e6c2a68518963b0f5458e445b88b6166a4c4c3c30552166c4c4845d10f52cbe046834c84670fdc1f482e305be0f04046835304661192585c45d0be508b6585822c8a33119c2cd4131855204c2162c21d058a1462209c2970be20b4c13f820d08252c761c982cb11ed2bfe5f083351649198e33186fb00f61aea57ec3690c6d2bee00d800b01e512b6256809e938b0b144e24af3815e122a38ccc1707b91b4e38c85990da51b26579871108a21b22579c44908961afa577c21105a52b9e1f88ae68eb30e64096447b853211ea3a9c3f707e20fa41fd87650e9a1d4c29487588ecb1d94296852b0ebd1d963b2852f0ed52b9e1f4843695bf0b1c5ff49fb862e27ea56dc2970b512ab6384835f0e5112a621284a918cd2aae1f183ed08cd2a1614d85a894330a4c22583b10a0d0a161af8a18832306441424a4b86b20d9451d4a2d984e0f72142c18d032a2f120c6cbcf031a2f2a13ec27d050a0b3a50fc5f101e5280e14d812885a30a6410782d093ff0afc19249c7938e061c0be8ae28087010c1c341f1855a07c24f5cb3713dd27460be8ae6933b2b9c0be8af09327052441645958b2a009a48dc0cd028122864508ae115ea05f457548a19142064c0c38b6491432ddc0bf8bae91072f5c5d1817d178121162ac85f085f30a7417c4823853a26223f6c2c918411f9e0af80388b2716442648592846b05d40b983e304690d761b0835c839f0a9c0e74137855e04da3bbc2990fd90c261e9830888830ab422044a183fa12820e4c2a503911cfe1d883b30ced05de0ab81768bdf0f2c1e683c9124117a65e38aef061a2f222f2c3cb079a1e6a2cac00d000602522acc27f04ea08e200ac015000e02622a2c3c305e50ac61d883ad0e7d063e0c6818f15e1094e158855904a514ce1d983af075a220a1a5c3c10695121603b881a8113022400e446187c61dda21dc3b107660eb444f442180f201d4411441b883610ec2108181032e27fa21dc41b033a06244ff442195b6062c5ad441b883610840be819313fd10865d6817f15e5106e5ba8b63030e2b7a204c359067d0e6e04687e6849f0ab4127437787620ebc1d68a4685e30f241c0400f801e000c079413787a203dc09b429f842e068455a842083b707d40ed412b8562080c14584f5025509ae10184750bc9076e0d081da84b711d414885ee806f00dc2e4824988da0502122c5851832176a121cc190a0d08ee10b8b2c82e304140b8825a818b11b41878128805b00b406282138536102205aca4b016a0ffa0f8c1a1048907ae165811909f20aa460a899283bf0a6c3f440c5818a155c01641dd800a2ab205ac43b003202d20e7c461099e0be20e3c96902be277a0e1c1e905a5031606281c31125031601680bb018a0b4a0e1c143121103160f48212805b00b45394097851a0ee41bb402d818a0a740e182ef04760dd450f81df0b1a0dd42f481ff08ea0a741778aff08c602ec2aa82d304fe0a7c57e816d04be00b404b81c7039e02fc0ee857b0c3e07c445041cf9632151458e409797aa15145d7402d8aaa09fc169829f05020a741ba846305de13dc22385f305f20e6c1cc839d005a049c5d8849d012d049e0b9804900a6044204bc4ef175900b60f581cf024e00b404b423b818a121405d821305a508de08981151055077e3f580c48397084c02341c3818a0a7427a80bb05de2844158829d05de284416982cf03e60af415d85a3124626cc2cd8117183e15c408a844712ee01c44f781a10516085c1214091878203b404840c5818a0dd414c8a6f059e0af415c81c3124a284c4da80a308ea158c54241c385320b3c15c82bd04fe0b4c0f983750396077c0498249046e261c07781c3097508de294847502da08dc470823b11f9092629489c3131a280c11dc4bb0776112403884bc83bf14a42f48aff08ea05b457e81df046f028c2e98c0303b9077e23a852910560a541de823705e208ec07381df0c36187c2a8857b024a02fc0ee42378c122fec0efc24b1235072e1ba82d303e60a6416782bd057214a414782370126072c10b825f03be26b44ce83b70992112420d8bd701ce071c09441cb8a5226340e58a02846f17a457f825f03bf05b4294826b0a8a2ec2062c24901760b4c0628925028622ac14d85f8818b) (ReplayFast.packedGroup 6 0x1b1a1b7c36f0eb61134389436f88a2112c387434b8e9e112c361434789de106a19ac2bd053a3052188c29b035d0c3633a844b0cb10c1608c84f70552305217fc69301461b520ebc1d70da909d62298275060a0e641d18c2904f20bfa13ac275050230a41ce82fe85f30b1c0578138846708cc192422984522952179c02d0c890ba613a812e85c70a8c2f04205854e1e840e78c2908ae0812119c425185210f411941418282106401c42e186e60f241c142df81fe041404042d58062090412e841105e505e621f806b0605002e005817881cb002c07242b18016120a058c00b016101a600580688457002c11542858016168213dc00b0c29096600584588467002c16a420580160ffa00ec00b0039012e0258c2d07c630e20f7c37303cb0edc2c940a9815209640b941b5836a07944a1844912910796228844b13ad06d64ec894b089a27d20c7ca6d134e11d4534408982be06d2040c00b010202220bbc00b010e150209fca4b050a2872096c32706b20a14512410b815e180204ac5bb0b6102361b287190b09002e04a800b00330834169400b801618f2009c1ff056a14fa005c233012a1c8c24380130032002c0f7808d031e042c1b481490c5a079433d866d132e1fac310873f0a4d042e1198723029219ca00cc01306de1c8a009c723011a02540498487001607bc00987230d6a08cc13d81470cca1a4434386a70a5a07fc15a84750982111c224859b0d71004e04a8487001607bc0098019057a04fc04a82bd090e002c0f78299002604b42c1810b0c45006e1e58584801702541ba801b0026002c00c817683df0aec10281ee8467151c04a41e58ce614b40f242018a5616620f2c08d0cf506464ca817f032e2ef204cc19d032a2b8a04ac3f10026026404a8c3718c618040f282d2812b026404a825504ee0bba04ac0990fd618a41f883fb09d60af404a872307d206443b282d30be212cc59441918e4602643f582b1012a0d5c314818f03220f742ea85d717f6182c10082df05c2092c32187470292164433682330dc50b8631986f90292164433082330db50b7e329876b0d5a1b4c0a4814f0cf508063a1873504961bc20b3c3ad0e31026631481910e460dbc04c86b90466059c17c852b0cad059e0c8872306de02641f483fb09aa1ae4100800b02ce0b840a3868b05be1a6a170c3e907f6135400581670322190431882df82be13245d342338016006459a42018c56051c34041af8bf20b4a04cc191012a002c00c8c1f078602641a385f283231c8c04680130036002c00c82d3040e05dc04a80d107d2059c0c882b905de09dc12b84ed0835064604a82d301a2084406780130036002c00c820702ee06440d783e907e20fec119820109d610dc27842338036004c60f87eb15f60422100c3e907f613520d7c00b07d2059c39183f7052e12ec3f4884509a21194119865b1105064604a82d3019e084406883e90036004c3a9829d183e0bbc2aa87eb04fe042457d84d1129d063615f8c20821f0ec4086c531143102762fe8554812b1bfc04a83f107d2027421b81910621027604e8095021a19240878040821b027404a85ab07e20fa40058167086e04340c880390e4619ac0a2818d0d2e032403e41918e460d94394409595de02520c7c3cb0e65025637f80950c7a1c8c009800b06ce01840d74095813a0b7c171800b003202540a086ff0e460644411801305f20184391836707d20b8400582df04020c4414b84af02d617a40c7803885c71bfc3918191013a208c17182df07820a6c312834b05d221ec10082f98ca614ac32642018e460d9c17082df062212bc2f485a904010ba604e86ff0c4a0a6c1e08723025a043c0d783670c7906be17082df0d9d06b614d82cc813b1c8c374848707e20fa4170801300160b7c04e81af05d22f9c5ef84370e2e01840d6830d16010ba60d783f7080a0b4a0d7c3f707d2006c009800b003206bc235846709720844104845d081e0264030817700720c443318490835f027424382e105be2f9c5f88bdf17d60c2c0d681af097212645e641af87d2006c009800b0032081c0bb81670f8506b637d86bb0016006404c8c4f0c6902760d78487088e0ba425a800b07d2059c01c829d035a1c8c2cd809d0fd2127411942e9835e004c00586c90e0612e41088061062106be2238487035e12dc57341af87e20fa421b844705f2002c1f481670072004c00d8019041205dc10880610e46064431b85f70cee016c4ce41ad8036004c0058019035a12e41088209013205dc38241ad890e2fb416f8bdd035e2f2c0d683110d761bec2268700835b0b7c5ee800b00320ba401c81ad0d7e0cd43af8b2085d30fa44c141af892e1c4438082e90e7506b60058019035e06b45908bcb0ebf033404c409d80160b7c00c859b17e6027457f875f1649174622685d085f313bc17c45f7841217dc581817f177112e624384b88c6f18dc32684510c5521ee087812c8e071bec35d84510e051d7e0d786be8e2f084425b4487890e1c8a384c0c900011c1600583e902ce00e416f8491035e1afc19a8bb303022f72248cb1b03022c82243c4870922197e10482d28c5b18b40a4865e8dd31c241ac86fe8d9f2f845f4830d16051ab63b586e90b221d0a248c48703220fdc1f884908cef1c0c29587048ba702bc56f42438486174a312c2e305be189232dc6ad028a)) (q (ReplayFast.packedGroup 6 0xf4408a82dd05b20b6c2e08445026a0e0a1dcc3ad075e1c2a09ac2d705b204d218cc26d07a2045416b82dd05b20b6c3a887370e1a307c2698183076a0a14073837b0b6e17042228383026b2afc09a8051153909b613680ef0976021c209426d89fe13cc1e88115068a0ddc18c829b01ee0ee413682ef0db10ee614d82ef0ddd0d1639b826d0dcd012e2d5804a815b02b41a243518c02041c1a2c0ab0039097616e869903ca1a22025c25d06a2012c0ef862680971c6c390872d029e024437083c905ae0b6416f826d09920f6c1dc8acd15962b1c1a2804b1536030c54a43b985ae0b642478abd0772317455b43b985ae13bc562818915750d46390872d022a0f240a781470c7e09b43174349858e02c409c42df876e0d2a136c4f305ae0b7416d83b709920b7a12ec25d08b60d441e4845b0b360b5c2698c1f097e039c1a4826d0772069c39c852d04261d021dcc3db158509b61ed8ac084bb0c9c16b82dd1046134c0738351079209b427a83b907d20eb41bd816f0bae0f743f5825c87d31fac34c43b989a6039c08a81a7028e18fa0d3c2d705ba0b6c1d681a684db208c26980e706a20f2419382d705ba09b41d6837b02de175c1ee87eb04ba051c012865084db18fc3a0815b028e1a62083c0ad020d078e1e482dd05b20bc40f1853704da15f21d3c39b0d31055615e8154874b1cf42958740873b192c295865085ab114419e425d8d1e16ac411862706d21a920adc3d502b5060e15483c305aa04c401a818304ba103412d439b857a055406043978422308a0ccc3ad05ae0b7460f8a030d56039c295837b03320f721b7c0f50b490d460168646812b0b5c16e82db01290616107818505a1078e16e82d903c502561da8337012a0dea18cc2dd05b20c621a5c2d705ba164419ac4c9187d078e15881e2834f069c1bd43198562170c1c1430588921ec216fc407072d07ee5e98b07030e2ef20ecc2ad02da07ec0ec42b185b60b74214428581d605da13dc4470b35056e15f829d077e056a037c0cd034a01ba12cc54d0a4a2aac2cd400980120ee20adc00902b508ae00482de840b00241024177801205da040c0090101002e004800a81cb002407241fd80120ac2058c0090161075e004822a832300241424159801209ea0abc00904b10076004801c82ab0e6409e40b9856a312a004c00905a50046257859a801300241088010816b0a841cd401187e60fac0ab8155002202d421b8190816b0fe41f98009040e122c106801107d6032419a8465016a055c5fb8b3d03ae2f0205ac009041a0cd405a82bd060902d600480d1016a083419a83e9019a0fac1fc846506a20e8c0648bff060902d6004820d066a03241cc8a210609005e0d08a26802300440fe80b4802307f400483f907e600440aa8017040e0834245811d013e0e741d380b902b20a5c18c80d10002057c36f431987d60fe4232815702aa0d2a05ac0b507f20fcc1f583fd0eaa1d3c294874c86270c641898bef062e2c0a1a5c30511410c364e38bb116f605fc57b4305860a0c3436586c70cfa11240a286bd0b561962186c30506de0c3435181450b5619c2186c44b0d5205142d5830c860b0d2c3a542ff82fa2ef213ecbd3176206045bd4191832226545b3818b173d02d605a87670a5a1d6a05ac52f0a561d82004c0090c720c141ff40098c7209f41828209001210143414009874a0a6c31c827d060a0824177868d02da0bfc13e83fd07d60fe410483f3016a055c0aa8b2b00122cea1d2c29b0c7209f418283fd07d60fe410483f3016a055c0aa814701460bbc20783a51655103e13e83fd07d60fe410483f3016a103c004c157001200440c9817d00c22b42207c15716760e960b686f2860b09f41048639057a046c00b88f7074a305414d871f0292199a179c3b10a62164213ec72504fa0c14395427d84fa0a64182843f07f20fac232815702aa103c441427d8fa60bcc13e8c14881f112c3604405828e1b5a179c43f0c72101415c82bf057a0aec17981470d62055c346840f0d0510fe31c843d8a5e00b21dcc29d01c90df63ac813c85d30ee4074837c84b70aa42a2413b827604e41cc82e8824b039c092413f856a096a096c12d027d0d0e14b87e8846707e4119401b8a5a006a0bcc34302f110962978a1881670ab4059425b83f2096a201c28b080509ae156826a88230a5457241b7852606da119c29312b1056e119811c82b305640ad84f9057e0a1a202c3f907e60afc6234335853a13dc0ac815b066a1f4c14343358e4a0c1421682bf053a10140fe872f07f20fcc15f8489066a055c0aa865d08ea2e945e1817d17b1103e23a816d178507f60fe840f053a0cd420286a3028a19c2207c02503fa14b414e8335080a1ac40a2867883fb0c1427b83f907e6055c0ad840f053a10b419a82ef080a1b5c379823703fa1f4c0b68c15057e1d5424484751752083436182e302561b92207c3f907e60fac1fe874c880b0c141fc83eb0a310c1631c80bb002e0cd4182898907ff0ffc3374305866a1014182840f05760afc15583c3028e1ac434186a3079611d4296836903fe2c44260440f81760bca202c3350cde0cd41ffc149028e1952009c3cb00250cd608d84f706690fee295824a85ef0efc17b43f78796144a098c3c302610fc6294858481f703ec1bf43e986de1b2c36384490d790e7636586c30a5e) (ReplayFast.packedGroup 6 0x59c495852f1259059e295852d1251045e1e5801b06ca059a035c0470786160c30b84d301d6055c08c84f7042613341728117131201ac4a04117808e027616981170139073e0bc89408323064423f818c80d30f0c03441578fd6011a072c48104ea17fc1cc87e509ce1394072815708a903960c887ec80d3073c16482a9023213dc2b880e50c2e166c26684cf155607f40348c5901be088400a813081cb0aa430b845f01ca13340f141cf839e08143d081e383fa139c3f64047808e07cc16941a3828e052441440b1858e068c152808f03820d24058800b13fa2ffa0e0c0fd01d60df2023ca6b14ce1ff40a48891008e060e15d85b28253237c2648910808f011c53340ed98aa147a023c7fd029222443fe8147008e1ff410981df119a22ec48889210526068429580ed184a053c03888df0b2218442b9815f0361011e3fe8047119a024c47d82131242004c2a3891c802714ac1b084490025011e04981830426011c09a8129133629345208a5113a606fe00d8c190b21060e04784bb01de020e04181828253063c4d38a6914da0ad409440438642010a0ccc199008506f60ba83ef07c6135421541bb833a153a0dbc1bd03820a1a076c8cd11f6148c45d408f81da023c501404380860f820d3c0430a690666021841c830b11d4224836303fe1444252826704c630020bbc1f7034206da0aac217049d04ee4b3815f13b904d6295852f151104be296852b150d04a61e5852f0b95035e5d8823516f5014e2f6817300a601f2028c4470b2d012e1e18b0a8087012c39081490c76010c09480d7008604a4279805100961c841d9811305ba0b6c577812f0e4e04d421c86210c2614543bb80510da2161435b41358e420f241e58748825f0af410382f9080202bc085810104f207b2094c04b0e4205240a280510766044c16e82db0d6604bc27a83cb0c3210e430d86130b0a1a1415d83750aaa19fc28a86aa8087012c39081450d2a0afc2aa85a50e3a20dc39680f50792135c0214095857a0e5a028c04b0e4205140a48051012a14b4097852b02521fac577839c825f189c57786a480a3012c3908149028a014431382bf0aaa2bbc355852f0d49014602880d78fd61cb2028c5a501ea20dc26b85210e420f6402880d682531fac3ae40d78e4214bc0218744812b012c3908149028a1acc32887eb15de1da4297876280ab081c1694051906e0e4c0eb84e7005613b402880550e3a012c089872107660ac42e1883709ae0b7416c809480ab0b5c16c8abf1592105455c818115510146616805500a2035a022c2bd0c02040c17782d3022209dc10480450152095204ac36f070d010e02583bd09e6044c16e82d905b6010a03fc4d713fd00d61548035037601fc098408b82ee307a01ac035037e15a412d407f8482096a025c04b0e39011e1078046809719a4390804b0e0e012c03f863b01160d8426980e7183e01c404a814707d1022e390812f140604a404584f3026a18ec04587070792280c03884f305ae0b7416c82db06c20cdc2d685b10b8211142dd82e1022a0de407a84c309920e6c2a48688826b0f2403882d705ba0b6416d863f0e160d8419b85ad0b8211141c1811501ea0e9a097c129011613cc16b82dd05b6039c0778135025e01c439083c902761c2c1b083370b5a111408a81df0d3104ee39083c90536022c27982d705ba0b641bd81a70b6e05bc13482710b82175c17882e102760d2c1ee83610db904ee16b808b05ba0dec2df853d07b60bbc04a86eb0dba091c118412f81ce04a42798135025e1c3438583c9034e04540ef868e826b03bc323863f0c5e0b7c109839c825f0a6c07780e701160b5c16e812f0e6e1b9c1bd84c90b76183c016833114aa1b142238184825f160c1cc8361025e051c1e486990332078a097c2bd12ad04a616b82dd05b2192c38a875106c20f241d7812901ce1cf41bd80950b6e01c403c85c10d9a0e0c15280f5028e04bc0aa86aa8253280c3a883af07920d8416b82dd05b20b6c03883370b5a17041c180f5028e0e6c355408b87620eec386408781fe04140bb407f809604d40438c1f09a61bf403f80eb011604a409d82010d3104ee26980e705ae0b7416c837b0b6e1704178869509a603ac37e81eb06a21cc426e86ec8253134c07580e70dfa0b5c16e82d90e6e1a7c1bd81eb06a216dc3ab86f50b820f3c26e838081170ee439b83b50e19021e04383ab07120e341bb8c0b068a1d42043c2d705ba0b6404380e701da03ac04586ab0ea21cf4056835106f600f437b85b70ed2170426e82f08117021c07580ed01ce0b5c16e82db09e604a41bd85b70b7a1704271813b00e2022c12e868f05aa19fa12ec07f040302b4005807c827704ec0ef869e827703bc07580ed01ce0b6417080f50276097429581e384261aca09dc0ad027504a639b8699015a0d4401e86ef074a1d0426e81e2810f04a434c8087140504a610087510e1a1a7c0948087810e01fc0c1412985ae0b7425d81290dce0a9426486c506f230f4198420185ae0b7416c82db0182280c1cc8071010e01fc04581830d5619fc3478451067a16b427185c10c220bc410084d713fe1aca0c1c00b073504d6025826d04f61cb418c83b905ae0b7460f84d30306039c142837b026a16da13dc04b06320ee413682d705b61cf43858c1f09a6060c0388285026a16b413d833c826b)))) (q (q (q (ReplayFast.packedGroup 6 0x11b41a9400193be0924538819503e6083400085ab040e001c4d4889312d20a340d0851502be112c2554007842209240538187000e09240f9820d000216ac1038211014e03e45988a7281f32c4c15e8977151a26cc454828b034213cc089844114220bbc13b8a1a814f001c1088207041a00041248003031200f404f80f9038e066405380c713dd029e00080070312092410682070422027c0e382bd059e0a240cc803d01f2000c2d580a7018f08c424f88a0814f027c23781f3049225dc54689b31152068427981130882148450840078422081c00085ab041a07cc12480070142032c063813f030e29bc053889303160a340d082a90af215bc0af818d093e06ca09fc9df000e031c06580a1000216ac11b8211040e08340f98249027e065c449896914e20a341de84f30342057c0c6849b033a110415988ed18b2171c0e38580831b00e42e48140827f0afc050823712ee2a344f58923136622a414581a109e60ef4159818d088e160408e832508de11042748a10800f084410380010b5608341248007027d061e0c389ee827f29bc053889312d229c409f8a72814f272c4da400793be00042d582370422081c10681f30492029c1ab8a6f1352224c146896914e2242451181a102be13cc1de844b056610c42e68007042e17ac50481e10945029e1248a7103e6083400085ab032a065c449828d046e13cc4b48909089606840af82b30b9a029c10b8a0904560cc20e3cc6707c630720cec44b0342314c0038578832f081c4d44195842229ba0c6c1a109e60a2c00385cd0af2085c62981e1142103fe07b824d026d035607f821e814f029c06a4007851e13cc3058228800300041068968800306341088001049206ac234851d040e001c0ca89f113aa261c4f789f305260d2c2cc4195849206ac28e846902be2e8a003c165189a2c4c003418d84220004124820d040e11a428e848d1626001c5d089eb030e057c0c5c43312f1061e57689f0800f0c040bd82f517ea2c240c58bbe8003000400182110b4a0924106831508d2147401e80070602082c4504007830e001c13083e302c90626065803c8007032401e4001841a000c0bd80c901a20002001c20d00060c04124821108d2147410388a1084605d41308330830f0e240c38189033a2baa0c3cbbb030e2c12003c38d000e064c0ca8b04800f2bd40cb8bd080070924108820d0a3a11a410381c7071a05940b1830f07c60f940038003091606342748108871b2ddc5cc819d15c10e265e88af503162eba1c3c15f117900060e38000870322f40af88e0809f0354027841a86fb031c01e424980320922014c02902210d1e60181da84932bbc1a3419988320922053c17b0e11029605380a503310d1e537842d05c60b4c012829d07021fac1778b3312d20d8c2468347130e17744c6434786c607cc1a3823706fa0a444ef81a109ea11045044347983e185c12c80cd02ea0d1a1c0c1f3004a0a744bd89f3136e0a2c0d0815f0fd60bbc4938b33142a04542468363156211021bec84d10c222b4095887086f30a442f3436386c629ca1b7c9b702da2852171cad704fe0b8a1b1c47513510d6e41b809f09ca13f43f14353883217241a942a9802e29ca017c2a9078616bc017427386fe03a42a9424f842e13d422082730a2e162412742c38586286a05ccc070c020f1c05c4359819e00e2199c21d14a50cae2ae813682a70d6c4ad415182a2054c17e424386660cac2b3418588ea090a05fc3bb0892061405f84bc86970ad41a543518faa0da4502434b88ea12820fdc52d03f50a8e3ea807512a106960d2801c81e3167426882a308fa03c456b434985361002162cc59138a25541624345914e14b4451433d916214ac4574135826a14b42978a78826b29d42958a76825f04bc09a8a8a866f09dc130825686630afc2748b0d05dd0ca60fa8a2a86431824194860e86330a6c17742638422098a176c2ed0bad0c0e1af8a6885db182c17642ff9416006c3d74131853a0bba06ec0dd02610bc64e785d48113080c04442ed92ce166453542e1849621b216fc3c914d90b763cd852b0f310b6e3f0852b0fbd0b663ba807910690b5e416852d10610b56459852d115d0b261af833e85630d7c15285750b3d076e156816d03b50a961d7850d0a160e4213ec7850a561e0a13dc27b137a14bc4dd427b8a5614b44dc427586be2252138ca5b0a5e2972136c361100508ee15a84f5047509a603c848484cf24a42cc88be84c70a74268859d08fa2fe4078c27f01e109761ac835f146101de03b80791071091647f836511e907f62948244830b14a40c240e583ee07f2034c0e500d106461f68190802f07e400b416b892610f205cc0a1017100ce27a803282630bb417581988067068401940fb82e6106a019c2910226085c07d402f82d600cc017813084b72014295880284ab205c1af87f8848f026458342418732317a11ac52b150108c601c817f84622bc40bf8baa8463064c4e841fb8a5629620ddc27d046206240ca8b66830307ec0dd8af703162ec20bec039030206540be8bb483032f3c0c08baa84630bfc5cf422191aa14ac46942058b6a2952100c361110107fe1d983ad111d07f6400835f0fdd01b6221806d060506ee0dd81fa83ef0da41b08a3a838b2b5c268859d05a607142ac41eb828a1dea0e6c16d0399078e1ac8bfc82cf) (ReplayFast.packedGroup 6 0x5243d2402786d21e8a011c11709fe069411181c70b4e013c0d183c9008603bc0a78a0300522bbc0388a29048e05a401380ed00460f72021c223038e169c0d1804f022e0a5c0d28a2915de010c10e806512160f2421280ed0c12183c3088bfb0b7615cc1f88233106224640ae812306e6183411c40658792069411f4043838e2bbc51482230b4e068c1e4804f022e13fc2798297034a091c14981a100861a84416892b122a23bc08982b5049607e41b981250c36187c310847908ee10e4305841f0af61ec410d8199089e0192021c1a105260f24279842501da1824308861317f615dc2b983f1046620c435788f312320584089837900e60ab40ed837305fa11cc23884390436010a123c3c9047f22fc46181eb811a05a20e3c015034a071a0d4c81b02921e1a08bc11703be045c0778a0300e2053c2b881a50446230448081a90b4e00a40278aef11e224a41568a2904d506a600a81178446045c00385a70fd6065644b81491005045e51481a5044606542d382e315de013c08b8168832b0b8c0e54153823e08fa06ec84102921eaa01fc19502921e8a00fc0f706e613cc1e6811506be11241ee82a5035217542eb8613063e0c742ad85c10996176c27d81370d3a0e0c0a9833904ca131400f84df007e03720d2ca29010e0a5c0a281470446069456d8aef03461df43c282ef02121dd20d2c22303d6169c02782e3028a093444c410981ee065a013c5d50bae2fec30580270b3223a447d824b1205009e478892d0496247a00ac0ef1406053c56a80150666009c084410f8552043c44a419384d2108445a40998132091c57b40998132162c5bd4099832602645cf406f85f2040407e85d30746042c05782c700be002c03781a485930524100424197f60fea0f6c369100504e61e582de80cf04e409e80670b0100c62c08031048106960d281ec856329dc1b4880485430064171427187920da438c899684c723cc29588f0836f245421288b88347001c0db827104c615c40d187fc84e32bbc02341b7823a001c4838145028e1ff40db8879112106de48381450566045414b82e304e20a844ba8a87114613cc0a780ef0976293403881b68543241c0a282e3112209c40a784bb00e20a841af8c0b07560f3417683dc8543257c0768a4e84e317c415f812e84cf16ac03541b7834206da092c11302ce0ebc0d0807b052209ac13389290c2613cc29d8125036d09ae11380ed125909862b9837884bb1eac29587ac836f16641498451036d08fe40d8831105a0ad411341eb828e07aa0fdc1fb04e108d616a852f067908a6114852f046908a6541852d14fd085641a8a0b01b621a20fcc2b5068e0fda08bc167125224b408b891683b3264c3cb41cb8f32052441741c7904a05243c841b98372243a076c1a103f203b421241b988ea242a0dbc6090c220bf42b98215126206e20ccc1a103ea16e20c2c44b0526061208fc291089a01ec158411d930a013e0038199009e21e446481451091013e464814510920664514811d15de09ec46483cd023e0ec40a7802902d206dc02781c7127610244cf41c787620d9406d83dd05e224ba027c27b1376268c12e804e836f24dc06d89ae833323240a387b4823f047451489bd11a605140a388510f7a053c0778a0315de21e401489a100e226e413d893d1362263c226835f04960a94310411d838a0b8a086c52f0591021e14b80ef0b66280c13f823e8053087415080ef0976021c014406580ca010a06dc3b1084a0d9429840b998160e7c0778119052e0ae410e81ad036e036a036c06d028a051c3b8406d903a05243c4404f879224fc08689bc800f001c1a18984800f02e4003804d8b4a03f41ea803d09f2046c0ef838b0fd6047403683c51399001e05c83d50596001c02685a501fa020408f803d0156002c02f8343039627fc08e877705a6071c0c4819909da013a0e5c3d5023608a205cc343017227920ddc94913ae16644fa40b9800e1ddc1a1811f13c225142968475003607e40d0861f017215ec13589be823f2bbc003c5fb06861f1c1a181cb000e0d0c0dd803d03ba148401e809f023e075c1698435095a058c18041bb800e0d0c3f582f4800f001c1a181bb03b2169407a87eb008e0f544ff84d7061a0f2421d826107b90766109800683770d0c0038521005600f40ee81d7086a058c0dd40078686001c0e5c1cb0292216a003c7eb057a0d0c2d98007029220cc432852310b1001e15e87e904ee0b4c50d80530b660d0c0ec83990746001c0c081bb096612bc2ca858083b30af43f48277143616cc3f5804706862ffc05081491066219c42a81a10496300c0ec430d86d22782180c3db02f90bd64f2852b13c5060618683010301043e41c810f112d0aa60a4819c84c317542e0869d04c109d62ea85d70b82182c34e877d10121e9428a880a84c30524447425394c209ac4b2422783f2089a126c2b5112e225441c847508960a4c2508424845b006c44a422b8f021e0c212876e84530efc1ad4227879611d4226854a843f09d4440420b879622620f0c2e1112106761b48894832f1374125834f0d390656421824b106906360a4889680fb040403e418b87a603dc26e8252827f0ef4279828b00f604fc2cc86090c260bf429d8226829b085c1568b2d0299061e10b82ad045904fe228807b084e166207cc29b0189029e51981b2800f)) (q (ReplayFast.packedGroup 6 0x244409482e881c3038406d80ec806323c405b803111a503b648e891501c703a40f740e1905a036c417406591be2394471806511b10366577800b004a0a740118b3305a607cc20082ef01b204540a280e501c20c1c223828b01da212430d81a10ade057c0d940e1911221ac44688850806211a004c2d301a215541418025053a13dc00483bf060e0fbc17d834107ae038c1d480e1022103b60f0889881cb219c42e885f0212215206cc025053a100417780d7119212340dc815f1749035e473811d11c6235c23a81f881ab10240b4408b834207d404540ad8516057c05640d3866a166205bc15f11c902be26980eb183e0f0c27b81190b3605641eb817907de2732056c25f045d02ae18981688153008c2128505036e1324471408b842e097c281408191c6239c00d811c80ff057c433407d801622da039c023128901be253843102d100760b882c101aa007202fc1491129011642181490f59010e43981cd10a100c612f816d01ad002e0ef800a804f0af414d81c10dfa022c056807c802f270412589e88017005c0058031111e002e00b8027000e002c0a480e90ffa0dcc0f2803f8fd6200a005c027000e005c00587eb008e0f2401f877b06c2020201fc779111608041794027804e169407a83d5002e002c299804302921ff43f58393007d010e01385a501ea0f5400b800b0a661fac1c98047043e017a013c017004e223c018c1490ff5009e00b800b0a66009c0a487fd07920dcc018800701d207943f587f7103209b403f4031802e009c0a4800b0ffa0f243f5865f01ca02ac0184027802e002c0218007008a1ff444288a706c20f2c0134045802e002c1e488810fd620e444b833f05921dea021c1390016010c3f5865f043e0202021c02310b5005e00b800b0099005e00b8a5f0086005c005853314ca28d40898045000e25944d282b50342047c09f8a61012a298a022c3c900de02bc085820701b20d5c1ee85d517f6092c5034043911e005e0058533002e04e40218045146e01cc1818967012a143c535407387ba175c2a8837f12cd011601189dc808704e41b9804301d20794022807f00e60d7c3f58aef14e901ce074837303ca01ca03fc4f501d20dcc0f2811307ba17542eb84450aa205bc04b837b065a01ce3f58a3c808b010c074837303ca04e402285d707ba28fc1af8a77012a29e2022c2bd0aa201141bf8555130101163f58a5c808704e415e8023000e01bc17c80af0216081c07a80d906ae010c0cb89be8087008c4a689db067e15544fc4017801614cc011885b002e010c039820b008a2262039c103020e0af410f8211059a177c13b80a8808b0f742ea8bfb15de019a021c00b0a662244105889905c2188428683dd15de087a00bc20b00de0be4057810b040e03d406c8357002e009e17987eb1149005e15e82f3002e065c2aa8872802f1fac459400b83fe008c0058017022605240138521008a010c3e487d905221fac10b880b09e614843ec803d01420b4c04f81f303d211bc0f887b6808b002c00b8149004e1ff41e485a501fa03d4290803d07aa044c0118373008a01cc2ff800703ba20dc07480f309ae079454f838501ba1f7c3de85c3042e0ab459640458ffa169407a83d50fd600fe1b983c9006203a40f2881503da0f7403f82748063008c3e34027802e052400587fb004e005c0a4800b10461ff432f800706e603a40f28802804f005c0a4800b0ff6002c00b87eb0046052402283570ffa0dcc15e803f004e040c01884470f62183c2dd87c709920ba2022c1490ffa008c0a483c907ba175c305804501570bcc40140458f9e1f3428a879c802f223c02285a501ea0f54005801700e6011c2ff8007106e135c34e80d30b8501ce16585a507aa13e408d83bf07260bdc19180e2802f169407a83d502b6011c00b805f87920402022c88f0016008c039805f0c02197c0ee80b701e60112040c2f3112d017e41180471132197c00382e10c36182c2c8805e80e7002c0ab800b0792005c1ee85d70c161fac087822a80bf06343c1401785521dea005c0170b4a00f4055800b00be1484039802b0046060200bc0810fd62bbc076811714ca04e40918601014229842c2861f0af6005c4b2412394ca04e40918a60822f03b4039800701d204f46038399024a0ad409c811706e6063c289861b0c161644535411781d2079408b815d8b0a29d209ec0e9024a04e4089813d14d203a41b981e514e904f62c2861b0c161644535896d08062832092ca7903ca0dcc53641238b0a187c2bd8253140d045e074861b0c4215440b786190a1a025c1bd831b07ba01c41738357069904061ee85d50b8201fc34e40ed80e626943f58073000e03a44d581ef134d02060398007010203b401e85210fd602844478839112e1644304857710da03be156819881db01cc3f58aef113208b430d860b01da227441d8425113d03b644c822d0c3e15ec30d860b000e03b430080a10b22210400b88ae81db078430d80d38c16164444b4081909201ce03782f9015e081c08080fd0102034a033c22d1091008e01183ab181607fa032c3c901b5013e494835f120100c609e803100cd00fe0f6881480470a5c3f48022804f13fc0238027007e22540a48800807f13fc02384250c12184c5fd850d07920f7415482b104961f5a013c3c9007e188428683dd0552009c3d440439076) (ReplayFast.packedGroup 6 0x2a4450589f512fa13d426e80f704be0532027c52f0a56282c4fb897f042e097c145804e80df01fc421402f983e00bc1ac40198032002a02ec21704be017201bc20d10f230ac140803680cb14a40c2405d855e03fa020c529017d00de10681c8806b02242d1402990f200a2019c3e3032100c608e8986803b0a9c0cd4017803a06a2005c0170016259200bc00b002e00c4019801d0536084c17781470f5a1e7c0848046806700c401a800b002e0074018caef0062002c00b81470f4500c6005896b0016005c0188033079a01cc14d840100ba16ac01b896d051e07f449a403792c606fc4994033801600c4109896e8063002c00b8145107100760a381450edd005e03e800b803a005c00587fb028e2412011c7f907e21eca00ec0170016008c01b829b042600d400e85b30b520ae42f78033008205a40a3836705e600c2020c04102d100ce109803302d2084c03585e500ca13242c881ef0812183c07384e1018202b41e087d480cb1e6440c81090fbd010610983ad023a00cc0a3836711ca239c46b85230796236c1ee826704821752019c78b0fa21f04084806a803b002c01b82130bde005c01a80470536008c0b4806500de051c01980c5003900ce06d81ef0812039c02087f4803b084c2f78047075a206440a810902be0d9401987df00720f743de83710baa0244612808517f60f7c00e406f8046002c00b8037006a084c2f7806502d201bc1b382f30536031405b8ae880df1e5c06d879880cb05a403281470f9e036c3e6403580161bf460f803505a6166c188845b002212c456a8061015500de03780170132011c00b806f07920264005802302d2014404682d3051613cc2c8840903de0bcc104860901d20d5c1b3876d0ee21de40af811503420acc01b8b7b044a0bf204cc82301360a74005802300a20bbc599815f16f62c5c12f809900f60a8a04cc2d910d502360e58147028a1e0a044c1d9028e05143c0406f811201bc00b800b008e0f240b4808d028e05143c080db0f05023602383c901c2072a044c29d002e06ba037c0230016005c028c0510f16015e0a4881e80a3051c0a28772809f1324228815f0409010e55785cc80670f2c0f5401795de013c1098051079a010c00580d500ae005c027834900a20f3408a80330516010c1d78a91150e29fc4dc84f502120dcc50581ad03e6057c03781e3145d01be0d085d50bae11142b781b3065e0ca202bc051079a010c1d7835f07ba176429c844d0016080c03740518066013c00b80430016084c09083af017617bc1a480890b320434304892b123a1a8448a88d117f60dcc0a582b50a360fdc069856509b2136c23b82eb034d00ce02782130046002c021801700660f340278349023a0acc02b805113cd015e1e6811500460c9c0da83af056601444fa81bb13da13cc149833f0c220dcc12185730c0d0146086822713f1013e0118043002e002c028804f079a051402b889d021a227a02bc145079a045404683af115e0cfc02b83731145015e2cc860909e6015c069408d828a0f340868896809f013c1e488291222143c48f404f809e20b4086882e809f0ebc193808d009e02a448b408d8a1e043448a4089864e24b402789290ba2234a028c033079a0514432810d10c500ce46f83c911ca0434471401795de008c00580430066023460f807109a6039c01285ef07860a7400b808900a1005e012829d002e27b44f389f705de04245054017983e01c401283af089a0d7c15283dd0c42175c265833b072a27741ee85d702de134c073829d05de185c3068016811b02340448c1f00e2134c07383c3053a014616982ef0be607cc0288a0a8113307c038844d06be0a942ba8088811b009414e82ef0802035a019c033053a010c011808d05de0264012840101a2051445140d1822a051443788a70256212a04cc29d00460b4c1778025166602640688145113903460a28a0b021222c204cc1f3079a0ebc226835f07ba176429c84a7085e1f9c0688098811b0a74177802501c900ce14e80430016008c0468025006502a6516837e80670a74021800b0aaa0bbc20082ab0066209c48a811f119500ce054882d125623bc01988d0815311341af8153103a0d54462408d903e238c08f84010239010e5778043011a02a401180d90b560ddc14d80ed148a291c1098a49080206144cc40ed879a16ac51e812d05e503662d5837713ae276414d85ab0426276c2008185023902a604680430b56002c01188db11f2240447d83c9048a0bca046caef0086017618c84d3183e0a1402e80230536100412c81750301010e57780d9001602a40768043057203cc0468145079a040444a408d828a10ec45988af056e0ae41e6887d06ca02341ee88510baa081c200855b17f609dc13c830907ee028423783e68087002c07e82bf05a6081c2fa8043028a0f3410a8103113a036c43b41038b22132430784e10159010e0a2804281fb03f40a283cd042a0404458889d0212228a080c0db02d103f60a288a510e622cc084889e81eb13a462c833104ae04140f340ed8152008c0768145079a218c06d885681db051443240e5828a0392054c0a9057203b4079c4e918b20b4c19882ef020a09dc0f3825681db002c0b4800b01da17bc070890c81db002c0118064815310ec005802300ca0a2c0b482d3040e00c4054860f0b7603841c783c91052))) (q (q (ReplayFast.packedGroup 6 0x1a403682bb007101a60a38003001620a4231853304e1015e00180b100150136026800980121dea026c03d0012200a022c00304960bfa021c00514f2010c0a38005007a1fac41840438006006400288190f0a00f6001858d001500de00280090fc100d600183750015009e0028a64803f001444c401d8792000c179401780e2007a00aca0b001b02e43e640058aae0012004c003003100160058003800a000c0e2800505c6000a002c009026a28a4001c0170012005400187eb000a238c29688e6800700540068017000a000c00e80690fd6015a00ec017000a001c46e4015801a005c004800500e6077c0a4806e801300240788015000a00243f588dc802b002407880168013151c002801d15b6001c0018015004e0024002801d15b6001c01a8149008500d60a380268067151c0434027801200d200ec009000a0bd200bc147001b001400187c68013084c0048005000628a40284009800a0e4c00340058012000c006809d002e00340a381490fd6002400282d6802f000c0028009100a14b4400400d8012001409a4009802e0a6c54283db0446000c17782d30a8e0314004859b13121bf4258800d00c205cc11840098446005c14d8547018a077c177801d028e2a140028221037a098c0b6825f16b6057c004401d802e0a6c542822300060bbc169854703be031400e89890dfa0044006806101f500760028223000600cc16d81bd05ba05b412f8ab500aa097200bc027006e088c001801d0fd6005a013c0450292051c001803d0356026c01b829d04460bbc3f58b330326009a022c28b035600dc14e8add007a088c00182ef05a61fac59981f3009a057c0a2877101561dd201ec823006f00140018547006e03742958044806f0a2c00282d303e6082403f8147029200f402181a1057a1fa413b8a1b00a600dc156816d04be2acc1278025116501fe002828b000600cc13e81a10226051416e82bd0fd209dc50d82db055a009412f824f1031007610782d105020072013c0271042097c587405f82da097c58c404f952605ec550403d90a214ac42940358006096a019c0030f7e14ac3de400580661fac0018033013e148401e80a108de077c00287e903860b4c144829903e600d42978194806b017c01a81130ef500d63d488150fba1eec279821703e100ce1098033057e0014001803502d600e2019c0330a5e0afc0018213007315540464033800a000c400402b86d20d8447f400580660e4c290802b03ae10d41ea82bf0446000c1ed847b11ee0b4c00284ad02c605f2019c2bf0aaa084c0198149009e2092019c04f00061e64109828f000611ec3c380330eda0b4c089820900721e24012878c809f084c0a28147022a00cc23d8003011a005c169828f041200e43b880250ee901363c987870f1a1e3c027876c807313a415f8331066e0bba017c25f02a90026461852b1181000e001804d15de04bc1ed82a10fd600bc2d5845f08c60d140b28009028a00e446f815f117500be001804d15de04bc1ed87eb02620a8421682d3041a00bc1a2814511f622ec4758911009e237a017c259183e00bc0ba80cf019a05fa026c04d057e2bbc16985550be20b3c13b82890132081c15f85f5000608340f985ab07b601fc41b809f06fa0624254813b0281013615f800315de084c16985550be207cc1068207059e09dc14480990bea013403fc07f028a01cc4668085123901fe452852f114501f610b81a102be05b412f8aa30a85013e145815f009d0156145808a80070154001407391ca14bc471406f90c614bc432402583ea01fa001caef0006025400180730a5a0094037800700fa0a84433814511cd01f65778025012101be169820d03e6000c039852d15de0094111807d01220a74599806f10a6051446a406f8a5a02a40a28223108601bc43a828b0157068430240a9906223cc48c88c302260a3412f80e90342057c55381868007000c16982ef04ee026615f80f480070afc2f880730a5e15544f182bf0aaa17d4039852f004a000c04c8851028a234a04cc2bf059e0a24169820d03e615542f88025010b14bc0428113028a23c4460816d04be085c15680b703422ad42e68495088102164178873108205b412f829e80070b4c10682bf0bea17c40398aef106e027c0c4800310fe12a41f28165018d01ce5778073010a0256177829d026902160398aef004a021400380910542218c0a288e2810b0b4c10681f300e62bbc0128223010a024414e855516660aac04a884f028a234204ac09502260514146892b117e23bc0d0825f049d0256505883f105a085c0b6825f03420a2c0af8602812308d40a28166810b01cc577807d8fd604d2039c2bf0be22bbc1ed80730226051403e88d111c60a3415f85f111c60b4c2aa81f3041a0b3c49488bf04ee01fc07a88ee80ff057c0d084f3055a085c12f85cd0a02150a03ec2bf0be214843bb802b007a21fc16980c901960f940b2823080e72bbc0128894809f085c12f8272808720c4295882e806f21d42958872804f057c40d4025806e166c30b840b008616ac2a6846707ea0f0c0608583004a13dc08c802701d60b940e74043806e009404a80ae806f2bbc1a4821304f616ac14d85b305de00dc16981fb04fe0aac15e8377045211a452981f302ce03e408a804f00e614b44fc8a1713020a2c0af8217034211340214073822a) (ReplayFast.packedGroup 6 0x24c0f9820d000200341038043052e068417785f104fe294c04a80410066020c022844b03b60ef402685788083124c008800b0126028a012c04102be0a2c0bd81d100b2012401c8085009e00945b3405d80c200bc0314055892613fc098801c80a30584263844f014d00f60af8018807302140b68038803b0024028802b00ba151c16980bb003a03c405d809b007a07cc14e800d16661fac011c0470122008c54b806900e2021402a804080d306840a1829100da01a40d883a10ad9017601588230011005e00b8006807b02ec01e40378116050c01b405180ba002201ec077007a014203cc05703be20e202ec09300150136305856f052614244c881b2808701740268529006100f6021808700f600f2021c07900ea010a054c3d303f9028e294800881430d0c00082d2813f01b40a18084801b00341048011013d011e02b8143008d008e0118143008e057c020409f801a081c0054027804e050c003409d9452000204cc2ef04ee0b0a033c03700e2019c182806e8007000c589409580060d8a000c0030001024e00182488123000c11b408f80061472046c0031401022e00188aa8113000c51c408780061fca042c00310e1020e0018a148103000c489407f8006283a03ec00314f501ce0018a7c80e3000c415406f800623f2036c00311d901a600188e080cf000c49140638006251a030c00312a50176001897880af000c45e405180062582026c00312ed012e0018970808f000c41e4045800622b2021c003110d01060018860807f000c44d403d80061dfa01cc003109900de0018924806b000c52b403380062a3a018c00312f500b6001895309ba25ca015c00314dd009e00188928047000c1c0401f8006288a00ec06b030600160018005003e00c43dc801d0686233a00ec003135a0dcc2b889b507a2084c01989b7136605ac00e898d01ee13742c7824a803f001418c801f0686006a00fc213003e15c40a780330046004400187950fb6204c3f9880f07a203dc26e81fd08ea09940b685ce8047000c4928a1310222a3c54680a3164d007e00187cb138623844f980a3026e158c2b084750af627bc2a380ef128d007605c83328037000c4ef4019800625a2002c1df000900560018a428027000c5044011800600b2003c003121100160018011000a0a3c27f82230536151c16985b304260bbc0f982ab018a001c0de8013119e244c45e88ed070e132412f8aa500f9004e111829b018a04540098003003213244d68a0f0146005200cc0190006263449c80f7042e137412f80ad06d6094200cc00301460054504401380061ee440384c90025005e00180a3135100561598115051e13cc07b821709ba04dc2b1855d0ac2157c20f857b0b1207540594011800600b40018005051e1ee43ca880f07a2084c403881309920edc1f88529082d003600189a8800b003400889ab000a003400880030536204449280a3022a151c4bc82ef142608ec195401185360bbc60f882300962b540b98c1f1046012c56a82230dfa058c169801100c2106a009c0030f4e1f6c145807c801b000c016800b80061ffa002c00505360bbc08c84f70c2e166c60f84d301be018c14382bf000d00260018a70800f000c4098927136e0dbc50a80a300b900161098a788007000c0058375001a000c00c800902921ff4002800701c61fea006c009000600640a481450f2100160048003001600141ba80030032002c0908007011a071402840058006002c1ba8009000600140a48019007d0016001801900160484046806d0a8e00140a48003003205143cd87fd0242022400d861d0b1204c43c684dd005d0026001800b06ea000c0058039001a00242a3819d003e019c001801909fe011c1e483b10e310026004800d8006006401c84ff0016011c0478093001a015c003801301ce07bc3fd8015146a000c00c84ff0016011c2a38003002e186c3058b1514c1005e0138a6107f601044c540158006002c14c82ee8027020c501400d806a000c0058093007200340a380130a8e00aa009c1470006002c049801909fe011c1d880050026240c46382710a8e23fa009c1470006002c00280151232232c009854712290056001800b0a8e000c1d8801909fe002c02383c907ba17545fd801d028e001404080b9002a24ac1fd8a0a802b051c00183b1003213fc02383c907ba17545fd8005003a020425d80710bae132c224895d02d100360068003001600e42a380030016024c00c84ff008e0f240028255002a1fd43c780230fe2042430d83510c1602e42c887c4802b000c0058093000a006412a84ff008e0f241d8835f10121e5c1b98115021200f400a400d8006002c2a380030016024c00c803909fe011c1e483b1000a00343fa871900450036001800b003200e427f804707920014021811d001a202440687930f9211240fe8475056a02e429f82650fb2062c0e98562801b00e4001800b0086047400c84ff008e0f241d883dd0baa2fec00b83f1001a011200bc003003200e427f800b008e0ec4002864f102e1e6c3e880b90976005c01b40438006006427f804707920014147801d101220340fe87b6807b13cc2c884c9064100e601c80030a8e002a01cc04d008600e444b80bb0796000c005809306ee01ac01a81f707ba175401e8bfb02ba26e201ec00304e226aa01cc04d008600f43f580bb0112)) (q (ReplayFast.packedGroup 4 0xda002c0070412124c002809900390016104820f000a084404d808900ee001c0068013001201541ae845102ee15d4285833906da2c8c25784611642007c0208acf00762c7a009c343000d0026031809900a6017c0304007804e00160068211000700140354001841a00640498009041a000c0498211011e00ac05080010026005401983b70526141c3088573005200340e8800700ca0b1401a83790089004e00180330126083400682110142004c003c02b000e019c037807100ae09843084013841a006400a820d012600cc0018211011e00240f9800d034200ac1db82930a0e18442b9851f0466008408a84f30566182417e857702a20144250847108e6004c077821904360292001c0930012000c108802a8007000c225820d0031000e006820d009200fc0508015076e00cc283860917f6000c02b85e3013a00c2001c00d03a202840008003011a0ab415982c500d9000e0068049041a00fc019801500020edc28381d1092628a400184a0809302d4000403f852a0a4c41c4015800228a4006821100560834050809300fa012c0408073052602a403280150b5600fa019c2110065007e18b801e8087016c00f40418616007a003c1df000d00160e88004807f0edc1de803e806700ac16980330926004404e800a80670b4c24980110016) (q (ReplayFast.packedGroup 3 0x140098223041208440f9800f008e010c00e802500ea1654011401d95b205b404f400f82e6003c09340038006003200dc013000a088c107820903be014c00d81130072013c55080c308da2a6200dc009000a0a3c279800d041e006c0308019055a085c2e2802e8037077c0098009000a0a3c279800d041207cc00d8039010a0ab410b825f07422cb42b5856d0af2067c19480bd01dd006e0098009000a0a3c279800d03e601d40d8856d0aea0e8429d809700fd006626b802d106e00c200ac2090131004e107803d000b004c002814f0035004e00d85f1057a009a004c493003a0ae42d98209000a208c249801d0132) (ReplayFast.packedGroup 2 0x1800b00020b4a001c01105a6083c0068009000a088c001826f0342001c099801500f20064030805d04be161c2bf84110095000e1088003001e0054013400f80120014111820f0412084400d8003001e05ec2e48163047a077402180171391003e107800d0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17959 : (runProg 6 (evenMask 217) (s17959,get4 s17959 0) p17959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [12] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 33] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h76 h80 h84 h96 h103 h108 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u92 := (R u124 (R u96 (R u76 Z1458 76) 96) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s17959 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4879 u39 39) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1213 20),(R Z5671 u100 100),(R u20 Z1213 20),(R u20 Z1213 20)⟩,(R u49 Z2525 49),Z3857⟩,⟨⟨Z277,(R (R Z5157 u39 39) u103 103),Z277,Z277⟩,⟨(R u93 Z1490 93),(R Z5849 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2822,Z4196⟩,⟨⟨(R u76 Z543 76),Z5283,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6858,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,Z3169,(R Z4576 u100 100)⟩,⟨⟨(R u20 Z993 20),Z5508,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z2210 u44 44),Z7525,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3566,Z4764⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5061,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1304,(R Z5760 u100 100),Z1304,Z1304⟩,(R u113 Z2604 113),Z3885⟩,⟨⟨Z300,(R (R Z5178 u107 107) u112 112),Z300,Z300⟩,⟨(R u93 Z1532 93),Z6349,(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2862,Z4237⟩,⟨⟨Z671,(R Z5302 u107 107),Z671,Z671⟩,⟨(R Z1894 u39 39),Z7010,(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R Z3259 u128 128),(R (R (R Z4631 u39 39) u103 103) u112 112)⟩,⟨⟨(R u29 Z1044 29),Z5557,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2318 109),Z7557,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3639,(R Z4803 u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5100,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1360,(R (R Z5796 u106 106) u107 107),Z1360,Z1360⟩,(R u113 Z2714 113),(R Z4024 u106 106)⟩,⟨⟨(R u16 Z362 16),Z5220,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u93 Z1590 93),Z6537,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2928 113),(R (R Z4338 u39 39) u103 103)⟩,⟨⟨Z776,(R Z5433 u100 100),Z776,Z776⟩,⟨Z1953,Z7205,Z1953,Z1953⟩,Z3373,(R Z4671 u106 106)⟩,⟨⟨Z1132,(R Z5591 u106 106),Z1132,Z1132⟩,⟨(R u109 Z2364 109),(R Z7626 u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3716,Z4826⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5122 u112 112),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R (R Z1436 u12 12) u32 32) u60 60),(R (R (R Z5819 u39 39) u103 103) u106 106),(R (R (R Z1436 u12 12) u32 32) u60 60),(R (R (R Z1436 u12 12) u32 32) u60 60)⟩,Z2778,Z4144⟩,⟨⟨(R u65 Z441 65),(R Z5242 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6801,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z3021 u60 60),(R (R Z4439 u39 39) u103 103)⟩,⟨⟨(R u20 Z896 20),(R Z5476 u112 112),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z2045,Z7493,Z2045,Z2045⟩,Z3464,Z4718⟩,⟨⟨Z1173,(R (R Z5628 u39 39) u103 103),Z1173,Z1173⟩,⟨(R u49 Z2505 49),(R Z7747 u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3771,Z4848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4885 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z1236 96),(R (R (R Z5682 u39 39) u103 103) u112 112),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u113 Z2552 113),Z3873⟩,⟨⟨Z286,Z5161,Z286,Z286⟩,⟨Z1500,(R Z5859 u107 107),Z1500,Z1500⟩,Z2835,Z4203⟩,⟨⟨(R Z564 u107 107),(R (R (R Z5287 u39 39) u103 103) u112 112),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨Z1819,Z6874,Z1819,Z1819⟩,Z3183,(R (R Z4592 u39 39) u103 103)⟩,⟨⟨(R u20 Z998 20),(R Z5522 u100 100),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u45 Z2297 45),Z7533,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3575,Z4770⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5067 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1316,(R (R Z5779 u100 100) u112 112),Z1316,Z1316⟩,(R u113 Z2615 113),Z3984⟩,⟨⟨(R Z322 u39 39),(R Z5183 u112 112),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1536 93),Z6367,(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2870,Z4246⟩,⟨⟨(R Z718 u80 80),Z5308,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1925,Z7054,Z1925,Z1925⟩,Z3266,(R (R Z4636 u39 39) u103 103)⟩,⟨⟨Z1091,(R (R (R Z5561 u39 39) u103 103) u112 112),Z1091,Z1091⟩,⟨(R u109 Z2328 109),Z7574,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3649,Z4809⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5107 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1375,(R Z5801 u106 106),Z1375,Z1375⟩,Z2748,Z4036⟩,⟨⟨Z385,(R (R Z5227 u39 39) u103 103),Z385,Z385⟩,⟨(R u93 Z1594 93),Z6579,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2965,Z4356⟩,⟨⟨(R u16 Z792 16),Z5439,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1969,Z7307,Z1969,Z1969⟩,Z3386,(R Z4691 u107 107)⟩,⟨⟨Z1142,(R (R Z5610 u100 100) u106 106),Z1142,Z1142⟩,⟨(R u45 Z2383 45),Z7652,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3733,(R Z4831 u106 106)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5128 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1471 29),(R (R (R Z5824 u39 39) u103 103) u107 107),(R u29 Z1471 29),(R u29 Z1471 29)⟩,Z2784,(R (R Z4159 u39 39) u103 103)⟩,⟨⟨Z478,Z5249,Z478,Z478⟩,⟨Z1723,Z6812,Z1723,Z1723⟩,(R u124 Z3032 124),Z4468⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5483 u39 39) u103 103) u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2050,(R Z7501 u92 92),Z2050,Z2050⟩,Z3503,Z4731⟩,⟨⟨Z1184,(R Z5637 u106 106),Z1184,Z1184⟩,⟨(R u113 Z2509 113),(R Z7775 u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3826,(R Z4864 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4896 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z1247 96),(R Z5698 u112 112),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u113 Z2556 113),Z3877⟩,⟨⟨Z291,(R (R (R Z5166 u39 39) u103 103) u107 107),Z291,Z291⟩,⟨(R u29 Z1508 29),Z5871,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R Z2839 u103 103),Z4220⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R (R Z5292 u106 106) u107 107),(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨Z1828,Z6949,Z1828,Z1828⟩,(R Z3208 u128 128),Z4608⟩,⟨⟨(R u20 Z1002 20),(R Z5542 u100 100),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u45 Z2303 45),Z7542,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3593,(R (R Z4776 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5072,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1330,(R Z5785 u100 100),Z1330,Z1330⟩,(R u20 Z2647 20),Z4000⟩,⟨⟨Z340,Z5189,Z340,Z340⟩,⟨(R u29 Z1566 29),Z6387,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2882,Z4250⟩,⟨⟨Z722,(R Z5421 u100 100),Z722,Z722⟩,⟨Z1937,Z7085,Z1937,Z1937⟩,Z3323,(R (R Z4647 u39 39) u103 103)⟩,⟨⟨Z1116,(R Z5575 u107 107),Z1116,Z1116⟩,⟨(R u45 Z2332 45),(R (R Z7587 u92 92) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3674,(R Z4816 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5113,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1383,(R Z5806 u107 107),Z1383,Z1383⟩,Z2754,Z4047⟩,⟨⟨Z398,Z5231,Z398,Z398⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z6735,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,(R u124 Z2985 124),Z4367⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5445,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1974,Z7311,Z1974,Z1974⟩,Z3452,(R Z4703 u112 112)⟩,⟨⟨Z1148,(R Z5616 u100 100),Z1148,Z1148⟩,⟨(R u45 Z2395 45),(R Z7718 u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3739,Z4837⟩⟩,⟨⟨⟨Z247,(R Z5133 u112 112),Z247,Z247⟩,⟨(R u29 Z1478 29),(R (R (R Z5830 u39 39) u103 103) u112 112),(R u29 Z1478 29),(R u29 Z1478 29)⟩,Z2791,Z4174⟩,⟨⟨(R u76 Z499 76),Z5256,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1736,(R Z6831 u92 92),Z1736,Z1736⟩,(R (R u124 (R Z3100 u92 92) 124) u128 128),(R Z4488 u106 106)⟩,⟨⟨Z979,(R (R Z5489 u106 106) u112 112),Z979,Z979⟩,⟨(R (R Z2082 u100 100) u112 112),(R Z7513 u92 92),(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,Z3530,Z4754⟩,⟨⟨Z1198,(R Z5645 u112 112),Z1198,Z1198⟩,⟨(R u113 Z2513 113),Z7808,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3842,(R Z4869 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4903,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1266 29),(R (R (R Z5753 u39 39) u100 100) u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u49 Z2587 49),Z3881⟩,⟨⟨Z296,(R (R Z5171 u39 39) u103 103),Z296,Z296⟩,⟨(R u96 (R u93 Z1528 93) 96),Z6049,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,Z2847,(R Z4227 u106 106)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5297 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1837,(R Z6960 u92 92),Z1837,Z1837⟩,Z3233,Z4620⟩,⟨⟨(R u20 Z1006 20),(R Z5552 u106 106),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u109 Z2313 109),Z7552,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3613,Z4782⟩⟩,⟨⟨⟨Z88,(R (R Z5094 u39 39) u103 103),Z88,Z88⟩,⟨(R Z1355 u92 92),(R (R (R Z5791 u39 39) u103 103) u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,Z2681,(R (R Z4018 u39 39) u103 103)⟩,⟨⟨(R Z352 u103 103),(R Z5215 u106 106),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z6415,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,(R Z2891 u128 128),Z4316⟩,⟨⟨(R Z771 u80 80),(R Z5426 u112 112),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1947,Z7092,Z1947,Z1947⟩,Z3335,(R Z4659 u106 106)⟩,⟨⟨Z1120,Z5582,Z1120,Z1120⟩,⟨(R u45 Z2336 45),(R Z7611 u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3708,(R Z4821 u112 112)⟩⟩,⟨⟨⟨Z141,Z5118,Z141,Z141⟩,⟨(R Z1409 u92 92),Z5812,(R Z1409 u92 92),(R Z1409 u92 92)⟩,Z2771,Z4130⟩,⟨⟨(R Z404 u80 80),(R Z5237 u100 100),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6793,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3011,Z4423⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5469 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2041,Z7489,Z2041,Z2041⟩,Z3458,(R Z4708 u112 112)⟩,⟨⟨Z1169,Z5623,Z1169,Z1169⟩,⟨(R u16 Z2445 16),(R (R Z7729 u92 92) u128 128),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3761,(R Z4842 u106 106)⟩⟩,⟨⟨⟨Z263,(R (R Z5152 u100 100) u112 112),Z263,Z263⟩,⟨(R u93 Z1486 93),(R (R Z5837 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2805,Z4186⟩,⟨⟨(R Z533 u12 12),(R Z5278 u106 106),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6840,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u109 (R u93 Z3147 93) 109),Z4508⟩,⟨⟨(R Z986 u84 84),(R Z5501 u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z2157 u44 44),(R Z7518 u92 92),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3538,Z4759⟩,⟨⟨Z1205,Z5652,Z1205,Z1205⟩,(R u113 Z2517 113),Z3850,Z4875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4881 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1214 20),(R Z5675 u112 112),(R u20 Z1214 20),(R u20 Z1214 20)⟩,(R u49 Z2530 49),Z3861⟩,⟨⟨Z281,(R Z5158 u106 106),Z281,Z281⟩,⟨(R u93 Z1491 93),(R Z5852 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2828,Z4198⟩,⟨⟨(R u76 Z544 76),Z5284,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6862 u128 128),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z3179,(R Z4584 u100 100)⟩,⟨⟨(R u20 Z994 20),(R Z5511 u100 100),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z2211 u44 44),Z7528,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3570,Z4766⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5064,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1307,(R (R (R (R Z5763 u39 39) u100 100) u103 103) u112 112),Z1307,Z1307⟩,(R u113 Z2605 113),Z3886⟩,⟨⟨Z308,(R Z5179 u107 107),Z308,Z308⟩,⟨(R u93 Z1533 93),Z6351,(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2863,Z4238⟩,⟨⟨(R u16 Z682 16),(R Z5303 u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u109 Z1906 109),Z7011,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z3260 u128 128),(R (R (R Z4632 u39 39) u103 103) u112 112)⟩,⟨⟨(R u93 Z1070 93),Z5558,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2319 109),(R Z7560 u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3642,(R (R Z4805 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5101,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1368,(R (R Z5797 u106 106) u112 112),Z1368,Z1368⟩,(R u113 Z2719 113),(R Z4028 u107 107)⟩,⟨⟨(R u16 Z364 16),Z5221,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1591 93),Z6539,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2946,(R Z4350 u112 112)⟩,⟨⟨(R u16 Z779 16),Z5434,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1960,Z7206,Z1960,Z1960⟩,Z3375,(R Z4672 u106 106)⟩,⟨⟨Z1133,(R Z5593 u112 112),Z1133,Z1133⟩,⟨(R u109 Z2365 109),(R Z7629 u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3718,(R Z4828 u100 100)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5123,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1468 29),(R (R (R Z5821 u39 39) u103 103) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2780,(R Z4152 u100 100)⟩,⟨⟨(R u65 Z447 65),Z5243,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6805 u128 128),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z3023 u60 60),(R Z4448 u107 107)⟩,⟨⟨(R Z930 u84 84),Z5479,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z2046,Z7495,Z2046,Z2046⟩,Z3465,Z4719⟩,⟨⟨Z1179,(R (R Z5630 u39 39) u103 103),Z1179,Z1179⟩,⟨(R u113 Z2506 113),(R Z7758 u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3773,(R Z4859 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4887 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1237,(R (R Z5683 u39 39) u103 103),Z1237,Z1237⟩,(R u113 Z2553 113),Z3874⟩,⟨⟨Z287,Z5163,Z287,Z287⟩,⟨(R u29 Z1505 29),(R Z5862 u107 107),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R Z2836 u103 103),Z4204⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z5288 u39 39) u103 103),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1821,Z6887,Z1821,Z1821⟩,(R Z3205 u128 128),(R Z4595 u106 106)⟩,⟨⟨(R u20 Z999 20),(R Z5525 u106 106),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u45 Z2299 45),Z7536,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3582,Z4771⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5068 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1323,(R (R Z5781 u100 100) u112 112),Z1323,Z1323⟩,(R u113 Z2616 113),Z3992⟩,⟨⟨Z328,(R Z5185 u112 112),Z328,Z328⟩,⟨Z1553,Z6370,Z1553,Z1553⟩,Z2873,Z4247⟩,⟨⟨(R Z719 u80 80),Z5309,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1928,Z7082,Z1928,Z1928⟩,Z3267,(R (R Z4642 u39 39) u103 103)⟩,⟨⟨Z1095,(R (R Z5564 u39 39) u103 103),Z1095,Z1095⟩,⟨Z2329,(R Z7580 u92 92),Z2329,Z2329⟩,Z3668,Z4811⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5109 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1380,(R (R Z5802 u107 107) u112 112),Z1380,Z1380⟩,Z2749,Z4043⟩,⟨⟨Z389,(R Z5228 u106 106),Z389,Z389⟩,⟨(R u93 Z1595 93),Z6589,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R Z2970 u60 60),Z4362⟩,⟨⟨(R (R u16 (R Z798 u12 12) 16) u32 32),Z5441,(R (R u16 (R Z798 u12 12) 16) u32 32),(R (R u16 (R Z798 u12 12) 16) u32 32)⟩,⟨Z1971,Z7308,Z1971,Z1971⟩,Z3403,(R Z4694 u112 112)⟩,⟨⟨Z1143,(R (R Z5611 u100 100) u107 107),Z1143,Z1143⟩,⟨(R u45 Z2385 45),Z7661,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3735,(R Z4833 u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5129,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1474 29),(R (R (R Z5826 u39 39) u103 103) u107 107),(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2785,(R (R Z4160 u39 39) u103 103)⟩,⟨⟨(R u76 Z486 76),(R Z5252 u107 107),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1729,Z6813,Z1729,Z1729⟩,(R Z3051 u107 107),Z4479⟩,⟨⟨Z934,(R (R Z5484 u39 39) u103 103),Z934,Z934⟩,⟨(R (R (R Z2077 u100 100) u103 103) u112 112),Z7503,(R (R (R Z2077 u100 100) u103 103) u112 112),(R (R (R Z2077 u100 100) u103 103) u112 112)⟩,Z3508,Z4732⟩,⟨⟨Z1193,(R (R Z5638 u107 107) u112 112),Z1193,Z1193⟩,⟨(R u113 Z2510 113),Z7803,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3827,(R Z4866 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4897 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1250 u84 84),(R Z5700 u112 112),(R Z1250 u84 84),(R Z1250 u84 84)⟩,(R u113 Z2557 113),Z3878⟩,⟨⟨Z293,(R (R (R Z5167 u39 39) u103 103) u112 112),Z293,Z293⟩,⟨(R u29 Z1509 29),Z5977,(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2840,(R (R Z4222 u39 39) u103 103)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5293 u106 106) u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1830,Z6950,Z1830,Z1830⟩,Z3209,Z4614⟩,⟨⟨(R u20 Z1003 20),(R (R Z5546 u100 100) u112 112),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u45 Z2305 45),Z7543,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3594,(R Z4777 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5089,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1343,(R Z5788 u100 100),Z1343,Z1343⟩,(R u124 Z2659 124),Z4004⟩,⟨⟨Z343,Z5192,Z343,Z343⟩,⟨(R u29 Z1567 29),(R Z6405 u92 92),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2885,Z4251⟩,⟨⟨Z724,Z5422,Z724,Z724⟩,⟨Z1940,Z7086,Z1940,Z1940⟩,Z3325,(R (R Z4648 u39 39) u103 103)⟩,⟨⟨Z1117,(R Z5577 u112 112),Z1117,Z1117⟩,⟨(R u45 Z2333 45),Z7589,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3675,Z4817⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5114,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1386,(R Z5807 u112 112),Z1386,Z1386⟩,Z2762,Z4048⟩,⟨⟨(R Z400 u80 80),Z5233,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),Z6743,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128)⟩,(R u124 Z2987 124),Z4368⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5449 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1975,Z7312,Z1975,Z1975⟩,Z3454,(R Z4704 u112 112)⟩,⟨⟨Z1154,(R Z5619 u107 107),Z1154,Z1154⟩,⟨(R u45 Z2398 45),(R (R Z7722 u92 92) u128 128),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3756,(R Z4839 u100 100)⟩⟩,⟨⟨⟨Z255,Z5136,Z255,Z255⟩,⟨(R u29 Z1483 29),(R (R (R Z5831 u39 39) u103 103) u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2794,Z4176⟩,⟨⟨(R Z510 u106 106),Z5257,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z6833 u92 92),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R u45 (R u29 Z3115 29) 45),(R Z4494 u112 112)⟩,⟨⟨(R Z983 u84 84),(R (R Z5494 u107 107) u112 112),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u45 Z2084 45),(R Z7514 u92 92),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3531,Z4755⟩,⟨⟨Z1201,(R Z5646 u112 112),Z1201,Z1201⟩,⟨(R u113 Z2514 113),(R Z7811 u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3843,(R Z4871 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5058,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1267 29),(R (R Z5756 u100 100) u112 112),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u49 Z2589 49),Z3882⟩,⟨⟨Z297,(R (R Z5173 u106 106) u112 112),Z297,Z297⟩,⟨(R u96 (R u93 Z1529 93) 96),Z6089,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,Z2848,(R Z4228 u106 106)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5298 u107 107) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1871,Z6963,Z1871,Z1871⟩,Z3234,(R (R (R Z4623 u39 39) u103 103) u106 106)⟩,⟨⟨(R u20 Z1007 20),(R Z5553 u107 107),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u109 Z2314 109),Z7554,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3620,Z4783⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5095 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1356 u92 92),(R (R Z5792 u39 39) u103 103),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u49 Z2682 49),(R (R Z4019 u39 39) u103 103)⟩,⟨⟨Z353,(R Z5216 u107 107),Z353,Z353⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z6493 u92 92),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,(R u49 Z2895 49),(R Z4332 u100 100)⟩,⟨⟨(R Z772 u80 80),Z5427,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1948,(R Z7096 u92 92),Z1948,Z1948⟩,Z3337,(R Z4660 u106 106)⟩,⟨⟨Z1121,Z5583,Z1121,Z1121⟩,⟨(R u45 Z2337 45),Z7618,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3710,Z4822⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5119 u39 39) u103 103),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1410 u92 92),Z5813,(R Z1410 u92 92),(R Z1410 u92 92)⟩,Z2774,Z4132⟩,⟨⟨(R u1 Z408 1),Z5238,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6795 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3016,Z4424⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5471 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2042,(R Z7490 u92 92),Z2042,Z2042⟩,Z3460,Z4714⟩,⟨⟨Z1170,Z5624,Z1170,Z1170⟩,⟨(R u16 Z2455 16),Z7733,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3762,(R Z4844 u112 112)⟩⟩,⟨⟨⟨Z267,(R Z5153 u100 100),Z267,Z267⟩,⟨(R u93 Z1487 93),(R (R Z5845 u106 106) u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2810 u39 39),Z4188⟩,⟨⟨(R Z536 u12 12),(R Z5279 u107 107),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1788 u39 39),(R Z6847 u128 128),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4556 u100 100)⟩,⟨⟨Z988,(R Z5502 u112 112),Z988,Z988⟩,⟨(R Z2158 u44 44),(R (R Z7521 u92 92) u128 128),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3540,(R (R Z4760 u39 39) u103 103)⟩,⟨⟨(R u20 Z1207 20),(R Z5663 u100 100),(R u20 Z1207 20),(R u20 Z1207 20)⟩,(R u113 Z2518 113),Z3854,(R (R (R Z4876 u39 39) u103 103) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4882 u39 39) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1229 96),Z5676,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u113 Z2549 113),Z3866⟩,⟨⟨Z282,(R Z5159 u107 107),Z282,Z282⟩,⟨(R u93 Z1492 93),(R (R Z5855 u107 107) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2831,Z4199⟩,⟨⟨(R u76 Z546 76),(R (R (R Z5285 u39 39) u103 103) u106 106),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6869,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z3181,(R Z4588 u100 100)⟩,⟨⟨(R u20 Z996 20),(R (R Z5513 u39 39) u103 103),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z2212 u44 44),Z7529,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3572,Z4767⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5065 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1310,(R (R (R Z5764 u39 39) u100 100) u103 103),Z1310,Z1310⟩,(R u113 Z2612 113),Z3980⟩,⟨⟨Z314,(R Z5181 u107 107),Z314,Z314⟩,⟨(R u93 Z1534 93),(R Z6357 u92 92),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2864,Z4239⟩,⟨⟨Z696,(R Z5305 u112 112),Z696,Z696⟩,⟨(R Z1920 u103 103),(R Z7015 u128 128),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z3261 u128 128),(R (R Z4634 u39 39) u103 103)⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z5559 u39 39) u103 103) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2320 109),(R Z7563 u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3644,(R Z4806 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5105 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1369,(R Z5798 u106 106),Z1369,Z1369⟩,Z2731,(R Z4030 u112 112)⟩,⟨⟨(R u16 Z368 16),(R Z5225 u100 100),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u93 Z1592 93),Z6545,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2952,(R Z4351 u112 112)⟩,⟨⟨(R u16 Z781 16),(R (R Z5435 u39 39) u103 103),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1963,Z7207,Z1963,Z1963⟩,Z3382,(R Z4679 u107 107)⟩,⟨⟨Z1134,(R Z5608 u100 100),Z1134,Z1134⟩,⟨(R (R Z2381 u106 106) u112 112),(R Z7635 u92 92),(R (R Z2381 u106 106) u112 112),(R (R Z2381 u106 106) u112 112)⟩,Z3719,Z4829⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5125,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1469 29),(R (R (R Z5822 u39 39) u103 103) u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2782,Z4156⟩,⟨⟨Z455,Z5245,Z455,Z455⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6807 u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u124 Z3026 124),(R Z4450 u112 112)⟩,⟨⟨(R Z931 u84 84),(R (R (R Z5481 u39 39) u103 103) u106 106),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z2047,Z7496,Z2047,Z2047⟩,Z3470,Z4720⟩,⟨⟨Z1180,(R (R Z5631 u39 39) u103 103),Z1180,Z1180⟩,⟨(R u113 Z2507 113),Z7770,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3823,(R (R (R Z4860 u39 39) u100 100) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4888 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z1241 96),(R (R Z5685 u39 39) u103 103),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u113 Z2554 113),Z3875⟩,⟨⟨Z288,Z5164,Z288,Z288⟩,⟨(R u29 Z1506 29),(R Z5864 u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R Z2837 u103 103),Z4206⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z5290 u39 39) u103 103),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1822,Z6918,Z1822,Z1822⟩,(R Z3206 u128 128),(R Z4603 u112 112)⟩,⟨⟨(R u20 Z1000 20),(R Z5527 u112 112),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u45 Z2301 45),Z7540,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3589,Z4772⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5069,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1328,(R (R Z5782 u100 100) u112 112),Z1328,Z1328⟩,(R u113 Z2617 113),Z3996⟩,⟨⟨Z331,(R Z5186 u112 112),Z331,Z331⟩,⟨(R u29 Z1564 29),Z6372,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2876,Z4248⟩,⟨⟨(R Z720 u80 80),Z5312,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1931,Z7083,Z1931,Z1931⟩,Z3272,(R (R Z4643 u39 39) u103 103)⟩,⟨⟨Z1108,(R (R Z5567 u106 106) u112 112),Z1108,Z1108⟩,⟨(R u45 Z2330 45),(R Z7582 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3671,Z4812⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5110 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1381,(R Z5803 u107 107),Z1381,Z1381⟩,Z2750,Z4044⟩,⟨⟨Z391,(R Z5229 u107 107),Z391,Z391⟩,⟨(R u96 (R (R Z1653 u80 80) u92 92) 96),Z6617,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u96 (R (R Z1653 u80 80) u92 92) 96)⟩,(R u124 Z2973 124),Z4363⟩,⟨⟨(R u16 (R Z799 u12 12) 16),Z5442,(R u16 (R Z799 u12 12) 16),(R u16 (R Z799 u12 12) 16)⟩,⟨Z1972,(R Z7309 u92 92),Z1972,Z1972⟩,Z3427,(R Z4696 u112 112)⟩,⟨⟨Z1145,(R (R Z5612 u100 100) u112 112),Z1145,Z1145⟩,⟨(R u45 Z2386 45),Z7662,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3737,Z4834⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5130 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1475 29),(R (R (R Z5827 u39 39) u103 103) u107 107),(R u29 Z1475 29),(R u29 Z1475 29)⟩,Z2786,(R Z4168 u107 107)⟩,⟨⟨(R u76 Z496 76),(R Z5253 u112 112),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1730,(R Z6817 u128 128),Z1730,Z1730⟩,(R u124 (R u108 Z3086 108) 124),(R (R Z4483 u39 39) u103 103)⟩,⟨⟨(R u20 Z941 20),(R (R Z5486 u39 39) u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R (R Z2078 u100 100) u103 103) u112 112),Z7504,(R (R (R Z2078 u100 100) u103 103) u112 112),(R (R (R Z2078 u100 100) u103 103) u112 112)⟩,Z3527,Z4751⟩,⟨⟨Z1195,(R Z5639 u107 107),Z1195,Z1195⟩,⟨(R u113 Z2511 113),Z7804,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3829,(R Z4867 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4899,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1254,(R Z5701 u112 112),Z1254,Z1254⟩,(R u113 Z2558 113),Z3879⟩,⟨⟨Z294,(R (R Z5168 u39 39) u103 103),Z294,Z294⟩,⟨(R u29 Z1510 29),Z6017,(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2842,(R (R Z4223 u39 39) u103 103)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5294 u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1831,Z6953,Z1831,Z1831⟩,Z3211,Z4615⟩,⟨⟨(R u20 Z1004 20),(R Z5547 u100 100),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u45 Z2306 45),Z7544,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3595,(R Z4779 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5090,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1353,(R (R (R Z5789 u39 39) u103 103) u106 106),Z1353,Z1353⟩,(R u124 Z2665 124),(R Z4012 u100 100)⟩,⟨⟨Z347,Z5213,Z347,Z347⟩,⟨(R u29 Z1568 29),(R Z6407 u92 92),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R Z2887 u128 128),Z4252⟩,⟨⟨(R u16 Z729 16),(R (R Z5423 u39 39) u103 103),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1943,Z7087,Z1943,Z1943⟩,Z3326,(R (R Z4652 u106 106) u107 107)⟩,⟨⟨Z1118,(R Z5579 u112 112),Z1118,Z1118⟩,⟨(R u45 Z2334 45),Z7606,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3677,(R (R Z4818 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5115,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1407 u92 92),(R Z5809 u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,Z2768,Z4122⟩,⟨⟨(R Z401 u80 80),Z5234,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z6745,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128)⟩,(R Z2997 u106 106),(R (R Z4390 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5464 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1976,Z7314,Z1976,Z1976⟩,Z3455,(R Z4706 u112 112)⟩,⟨⟨Z1161,(R Z5620 u112 112),Z1161,Z1161⟩,⟨(R u109 Z2424 109),(R Z7723 u92 92),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3758,Z4840⟩⟩,⟨⟨⟨Z261,Z5137,Z261,Z261⟩,⟨(R u93 Z1484 93),(R (R Z5833 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2796,Z4182⟩,⟨⟨Z512,(R Z5268 u100 100),Z512,Z512⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z6834 u92 92),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u45 (R u29 Z3121 29) 45),(R Z4495 u112 112)⟩,⟨⟨(R Z984 u84 84),(R Z5495 u107 107),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z2133 u106 106) u107 107),(R Z7516 u92 92),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,Z3533,Z4756⟩,⟨⟨(R u20 Z1202 20),Z5648,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u113 Z2515 113),Z7833,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3847,Z4872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5059,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1281 93),(R Z5757 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u49 Z2591 49),Z3883⟩,⟨⟨Z298,(R Z5174 u106 106),Z298,Z298⟩,⟨(R u96 (R u93 Z1530 93) 96),Z6131,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,Z2851,(R Z4234 u112 112)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5299 u107 107),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u45 Z1879 45),(R Z6988 u92 92),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z3235,(R (R (R Z4627 u39 39) u103 103) u107 107)⟩,⟨⟨(R u20 Z1009 20),(R Z5554 u112 112),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u109 Z2315 109),Z7555,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3633,Z4800⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5097 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1357 u92 92),(R (R Z5794 u39 39) u103 103),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u113 Z2708 113),(R (R Z4020 u39 39) u103 103)⟩,⟨⟨Z354,(R Z5217 u112 112),Z354,Z354⟩,⟨(R u96 (R u93 Z1582 93) 96),Z6533,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,(R u113 Z2921 113),Z4334⟩,⟨⟨(R Z773 u80 80),Z5429,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1949,(R Z7166 u128 128),Z1949,Z1949⟩,Z3339,(R Z4667 u106 106)⟩,⟨⟨Z1122,Z5586,Z1122,Z1122⟩,⟨(R u45 Z2339 45),(R Z7622 u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3712,Z4824⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z5120 u106 106),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1411 u92 92),Z5816,(R Z1411 u92 92),(R Z1411 u92 92)⟩,Z2775,Z4134⟩,⟨⟨Z429,(R (R Z5239 u39 39) u103 103),Z429,Z429⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6798,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3018,Z4435⟩,⟨⟨Z883,(R Z5472 u100 100),Z883,Z883⟩,⟨Z2043,Z7491,Z2043,Z2043⟩,Z3462,Z4715⟩,⟨⟨Z1171,(R (R (R Z5626 u39 39) u103 103) u107 107),Z1171,Z1171⟩,⟨(R Z2456 u44 44),Z7742,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3763,Z4845⟩⟩,⟨⟨⟨Z269,(R Z5155 u100 100),Z269,Z269⟩,⟨(R u93 Z1488 93),(R (R Z5846 u106 106) u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2815,Z4194⟩,⟨⟨(R u76 Z539 76),(R Z5280 u112 112),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1789,Z6848,Z1789,Z1789⟩,(R u109 (R u93 Z3151 93) 109),(R (R (R Z4558 u39 39) u100 100) u103 103)⟩,⟨⟨(R u20 Z991 20),Z5504,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z2159 u44 44),Z7522,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3563,(R Z4761 u106 106)⟩,⟨⟨(R u20 Z1208 20),(R (R Z5667 u100 100) u112 112),(R u20 Z1208 20),(R u20 Z1208 20)⟩,(R u113 Z2519 113),Z3855,(R (R (R Z4877 u39 39) u103 103) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4884 u106 106) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1235 96),(R (R (R Z5680 u39 39) u103 103) u106 106),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u113 Z2551 113),Z3868⟩,⟨⟨Z284,(R Z5160 u112 112),Z284,Z284⟩,⟨(R u93 Z1499 93),(R Z5858 u107 107),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R Z2834 u103 103),Z4200⟩,⟨⟨Z555,(R (R (R Z5286 u39 39) u103 103) u107 107),Z555,Z555⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z6873 u128 128),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,Z3182,(R (R Z4591 u39 39) u103 103)⟩,⟨⟨(R u20 Z997 20),(R Z5516 u112 112),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z2215,Z7531,Z2215,Z2215⟩,Z3574,Z4769⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5066 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1315,(R (R Z5770 u100 100) u106 106),Z1315,Z1315⟩,(R u113 Z2614 113),Z3983⟩,⟨⟨Z317,(R Z5182 u107 107),Z317,Z317⟩,⟨(R u93 Z1535 93),(R Z6359 u92 92),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2866,Z4240⟩,⟨⟨Z715,(R Z5306 u112 112),Z715,Z715⟩,⟨Z1924,Z7039,Z1924,Z1924⟩,Z3263,(R (R Z4635 u39 39) u103 103)⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5560 u39 39) u103 103) u107 107),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2321 109),(R Z7565 u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3647,(R Z4808 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5106,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1370,(R Z5800 u106 106),Z1370,Z1370⟩,Z2734,(R Z4031 u112 112)⟩,⟨⟨Z382,Z5226,Z382,Z382⟩,⟨(R u93 Z1593 93),Z6557,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2963,Z4354⟩,⟨⟨(R u16 Z786 16),(R Z5438 u112 112),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1966,Z7209,Z1966,Z1966⟩,Z3384,(R Z4688 u107 107)⟩,⟨⟨Z1137,(R (R (R Z5609 u39 39) u100 100) u103 103),Z1137,Z1137⟩,⟨Z2382,Z7644,Z2382,Z2382⟩,Z3722,(R (R Z4830 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5126,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1470 29),(R (R (R (R Z5823 u39 39) u103 103) u107 107) u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2783,(R (R Z4158 u39 39) u103 103)⟩,⟨⟨Z459,Z5246,Z459,Z459⟩,⟨Z1712,Z6810,Z1712,Z1712⟩,(R u124 Z3030 124),(R Z4451 u112 112)⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5482 u39 39) u103 103) u107 107),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2048,(R Z7500 u128 128),Z2048,Z2048⟩,Z3472,Z4730⟩,⟨⟨Z1181,(R Z5634 u106 106),Z1181,Z1181⟩,⟨(R u113 Z2508 113),Z7771,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3824,(R (R Z4863 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4894 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z1242 96),(R (R Z5688 u106 106) u112 112),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u113 Z2555 113),Z3876⟩,⟨⟨Z290,(R (R (R Z5165 u39 39) u103 103) u106 106),Z290,Z290⟩,⟨(R u29 Z1507 29),(R Z5868 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R Z2838 u103 103),Z4219⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z5291 u39 39) u103 103),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1824,(R Z6948 u92 92),Z1824,Z1824⟩,(R Z3207 u128 128),Z4606⟩,⟨⟨(R u20 Z1001 20),Z5530,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u45 Z2302 45),Z7541,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3591,Z4775⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5071,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1329,(R Z5784 u100 100),Z1329,Z1329⟩,Z2628,Z3999⟩,⟨⟨Z334,Z5188,Z334,Z334⟩,⟨(R u29 Z1565 29),Z6383,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2879,Z4249⟩,⟨⟨(R Z721 u80 80),Z5419,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1934,(R Z7084 u92 92),Z1934,Z1934⟩,Z3278,(R (R Z4646 u39 39) u103 103)⟩,⟨⟨Z1114,(R Z5573 u107 107),Z1114,Z1114⟩,⟨(R u45 Z2331 45),(R Z7583 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3672,Z4814⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5111,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1382,(R Z5805 u107 107),Z1382,Z1382⟩,Z2752,Z4045⟩,⟨⟨Z395,(R Z5230 u112 112),Z395,Z395⟩,⟨(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z6723,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128)⟩,(R u124 Z2983 124),Z4364⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5444 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1973,Z7310,Z1973,Z1973⟩,Z3430,(R Z4702 u112 112)⟩,⟨⟨Z1146,(R Z5613 u100 100),Z1146,Z1146⟩,⟨(R u45 Z2394 45),(R Z7706 u92 92),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3738,Z4836⟩⟩,⟨⟨⟨Z244,(R Z5132 u107 107),Z244,Z244⟩,⟨(R u29 Z1477 29),(R (R (R Z5828 u39 39) u103 103) u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2787,(R Z4170 u112 112)⟩,⟨⟨(R u76 Z497 76),Z5254,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1735,Z6821,Z1735,Z1735⟩,(R u124 (R u108 Z3092 108) 124),(R Z4487 u106 106)⟩,⟨⟨Z962,(R (R Z5487 u39 39) u103 103),Z962,Z962⟩,⟨(R (R (R Z2081 u100 100) u103 103) u112 112),Z7506,(R (R (R Z2081 u100 100) u103 103) u112 112),(R (R (R Z2081 u100 100) u103 103) u112 112)⟩,Z3528,Z4753⟩,⟨⟨Z1196,(R Z5643 u112 112),Z1196,Z1196⟩,⟨(R u113 Z2512 113),(R Z7807 u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3830,(R (R Z4868 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4900,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1255 29),Z5707,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2578 49),Z3880⟩,⟨⟨Z295,(R (R Z5170 u39 39) u103 103),Z295,Z295⟩,⟨(R u96 (R u93 Z1527 93) 96),Z6047,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,Z2844,(R (R Z4224 u39 39) u103 103)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5296 u106 106),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1834,(R Z6958 u128 128),Z1834,Z1834⟩,Z3216,Z4616⟩,⟨⟨(R u20 Z1005 20),(R Z5550 u100 100),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u45 Z2312 45),(R Z7545 u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3596,Z4780⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5092 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1354 u92 92),(R (R (R Z5790 u39 39) u103 103) u107 107),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R (R Z2677 u84 84) u100 100),Z4016⟩,⟨⟨(R Z349 u103 103),(R (R Z5214 u39 39) u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1569 29),Z6409,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R Z2890 u128 128),Z4315⟩,⟨⟨Z750,(R Z5425 u107 107),Z750,Z750⟩,⟨Z1946,Z7089,Z1946,Z1946⟩,Z3333,(R (R Z4655 u106 106) u112 112)⟩,⟨⟨Z1119,(R Z5580 u112 112),Z1119,Z1119⟩,⟨(R u45 Z2335 45),Z7607,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3707,(R Z4819 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5117 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1408 u92 92),(R Z5810 u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,Z2769,Z4124⟩,⟨⟨(R Z403 u80 80),Z5235,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6747 u128 128),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2999,(R Z4402 u112 112)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5468 u100 100) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2030,Z7317,Z2030,Z2030⟩,Z3456,(R Z4707 u112 112)⟩,⟨⟨Z1167,Z5621,Z1167,Z1167⟩,⟨(R (R (R Z2433 u103 103) u107 107) u112 112),(R (R Z7726 u92 92) u128 128),(R (R (R Z2433 u103 103) u107 107) u112 112),(R (R (R Z2433 u103 103) u107 107) u112 112)⟩,Z3759,(R (R Z4841 u39 39) u103 103)⟩⟩,⟨⟨⟨Z262,(R (R Z5150 u100 100) u106 106),Z262,Z262⟩,⟨(R u93 Z1485 93),(R (R Z5834 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2802,Z4184⟩,⟨⟨Z531,(R (R (R Z5269 u39 39) u100 100) u103 103),Z531,Z531⟩,⟨(R Z1761 u100 100),(R (R Z6838 u92 92) u128 128),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u109 (R u93 Z3141 93) 109),Z4507⟩,⟨⟨(R Z985 u84 84),(R Z5499 u112 112),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2156,(R Z7517 u92 92),Z2156,Z2156⟩,Z3536,(R Z4758 u100 100)⟩,⟨⟨Z1204,Z5649,Z1204,Z1204⟩,⟨(R u113 Z2516 113),(R Z7845 u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3848,Z4874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5060,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1292 93),(R Z5759 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2602 113),Z3884⟩,⟨⟨Z299,(R Z5176 u106 106),Z299,Z299⟩,⟨(R u93 Z1531 93),(R Z6231 u128 128),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2854,(R Z4235 u112 112)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5301 u107 107),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u45 Z1880 45),Z7001,(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z3237,(R (R (R Z4630 u39 39) u103 103) u112 112)⟩,⟨⟨(R u20 Z1010 20),Z5555,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u109 Z2316 109),(R Z7556 u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3635,Z4801⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5098,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1359 u92 92),(R (R Z5795 u39 39) u103 103),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u113 Z2713 113),(R Z4023 u106 106)⟩,⟨⟨(R u16 Z355 16),Z5218,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z6535,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,(R u113 Z2927 113),Z4336⟩,⟨⟨(R Z774 u80 80),Z5430,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1950,Z7174,Z1950,Z1950⟩,Z3372,(R Z4668 u106 106)⟩,⟨⟨Z1131,(R (R Z5590 u39 39) u103 103),Z1131,Z1131⟩,⟨(R u109 Z2363 109),Z7623,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3715,Z4825⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5121 u107 107),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u20 Z1415 20),(R (R (R (R Z5817 u39 39) u103 103) u106 106) u107 107),(R u20 Z1415 20),(R u20 Z1415 20)⟩,Z2777,Z4136⟩,⟨⟨(R u65 Z440 65),(R Z5241 u107 107),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6800,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3019,(R (R Z4438 u39 39) u103 103)⟩,⟨⟨(R u20 Z894 20),(R Z5475 u107 107),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z2044,Z7492,Z2044,Z2044⟩,Z3463,Z4716⟩,⟨⟨Z1172,(R (R (R Z5627 u39 39) u103 103) u112 112),Z1172,Z1172⟩,⟨(R u49 Z2490 49),Z7743,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3767,Z4847⟩⟩,⟨⟨⟨Z275,(R Z5156 u100 100),Z275,Z275⟩,⟨(R u93 Z1489 93),(R Z5848 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2818,Z4195⟩,⟨⟨(R u76 Z541 76),Z5281,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1791 u39 39),Z6857,(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z3158,(R (R (R Z4560 u39 39) u100 100) u103 103)⟩,⟨⟨(R u20 Z992 20),Z5505,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z2209,Z7523,Z2209,Z2209⟩,Z3564,(R Z4763 u112 112)⟩,⟨⟨Z1211,(R Z5668 u100 100),Z1211,Z1211⟩,(R u113 Z2521 113),Z3856,(R (R (R Z4878 u39 39) u103 103) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17959 ok17959)
