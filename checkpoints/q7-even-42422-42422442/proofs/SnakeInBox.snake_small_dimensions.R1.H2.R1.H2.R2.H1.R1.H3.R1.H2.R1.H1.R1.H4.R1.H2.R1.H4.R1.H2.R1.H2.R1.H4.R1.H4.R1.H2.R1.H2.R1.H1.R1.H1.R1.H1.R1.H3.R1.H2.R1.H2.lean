import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s34179 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 57349) (lf 57349)) (node (lf 119307280507029) (lf 7526983236581629083676) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802102669479) (lf 85221547401228) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509781) (lf 11006246948) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 84122371432583) (lf 3473729) (lf 84122371432583) (lf 84122371432583)) (node (lf 1026919682362613892) (lf 94568603549726) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 4362575901) (lf 1071941933398343700) (lf 4362575901) (lf 4362575901)) (node (lf 1826975) (lf 828753594659766310) (lf 1826975) (lf 1826975))) (node (node (lf 3154255887) (lf 3449251) (lf 3154255887) (lf 3154255887)) (node (lf 15771984011) (lf 1376296) (lf 15771984011) (lf 15771984011)) (node (lf 117111747289221) (lf 972885282054144068) (lf 117111747289221) (lf 117111747289221)) (lf 1621353597059760168)) (node (node (lf 117110136283283) (lf 105562780467216) (lf 117110136283283) (lf 117110136283283)) (node (lf 11215908654132681342992) (lf 7822284277342989189172) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15034056848) (lf 1044912086343614476) (lf 15034056848) (lf 15034056848)) (lf 1135041811574325428))) (node (node (node (lf 2483134469) (lf 3391773) (lf 2483134469) (lf 2483134469)) (node (lf 1286299) (lf 7822194192156302082076) (lf 1286299) (lf 1286299)) (node (lf 35737953558569) (lf 972862740790706184) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007711) (lf 140748629475366) (lf 1007711) (lf 1007711))) (node (node (lf 1138699) (lf 3391821) (lf 1138699) (lf 1138699)) (node (lf 127005875364007) (lf 7822284265248361283614) (lf 127005875364007) (lf 127005875364007)) (node (lf 16980091053) (lf 13154607172) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 7969885253729721565240) (lf 1990885) (lf 1990885))) (node (node (lf 711647915559436422) (lf 7895891089861657165840) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 130303739125925) (lf 7084369473998944649260) (lf 130303739125925) (lf 130303739125925)) (node (lf 1908933) (lf 1099005862830047336) (lf 1908933) (lf 1908933)) (lf 1941613)) (node (node (lf 7822230220957885309060) (lf 85772107743256) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 64325255864371) (lf 105565330604086) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610181) (lf 747675606690611214) (lf 64327403610181) (lf 64327403610181)) (lf 114852565098911132447113276))) (node (node (node (lf 1105927) (lf 3162407) (lf 1105927) (lf 1105927)) (node (lf 1302559) (lf 7527091322972686172188) (lf 1302559) (lf 1302559)) (node (lf 101716973658265) (lf 972862741059141644) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321741) (lf 108864805060676) (lf 6510321741) (lf 6510321741))) (node (node (lf 42334217707533) (lf 3359067) (lf 42334217707533) (lf 42334217707533)) (node (lf 57728185999399) (lf 138549069316126) (lf 57728185999399) (lf 57728185999399)) (node (lf 1564855) (lf 882795697320525860) (lf 1564855) (lf 1564855)) (lf 15906709733)) (node (node (lf 9731956873) (lf 6346436645261274316816) (lf 9731956873) (lf 9731956873)) (node (lf 61026184060967) (lf 1409068) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 101164197019656) (lf 59928551661581) (lf 59928551661581)) (lf 1135037413930401964)) (node (node (lf 100615582834823) (lf 7527046284777389129752) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702322573461) (lf 116561118134336) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 7305658332095684329492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140753999085758))) (node (node (node (lf 11208351879) (lf 3162419) (lf 11208351879) (lf 11208351879)) (node (lf 10773348927599370633253) (lf 117658213859356) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 417835) (lf 891797947900542990) (lf 417835) (lf 417835)) (node (lf 16980353229) (lf 135255500439656) (lf 16980353229) (lf 16980353229))) (node (node (lf 112711552868493) (lf 3211625) (lf 112711552868493) (lf 112711552868493)) (node (lf 128105521160359) (lf 7084360464600666636328) (lf 128105521160359) (lf 128105521160359)) (node (lf 1153027620231151800) (lf 1107976778201088038) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7449927719)) (node (node (lf 29139004465171) (lf 94567664025616) (lf 29139004465171) (lf 29139004465171)) (node (lf 1071952929991475342) (lf 7822338317239982850094) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121509793800333) (lf 78074720927756) (lf 121509793800333) (lf 121509793800333)) (lf 68727329415253)) (node (node (lf 1253401) (lf 7896071238244798824472) (lf 1253401) (lf 1253401)) (node (lf 31339772698647) (lf 138552156323916) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976533143) (lf 108861718052886) (lf 122609976533143) (lf 122609976533143)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3408145) (lf 1138821) (lf 1138821)) (node (lf 101715094446217) (lf 86871887822876) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802505322663) (lf 130852286586990) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384921) (lf 127554355527716) (lf 14564384921) (lf 14564384921))) (node (node (lf 10268778631) (lf 3178821) (lf 10268778631) (lf 10268778631)) (node (lf 56628540203047) (lf 95668115193886) (lf 56628540203047) (lf 56628540203047)) (node (lf 8389107765) (lf 738675561106538518) (lf 8389107765) (lf 8389107765)) (node (lf 12987084341976450695256) (lf 9445561719338782097446) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 25840603750407) (lf 3391869) (lf 25840603750407) (lf 25840603750407)) (node (lf 26941055131661) (lf 7084333445201925619756) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839052807) (lf 1107993270875504708) (lf 5839052807) (lf 5839052807)) (lf 197919140249640)) (node (node (lf 99516071190661) (lf 112159850332176) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691405331) (lf 105565196386356) (lf 3691405331) (lf 3691405331)) (node (lf 7718232147) (lf 9002677718788222386190) (lf 7718232147) (lf 7718232147)) (lf 16577880247))) (node (node (node (lf 4630814725) (lf 3522845) (lf 4630814725) (lf 4630814725)) (node (lf 1286173) (lf 6641611578635998052380) (lf 1286173) (lf 1286173)) (node (lf 35737953542169) (lf 1107970729612066824) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810643) (lf 14496235568) (lf 1810643) (lf 1810643))) (node (node (lf 9597722763) (lf 3359055) (lf 9597722763) (lf 9597722763)) (node (lf 1035923583082487942) (lf 9298023791147809767454) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4362592311) (lf 14496784472) (lf 4362592311) (lf 4362592311)) (node (lf 133056612319460) (lf 8560262135479863541828) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 783713206178758790) (lf 6198808649475800924176) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 130303739076749) (lf 105564659515436) (lf 130303739076749) (lf 130303739076749)) (node (lf 1908873) (lf 76974940848136) (lf 1908873) (lf 1908873)) (lf 13429720636300764741676)) (node (node (lf 47832447000599) (lf 7084261376612771282968) (lf 47832447000599) (lf 47832447000599)) (node (lf 64325255864357) (lf 112162400469046) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762089264516544363790356) (lf 82473304375316) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664527069))) (node (node (node (lf 4764803079) (lf 3375405) (lf 4764803079) (lf 4764803079)) (node (lf 10551960982613777399822) (lf 9297978754052024352796) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 864792845495992472) (lf 1098963530625744908) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389369941) (lf 135253084520516) (lf 8389369941) (lf 8389369941))) (node (node (lf 80999653353768227677749252) (lf 3539291) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57727649128485) (lf 7895981175048344272936) (lf 57727649128485) (lf 57727649128485)) (node (lf 1581121) (lf 1062939682415673380) (lf 1581121) (lf 1581121)) (lf 15906676933)) (node (node (lf 1543675923) (lf 7527028265980833103888) (lf 1543675923) (lf 1543675923)) (node (lf 61026049777679) (lf 7822230230848925761582) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480331) (lf 129751499767816) (lf 15906480331) (lf 15906480331)) (lf 16040911023)) (node (node (lf 118208171532435) (lf 6641611576436974796824) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702591025317) (lf 9298122889031309770816) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 828743699055116308) (lf 48934106488855) (lf 48934106488855)) (lf 2105473))) (node (node (node (lf 13356032135) (lf 3359031) (lf 13356032135) (lf 13356032135)) (node (lf 99517413531813) (lf 138548935098396) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548459) (lf 1098963530759962638) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 135255903092846) (lf 1826911) (lf 1826911))) (node (node (lf 112711552966797) (lf 3342697) (lf 112711552966797) (lf 112711552966797)) (node (lf 828755251310133384) (lf 98967321215016) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1613893) (lf 108862053597232) (lf 1613893) (lf 1613893)) (lf 16040927463)) (node (node (lf 46731190542357) (lf 95667175669776) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941189365801) (lf 7896161322331974303790) (lf 26941189365801) (lf 26941189365801)) (node (lf 5033746447) (lf 90169349013516) (lf 5033746447) (lf 5033746447)) (lf 13724936101521842143284)) (node (node (lf 31337759301641) (lf 112160387203096) (lf 31337759301641) (lf 31337759301641)) (node (lf 65424633159703) (lf 123159530176596) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 140747555733526) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 3522835) (lf 1204363) (lf 1204363)) (node (lf 972878684850667668) (lf 6641584557038233780252) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076653869361651925142) (lf 698139315229851656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272217) (lf 140748495257636) (lf 15101272217) (lf 15101272217))) (node (node (lf 9731907717) (lf 3293509) (lf 9731907717) (lf 9731907717)) (node (lf 10847144912192706764806) (lf 7896017198347805163550) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12953559221) (lf 891797948437413910) (lf 12953559221) (lf 12953559221)) (node (lf 17248821469) (lf 882806686598234160) (lf 17248821469) (lf 17248821469))) (node (node (lf 87420906365067) (lf 3506557) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941055082509) (lf 95669054717996) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430036103) (lf 1098987171132375110) (lf 14430036103) (lf 14430036103)) (lf 1925227)) (node (node (lf 117108525670533) (lf 117657408552976) (lf 117108525670533) (lf 117108525670533)) (node (lf 16308936883) (lf 117659824472116) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 108861181181966) (lf 16309215443) (lf 16309215443)) (lf 1112522164304265398))) (node (node (node (lf 13221568645) (lf 3473695) (lf 13221568645) (lf 13221568645)) (node (lf 10478164998020038606860) (lf 95667980976156) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115288719541) (lf 698140415009931276) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 16375513136) (lf 1827019) (lf 1827019))) (node (node (lf 13624270987) (lf 3424597) (lf 13624270987) (lf 13624270987)) (node (lf 26940786663461) (lf 116558836432926) (lf 26940786663461) (lf 26940786663461)) (node (lf 4228309023) (lf 15973179502) (lf 4228309023) (lf 4228309023)) (lf 7047258181)) (node (node (lf 26939175854089) (lf 85771570872336) (lf 26939175854089) (lf 26939175854089)) (node (lf 1062944631225090188) (lf 112161729380396) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 630859) (lf 6124958618387998687240) (lf 630859) (lf 630859)) (lf 130307900154029)) (node (node (lf 47832447049751) (lf 6641584554839210524696) (lf 47832447049751) (lf 47832447049751)) (node (lf 93091568025198314593337380) (lf 117659958689846) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510599237781) (lf 107762072190996) (lf 121510599237781) (lf 121510599237781)) (lf 1153060609204125884))) (node (node (node (lf 4764917767) (lf 3457327) (lf 4764917767) (lf 4764917767)) (node (lf 999886538786652302) (lf 105563585773596) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516157) (lf 698140415144149006) (lf 516157) (lf 516157)) (node (lf 8389369885) (lf 135253218738246) (lf 8389369885) (lf 8389369885))) (node (node (lf 112709673787531) (lf 3440993) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339370061833) (lf 9297933724652820332584) (lf 31339370061833) (lf 31339370061833)) (node (lf 11806492703664705601592) (lf 91269867372582) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 15369543845)) (node (node (lf 14161191059) (lf 92368640737296) (lf 14161191059) (lf 14161191059)) (node (lf 96218744414351) (lf 100067235512366) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 738665108900970504) (lf 130305886871693) (lf 130305886871693)) (lf 16577896691)) (node (node (lf 118209782210711) (lf 6715425574329711493144) (lf 118209782210711) (lf 118209782210711)) (node (lf 6936804533563976614036) (lf 138551351017536) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 8560181044298291658772) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17248821441))) (node (node (node (lf 22541129293831) (lf 3359035) (lf 22541129293831) (lf 22541129293831)) (node (lf 125906229469349) (lf 7822176178857304195102) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564827) (lf 738675560972320788) (lf 1564827) (lf 1564827)) (node (lf 778327) (lf 9002758795676143108132) (lf 778327) (lf 778327))) (node (node (lf 7527046286980976582794) (lf 3309933) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1044936279962468488) (lf 105564391079976) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1459221260487139332) (lf 134150821412912) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 16577847527)) (node (node (lf 83418980732527781374738436) (lf 98965710602256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 26941189333009) (lf 123156980039726) (lf 26941189333009) (lf 26941189333009)) (node (lf 1504262754990112838) (lf 129751768203276) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 139104664461525)) (node (node (lf 48929945329673) (lf 117657945423896) (lf 48929945329673) (lf 48929945329673)) (node (lf 93696104703966975552176150) (lf 123159664394326) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777753) (lf 8560036930209727168534) (lf 1777753) (lf 1777753)) (lf 3358983)))) (node (node (node (node (lf 1409359877) (lf 3211543) (lf 1409359877) (lf 1409359877)) (node (lf 1269787) (lf 92369446043676) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 747682759421771784) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 118758396592166) (lf 761931) (lf 761931))) (node (node (lf 92919001391241) (lf 3260743) (lf 92919001391241) (lf 92919001391241)) (node (lf 100616656707719) (lf 7084369466302363254814) (lf 100616656707719) (lf 100616656707719)) (node (lf 12685058221) (lf 11007123492) (lf 12685058221) (lf 12685058221)) (node (lf 942181) (lf 1153030364848504880) (lf 942181) (lf 942181))) (node (node (lf 96217938927759) (lf 6198790635077291409424) (lf 96217938927759) (lf 96217938927759)) (node (lf 90671650296583557193433100) (lf 7527082324569524437036) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1908935) (lf 1098997066737025112) (lf 1908935) (lf 1908935)) (lf 15906726059)) (node (node (lf 7822122132367603810436) (lf 138548129792016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1089971177462849682) (lf 138550545711156) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1744981) (lf 135249460641806) (lf 1744981) (lf 1744981)) (lf 2072701))) (node (node (node (lf 11074183301) (lf 3195173) (lf 11074183301) (lf 11074183301)) (node (lf 990878240020267148) (lf 98966515908636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288719513) (lf 85221546786828) (lf 106115288719513) (lf 106115288719513)) (node (lf 1663131) (lf 127555697705016) (lf 1663131) (lf 1663131))) (node (node (lf 24740957888523) (lf 3424599) (lf 24740957888523) (lf 24740957888523)) (node (lf 31339370061863) (lf 9298122870339612098590) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953575583) (lf 17181139072) (lf 12953575583) (lf 12953575583)) (lf 7315693605)) (node (node (lf 1225005488064806920) (lf 7526983229984559317008) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 1433647) (lf 9298113870836938735660) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 82472499068936) (lf 15772246155) (lf 15772246155)) (lf 139104127393965)) (node (node (lf 118207768879251) (lf 92369177608216) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973740181) (lf 112163071557696) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406084) (lf 134150351650836) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17249001695))) (node (node (node (lf 10134560903) (lf 3211569) (lf 10134560903) (lf 10134560903)) (node (lf 1351717) (lf 9298077833243826683932) (lf 1351717) (lf 1351717)) (node (lf 516147) (lf 85221681004558) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 130856380121176) (lf 15101304989) (lf 15101304989))) (node (node (lf 86321394720901) (lf 3539297) (lf 86321394720901) (lf 86321394720901)) (node (lf 101716168335525) (lf 8264925063722461151272) (lf 101716168335525) (lf 101716168335525)) (node (lf 141300197744825) (lf 972868789379727398) (lf 141300197744825) (lf 141300197744825)) (lf 7986815079)) (node (node (lf 7748434236364146507923) (lf 7084324422609508073488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131404458746023) (lf 7896071250339426730030) (lf 131404458746023) (lf 131404458746023)) (node (lf 15906611405) (lf 9445480638052814864392) (lf 15906611405) (lf 15906611405)) (lf 16577880243)) (node (node (lf 7896026205551489900690) (lf 7084369463003828371480) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9002857884217955877012) (lf 9298113888429124780108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 90170020102166) (lf 119311441649815) (lf 119311441649815)) (lf 3187075))) (node (node (node (lf 9740061023700435124228) (lf 3350935) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 125906229436549) (lf 7084324430306089467934) (lf 125906229436549) (lf 125906229436549)) (node (lf 855787295240175770) (lf 882790749048438804) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1843423) (lf 8560181053094384680996) (lf 1843423) (lf 1843423))) (node (node (lf 25839664226315) (lf 3178869) (lf 25839664226315) (lf 25839664226315)) (node (lf 11611234443) (lf 116559507521576) (lf 11611234443) (lf 11611234443)) (node (lf 13758931077) (lf 1044936279022436408) (lf 13758931077) (lf 13758931077)) (lf 16577781927)) (node (node (lf 99516071190675) (lf 100065222246416) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416605713) (lf 7084369478396991160372) (lf 35737416605713) (lf 35737416605713)) (node (lf 1843405) (lf 6125057699778824273932) (lf 1843405) (lf 1843405)) (lf 1135041812513980628)) (node (node (lf 10330573028832560988168) (lf 138548666662936) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 135802102669491) (lf 1835104) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287332377) (lf 7969822184643240591382) (lf 53332287332377) (lf 53332287332377)) (lf 3293449))))) (node (node (node (node (node (lf 155655) (lf 3293453) (lf 155655) (lf 155655)) (node (lf 101715094462601) (lf 7822131141761518780444) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802102669463) (lf 85221681618958) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384981) (lf 101166076067876) (lf 14564384981) (lf 14564384981))) (node (node (lf 92918464454791) (lf 3506497) (lf 92918464454791) (lf 92918464454791)) (node (lf 1026919682631049348) (lf 9297933719155262193694) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8389140541) (lf 1098963531162615828) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 1044926379994775590) (lf 1843297) (lf 1843297))) (node (node (lf 25840603750411) (lf 3187075) (lf 25840603750411) (lf 25840603750411)) (node (lf 1053937981860438154) (lf 138549740404776) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1026937276964839556) (lf 1044942876092203076) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1621353597059760168)) (node (node (lf 86321931657349) (lf 9298023783451228373008) (lf 86321931657349) (lf 86321931657349)) (node (lf 11215908654132681310224) (lf 7896071253637961613364) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728595) (lf 1062926485121531916) (lf 1728595) (lf 1728595)) (lf 2023543))) (node (node (node (lf 4630618117) (lf 3440925) (lf 4630618117) (lf 4630618117)) (node (lf 1302683) (lf 94568469331996) (lf 1302683) (lf 1302683)) (node (lf 35737953558553) (lf 1044920334828765192) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007699) (lf 12348489776) (lf 1007699) (lf 1007699))) (node (node (lf 1006739467) (lf 3457357) (lf 1006739467) (lf 1006739467)) (node (lf 127005875298439) (lf 7896071241543333707806) (lf 127005875298439) (lf 127005875298439)) (node (lf 16980091037) (lf 13288824902) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 9076689898154307928120) (lf 1925351) (lf 1925351))) (node (node (lf 783705509597364358) (lf 83572547584016) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 130303739125901) (lf 100067101294636) (lf 130303739125901) (lf 130303739125901)) (node (lf 1613961) (lf 1108013062084804712) (lf 1613961) (lf 1613961)) (lf 68726792478797)) (node (node (lf 1237015) (lf 85772107743256) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 105565330604086) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972254741) (lf 891790796242944014) (lf 48933972254741) (lf 48933972254741)) (lf 141304224719085))) (node (node (node (lf 1006706695) (lf 3211559) (lf 1006706695) (lf 1006706695)) (node (lf 10551816850382935736334) (lf 7822239228152575868956) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115288604825) (lf 1044920335097200652) (lf 106115288604825) (lf 106115288604825)) (node (lf 8389402717) (lf 118760409858116) (lf 8389402717) (lf 8389402717))) (node (node (lf 24740957888517) (lf 3391835) (lf 24740957888517) (lf 24740957888517)) (node (lf 57727112241161) (lf 6420241649148895789096) (lf 57727112241161) (lf 57727112241161)) (node (lf 12819226783) (lf 891802896575283236) (lf 12819226783) (lf 12819226783)) (lf 16443580645)) (node (node (lf 9731940489) (lf 6420223621556246741008) (lf 9731940489) (lf 9731940489)) (node (lf 61026184060943) (lf 138550008840236) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124504285601153092) (lf 108860778528776) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1135037413527748780)) (node (node (lf 118207768879239) (lf 94568200896536) (lf 118207768879239) (lf 118207768879239)) (node (lf 103916265447589) (lf 9298113881832055013440) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834291348) (lf 7969741118750436147220) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 140753998954686))) (node (node (node (lf 13355835527) (lf 3195187) (lf 13355835527) (lf 13355835527)) (node (lf 10773348923201055662084) (lf 117658213859356) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 94905178124558540946620442) (lf 972862741193359374) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832738461) (lf 140753058660456) (lf 14832738461) (lf 14832738461))) (node (node (lf 95118293049477) (lf 3228009) (lf 95118293049477) (lf 95118293049477)) (node (lf 128104447402121) (lf 7822230227550390878248) (lf 128104447402121) (lf 128104447402121)) (node (lf 140750441922748) (lf 1153012774474874918) (lf 140750441922748) (lf 140750441922748)) (lf 7986798663)) (node (node (lf 46731190509587) (lf 9297933711458680799248) (lf 46731190509587) (lf 46731190509587)) (node (lf 1071961176664260750) (lf 112161863598126) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886822541) (lf 6051171644292049518604) (lf 130305886822541) (lf 130305886822541)) (lf 68727329169461)) (node (node (lf 13745439023113) (lf 105563317338136) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424767508519) (lf 138552156323916) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 118757322850326) (lf 135804116066455) (lf 135804116066455)) (lf 3293443)))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 1204357) (lf 1204357)) (node (lf 119309428007049) (lf 9297870667660967264284) (lf 119309428007049) (lf 119309428007049)) (node (lf 135801968320663) (lf 135250333098102) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272277) (lf 129753378816036) (lf 15101272277) (lf 15101272277))) (node (node (lf 11342520455) (lf 3195205) (lf 11342520455) (lf 11342520455)) (node (lf 56628003266567) (lf 95668115193886) (lf 56628003266567) (lf 56628003266567)) (node (lf 4094009373) (lf 747682760361295894) (lf 4094009373) (lf 4094009373)) (node (lf 1585337444088922204) (lf 7969876236634862157862) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 2080497671) (lf 3416479) (lf 2080497671) (lf 2080497671)) (node (lf 59926672416811) (lf 7527055302971760164908) (lf 59926672416811) (lf 59926672416811)) (node (lf 56630687883271) (lf 972886381565771846) (lf 56630687883271) (lf 56630687883271)) (lf 15638257833)) (node (node (lf 117108257235077) (lf 116557896908816) (lf 117108257235077) (lf 117108257235077)) (node (lf 11289920813158069854226) (lf 112162266251316) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 14430150867) (lf 7969669057857863204878) (lf 14430150867) (lf 14430150867)) (lf 16577781975))) (node (node (node (lf 9463472261) (lf 3359007) (lf 9463472261) (lf 9463472261)) (node (lf 10478020865789331144716) (lf 6715398554930970476572) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 31339638497305) (lf 1153006725885853704) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810635) (lf 15570108464) (lf 1810635) (lf 1810635))) (node (node (lf 11476770955) (lf 3457359) (lf 11476770955) (lf 11476770955)) (node (lf 1035927981128999046) (lf 7896125284738862252062) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 4362592303) (lf 14496522328) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 9003056051943247773766) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 6346382602065745772560) (lf 1187857) (lf 1187857)) (node (lf 130304812884109) (lf 105564659515436) (lf 130304812884109) (lf 130304812884109)) (node (lf 15638143113) (lf 630578717843881992) (lf 15638143113) (lf 15638143113)) (lf 110016824868412175078228012)) (node (node (lf 47830836371475) (lf 86871619387416) (lf 47830836371475) (lf 47830836371475)) (node (lf 64325255864341) (lf 9298077847537477845046) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 8559964871516177481748) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664527037))) (node (node (node (lf 1543626759) (lf 3391789) (lf 1543626759) (lf 1543626759)) (node (lf 105014031999119) (lf 7822284264148849655836) (lf 105014031999119) (lf 105014031999119)) (node (lf 833265998702641304) (lf 1107970729880502284) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6241820701) (lf 140750642741316) (lf 6241820701) (lf 6241820701))) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31338833158153) (lf 8264916056523206393896) (lf 31338833158153) (lf 31338833158153)) (node (lf 70922862534705) (lf 1071946881670430756) (lf 70922862534705) (lf 70922862534705)) (lf 15906676901)) (node (node (lf 82814444134824463330082835) (lf 7822176171160722800656) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 91276186993368266130636814) (lf 98967723868206) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758980237) (lf 134149546344456) (lf 13758980237) (lf 13758980237)) (lf 131407344877742)) (node (node (lf 118209782145171) (lf 95667712540696) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702591025301) (lf 123158187999296) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254295) (lf 1098959680723877908) (lf 65426915254295) (lf 65426915254295)) (lf 70926889394241))) (node (node (node (lf 7305658333200028598407) (lf 3408183) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119098552453) (lf 138548935098396) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548443) (lf 1107970730014720014) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 135256305746036) (lf 6510338135) (lf 6510338135))) (node (node (lf 6346382602072256233604) (lf 3178861) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1044936279962468516) (lf 7084369471799921393704) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 55531042086981) (lf 118757658394672) (lf 55531042086981) (lf 55531042086981)) (lf 16577798375)) (node (node (lf 46732801155093) (lf 9297942718657935556624) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622125) (lf 116559910174766) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449862215) (lf 9395634188) (lf 7449862215) (lf 7449862215)) (lf 139104664576213)) (node (node (lf 48929945346057) (lf 7896161310237346398232) (lf 48929945346057) (lf 48929945346057)) (node (lf 93694038668630720082395158) (lf 1736788) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076770979996205891734) (lf 6125057705276382412822) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3482023)))) (node (node (node (node (lf 80273610948740) (lf 3195157) (lf 80273610948740) (lf 80273610948740)) (node (lf 7969822186296669536392) (lf 7527028272577902870556) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076626847213796245654) (lf 698140414741495816) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008925627905638552) (lf 11140464678) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 92919001325701) (lf 3342661) (lf 92919001325701) (lf 92919001325701)) (node (lf 100617059377319) (lf 98966650126366) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953559213) (lf 1044920335768289302) (lf 12953559213) (lf 12953559213)) (node (lf 17248821465) (lf 972878680487821360) (lf 17248821465) (lf 17248821465))) (node (node (lf 96216999387275) (lf 3539325) (lf 96216999387275) (lf 96216999387275)) (node (lf 59926672416805) (lf 9297942734051098345516) (lf 59926672416805) (lf 59926672416805)) (node (lf 126458200121478) (lf 1107994370387132486) (lf 126458200121478) (lf 126458200121478)) (lf 7449976939)) (node (node (lf 117110136348821) (lf 123154966773776) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388627) (lf 117659824472116) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 118756785979406) (lf 14430134419) (lf 14430134419)) (lf 1024123))) (node (node (node (lf 10000375941) (lf 3490079) (lf 10000375941) (lf 10000375941)) (node (lf 85837127663780156267462668) (lf 9297942725255005323292) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 101717107974313) (lf 10403020812) (lf 101717107974313) (lf 101717107974313)) (node (lf 1826971) (lf 16509747248) (lf 1826971) (lf 1826971))) (node (node (lf 7453250302387237781643) (lf 3539285) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31338833174565) (lf 9298113863140357341214) (lf 31338833174565) (lf 31338833174565)) (node (lf 4228243487) (lf 16509747227) (lf 4228243487) (lf 4228243487)) (lf 7047258149)) (node (node (lf 26939175837705) (lf 6198817656675055681552) (lf 26939175837705) (lf 26939175837705)) (node (lf 1062952877763674252) (lf 9298077842039919706156) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 614411) (lf 639585917098639368) (lf 614411) (lf 614411)) (lf 139104127590605)) (node (node (lf 84023517546404981246148614) (lf 6715371531134182948888) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337364) (lf 123157516910646) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307415701) (lf 108861583835156) (lf 119311307415701) (lf 119311307415701)) (lf 1153060608667254972))) (node (node (node (lf 4765048839) (lf 3506479) (lf 4765048839) (lf 4765048839)) (node (lf 999903581552459926) (lf 9298023790048298139676) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 499763) (lf 10403037198) (lf 499763) (lf 499763)) (node (lf 15101305045) (lf 140750776959046) (lf 15101305045) (lf 15101305045))) (node (node (lf 95118293049483) (lf 3473761) (lf 95118293049483) (lf 95118293049483)) (node (lf 57728186064937) (lf 6641611585233067819048) (lf 57728186064937) (lf 57728186064937)) (node (lf 11806492703664705601584) (lf 828753601303609382) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 9003074085041038983332)) (node (node (lf 12013723795) (lf 9297915697060171284496) (lf 12013723795) (lf 12013723795)) (node (lf 131403384971431) (lf 100067235512366) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832738501) (lf 9002749773083725561864) (lf 14832738501) (lf 14832738501)) (lf 16443662547)) (node (node (lf 118209782145159) (lf 7084360455804573614104) (lf 118209782145159) (lf 118209782145159)) (node (lf 9002857885867424759972) (lf 138551351017536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 9002983966861419020308) (lf 119311441748119) (lf 119311441748119)) (lf 141304224555201))) (node (node (node (lf 22541666230281) (lf 3391803) (lf 22541666230281) (lf 22541666230281)) (node (lf 99517413499013) (lf 92369580261406) (lf 99517413499013) (lf 99517413499013)) (node (lf 1466539) (lf 747682760227078164) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 1044925280483147812) (lf 6376054815) (lf 6376054815))) (node (node (lf 7527046286980775231620) (lf 3342701) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1044936279962452104) (lf 105564391079976) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 11953940565911115702276) (lf 135250333057072) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16040911047)) (node (node (lf 83418980840614172431630340) (lf 9297969740255699828752) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737416622097) (lf 1425454) (lf 35737416622097) (lf 35737416622097)) (node (lf 1504253957554880526) (lf 134149814779916) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 139104664461493)) (node (node (lf 48932092846101) (lf 117657945423896) (lf 48932092846101) (lf 48932092846101)) (node (lf 93696104730989123407757334) (lf 1753174) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348821) (lf 972859988790083606) (lf 53332287348821) (lf 53332287348821)) (lf 3178761)))) (node (node (node (node (lf 2483101701) (lf 3375385) (lf 2483101701) (lf 2483101701)) (node (lf 237595) (lf 6641602571436743295004) (lf 237595) (lf 237595)) (node (lf 35737953558581) (lf 828747552714588168) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007709) (lf 127554489745446) (lf 1007709) (lf 1007709))) (node (node (lf 10268844169) (lf 3293511) (lf 10268844169) (lf 10268844169)) (node (lf 127005875314855) (lf 100066161770526) (lf 127005875314855) (lf 127005875314855)) (node (lf 12685058205) (lf 11141341222) (lf 12685058205) (lf 12685058205)) (node (lf 1594336947366314084) (lf 1153040260453302320) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 96217938911371) (lf 6346364587667236257808) (lf 96217938911371) (lf 96217938911371)) (node (lf 90673421238059478307651620) (lf 98967589650476) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1630345) (lf 1108004265991782488) (lf 1630345) (lf 1630345)) (lf 16040943819)) (node (node (lf 7822230220957885309074) (lf 6420169582758764707864) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1482805) (lf 138550545711156) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 140747018862606) (lf 48933972369477) (lf 48933972369477)) (lf 70926889558125))) (node (node (node (lf 13221666949) (lf 3227941) (lf 13221666949) (lf 13221666949)) (node (lf 990895282651873428) (lf 98966515908636) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 101717107875993) (lf 828747552983023628) (lf 101717107875993) (lf 101717107875993)) (node (lf 999920077649821850) (lf 129754720993336) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 42333143932939) (lf 3178841) (lf 42333143932939) (lf 42333143932939)) (node (lf 26940786663433) (lf 123155906297886) (lf 26940786663433) (lf 26940786663433)) (node (lf 1581247) (lf 747687708499165220) (lf 1581247) (lf 1581247)) (lf 7852564549)) (node (node (lf 1225005488064790536) (lf 86871082516496) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 26941189349415) (lf 117659287601196) (lf 26941189349415) (lf 26941189349415)) (node (lf 128656552321162) (lf 90169080578056) (lf 128656552321162) (lf 128656552321162)) (lf 1135037413930598604)) (node (node (lf 87421443301511) (lf 6420241640352802766872) (lf 87421443301511) (lf 87421443301511)) (node (lf 134702591025331) (lf 112163071557696) (lf 134702591025331) (lf 134702591025331)) (node (lf 8117540287063797563540) (lf 135249863294996) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577847519))) (node (node (node (lf 11208302727) (lf 3244337) (lf 11208302727) (lf 11208302727)) (node (lf 29140078370853) (lf 116558702215196) (lf 29140078370853) (lf 29140078370853)) (node (lf 516139) (lf 78073580355598) (lf 516139) (lf 516139)) (node (lf 14832804045) (lf 134154915053656) (lf 14832804045) (lf 14832804045))) (node (node (lf 95117487743109) (lf 3162467) (lf 95117487743109) (lf 95117487743109)) (node (lf 92919941079177) (lf 95668786282536) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197728441) (lf 1044926383417786406) (lf 141300197728441) (lf 141300197728441)) (lf 7047274567)) (node (node (lf 1220629) (lf 7527046280379342618640) (lf 1220629) (lf 1220629)) (node (lf 131403384938639) (lf 105564793733166) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832738445) (lf 1044909887320358920) (lf 14832738445) (lf 14832738445)) (lf 16309182643)) (node (node (lf 7896026202252887867526) (lf 7822239225953552613400) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424645268) (lf 117661435084876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 91269531746326) (lf 135804250415255) (lf 135804250415255)) (lf 3195139))) (node (node (node (lf 9740061028098481635332) (lf 3375425) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 810742502202318980) (lf 7527046288075924013086) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1548349) (lf 891797948303196180) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 8560262117887677497380) (lf 15101321375) (lf 15101321375))) (node (node (lf 25839664226311) (lf 3309941) (lf 25839664226311) (lf 25839664226311)) (node (lf 15772000427) (lf 116559507521576) (lf 15772000427) (lf 15772000427)) (node (lf 14295801989) (lf 1062950675384467512) (lf 14295801989) (lf 14295801989)) (lf 15503777959)) (node (node (lf 117108257235091) (lf 9297978747454954586128) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416572945) (lf 7896026217641687826484) (lf 35737416572945) (lf 35737416572945)) (node (lf 1679505) (lf 738667307924226060) (lf 1679505) (lf 1679505)) (lf 1135041812513980596)) (node (node (lf 10330573028832560971784) (lf 6198817663272125448220) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015777091751) (lf 138553498501216) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691792317210438565912) (lf 9076626829067826954262) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3326217))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3162383) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 119307280507017) (lf 7895918118056491204636) (lf 119307280507017) (lf 119307280507017)) (node (lf 135801968418983) (lf 10402881584) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441764505) (lf 107763145932836) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 9731907719) (lf 3522881) (lf 9731907719) (lf 9731907719)) (node (lf 1368103) (lf 7084333437505344225310) (lf 1368103) (lf 1368103)) (node (lf 4094074925) (lf 1107970730417373204) (lf 4094074925) (lf 4094074925)) (node (lf 12987084341976450695256) (lf 1098969576328527910) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 2080497675) (lf 3219847) (lf 2080497675) (lf 2080497675)) (node (lf 1417261) (lf 138549740404776) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 1071964473856475204) (lf 1630279) (lf 1630279)) (lf 1621353597059760168)) (node (node (lf 99516339658901) (lf 7822338300747308433424) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466419) (lf 8265006135112823734324) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 9003074034455920082956) (lf 5839167571) (lf 5839167571)) (lf 1684411689229664342))) (node (node (node (lf 2483200005) (lf 3473693) (lf 2483200005) (lf 2483200005)) (node (lf 1269907) (lf 94568469331996) (lf 1269907) (lf 1269907)) (node (lf 31339772715033) (lf 1071941932593037320) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608356753915930) (lf 13153894448) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 5033271307) (lf 3490125) (lf 5033271307) (lf 5033271307)) (node (lf 819750800968704134) (lf 105563719991326) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 9298023808193998979228) (lf 13288562758) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1990887) (lf 9076770962947600744504) (lf 1990887) (lf 1990887))) (node (node (lf 783713206245908618) (lf 83572547584016) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 103915460010125) (lf 100067101294636) (lf 103915460010125) (lf 103915460010125)) (node (lf 1908953) (lf 1099009161364930670) (lf 1908953) (lf 1908953)) (lf 68726792429645)) (node (node (lf 30238650343447) (lf 9297861658262689251352) (lf 30238650343447) (lf 30238650343447)) (node (lf 64324987412517) (lf 9298023804341949300790) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610133) (lf 1044913185855242254) (lf 64327403610133) (lf 64327403610133)) (lf 141304224719037))) (node (node (node (lf 1543577607) (lf 3309863) (lf 1543577607) (lf 1543577607)) (node (lf 10551960965571011592206) (lf 7896026204447548293148) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7084382990303170461848) (lf 1062934733606715404) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 6510321693) (lf 127556503011396) (lf 6510321693) (lf 6510321693))) (node (node (lf 42334217674757) (lf 3440987) (lf 42334217674757) (lf 42334217674757)) (node (lf 31339370061861) (lf 7084324435803647606824) (lf 31339370061861) (lf 31339370061861)) (node (lf 1564847) (lf 972867689868099620) (lf 1564847) (lf 1564847)) (lf 15638241445)) (node (node (lf 79724123619464) (lf 6715371526736136437776) (lf 79724123619464) (lf 79724123619464)) (node (lf 25841409253391) (lf 138550008840236) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249052438445024641036) (lf 118756383326216) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 1957999)) (node (node (lf 118209782161559) (lf 94568200896536) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916265447573) (lf 117660629778496) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 8560036929110215540756) (lf 1761367) (lf 1761367)) (lf 140753462083774))) (node (node (node (lf 11208417415) (lf 3391797) (lf 11208417415) (lf 11208417415)) (node (lf 10773348927599102173188) (lf 9298122869240100470812) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1564861) (lf 1044920335231418382) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 135255768875116) (lf 16980353181) (lf 16980353181))) (node (node (lf 112710479093893) (lf 3260777) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716168319113) (lf 8264952085320225423400) (lf 101716168319113) (lf 101716168319113)) (node (lf 140750441922744) (lf 101165472088112) (lf 140750441922744) (lf 140750441922744)) (lf 7986798631)) (node (node (lf 15944596496389) (lf 7084333429808762830864) (lf 15944596496389) (lf 15944596496389)) (node (lf 1071961176664227982) (lf 112161863598126) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854107422429315212) (lf 639588116121894924) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13724936101522781667380)) (node (node (lf 31337759301653) (lf 105563317338136) (lf 31337759301653) (lf 31337759301653)) (node (lf 30239992635415) (lf 117661971955796) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571270) (lf 127553416003606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3522833) (lf 1138823) (lf 1138823)) (node (lf 828746454143238280) (lf 6346436651858344083484) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7010591510958326464662) (lf 698134917183275016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493337) (lf 134151425392676) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 84122371432581) (lf 3227973) (lf 84122371432581) (lf 84122371432581)) (node (lf 10847144912193109426215) (lf 9297942726354516951070) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 8389107757) (lf 85222217875478) (lf 8389107757) (lf 8389107757)) (node (lf 1585337444088922200) (lf 7969885243834116915238) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 3154370575) (lf 3441021) (lf 3154370575) (lf 3154370575)) (node (lf 24741897609229) (lf 8264925065921484406828) (lf 24741897609229) (lf 24741897609229)) (node (lf 1468229559387742214) (lf 1044943975603830854) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 15638241449)) (node (node (lf 117110136316053) (lf 116557896908816) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282405043) (lf 112162266251316) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 9529851918) (lf 16309199059) (lf 16309199059)) (lf 16577781943))) (node (node (node (lf 10000343173) (lf 3408159) (lf 10000343173) (lf 10000343173)) (node (lf 10478164980977407000588) (lf 7084333436405832597532) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35737953443865) (lf 698136016963354636) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810587) (lf 15838576688) (lf 1810587) (lf 1810587))) (node (node (lf 13624254603) (lf 3539279) (lf 13624254603) (lf 13624254603)) (node (lf 1035927981531652230) (lf 112160789856286) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 4362592287) (lf 15570526312) (lf 4362592287) (lf 4362592287)) (lf 7315726437)) (node (node (lf 9346855575561) (lf 7084252365015470014480) (lf 9346855575561) (lf 9346855575561)) (node (lf 846771849111306380) (lf 7822338316140471222316) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044953874094915720) (lf 78074452492296) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 139104127639757)) (node (node (lf 47832446984211) (lf 86871619387416) (lf 47832446984211) (lf 47832446984211)) (node (lf 64324987297813) (lf 116560447045686) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530389) (lf 9932505108) (lf 119311307530389) (lf 119311307530389)) (lf 1153060609204256988))) (node (node (node (lf 2617368583) (lf 3457325) (lf 2617368583) (lf 2617368583)) (node (lf 122606218043535) (lf 7896071240443822080028) (lf 122606218043535) (lf 122606218043535)) (node (lf 864792845495894168) (lf 1153006726154289164) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8389369933) (lf 118760544075846) (lf 8389369933) (lf 8389369933))) (node (node (lf 86321394720907) (lf 3375457) (lf 86321394720907) (lf 86321394720907)) (node (lf 57728185999397) (lf 94569274638376) (lf 57728185999397) (lf 57728185999397)) (node (lf 11806208975238779568176) (lf 1098968479434702884) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16443547845)) (node (node (lf 10134659219) (lf 7895963147455695224848) (lf 10134659219) (lf 10134659219)) (node (lf 91277957943850287122169894) (lf 98967723868206) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886871749) (lf 135249057988616) (lf 130305886871749) (lf 130305886871749)) (lf 1990771)) (node (node (lf 100615985488007) (lf 95667712540696) (lf 100615985488007) (lf 100615985488007)) (node (lf 103915996881045) (lf 123158187999296) (lf 103915996881045) (lf 103915996881045)) (node (lf 47834326425623) (lf 1153002877057630228) (lf 47834326425623) (lf 47834326425623)) (lf 17249050849))) (node (node (node (lf 1122313) (lf 3424567) (lf 1122313) (lf 1122313)) (node (lf 125905692598437) (lf 6346436652957855711262) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564851) (lf 698140415546802196) (lf 1564851) (lf 1564851)) (node (lf 794719) (lf 747687701318516772) (lf 794719) (lf 794719))) (node (node (lf 7526974222789667537028) (lf 3195245) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1044928033423917192) (lf 9297978760649094119464) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1459212463857246212) (lf 127553751547952) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 15638257863)) (node (node (lf 46732801187861) (lf 7084360451406527102992) (lf 46732801187861) (lf 46732801187861)) (node (lf 26941189365777) (lf 116559910174766) (lf 26941189365777) (lf 26941189365777)) (node (lf 6375923727) (lf 101164465455116) (lf 6375923727) (lf 6375923727)) (lf 139104664576181)) (node (node (lf 48932092846103) (lf 116558433779736) (lf 48932092846103) (lf 48932092846103)) (node (lf 93696104730989123407855654) (lf 138552693194836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061472918) (lf 7231871356900223533078) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3514795)))) (node (node (node (node (lf 1089541) (lf 3277077) (lf 1089541) (lf 1089541)) (node (lf 972878684850667656) (lf 7822176177757792567324) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651826838) (lf 10402988040) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 101166210285606) (lf 778333) (lf 778333))) (node (node (lf 10268778629) (lf 3162439) (lf 10268778629) (lf 10268778629)) (node (lf 96218610196615) (lf 98966650126366) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953559197) (lf 1071941933532561430) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942040) (lf 1044936275599491120) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 87420906365063) (lf 3383707) (lf 87420906365063) (lf 87420906365063)) (node (lf 59926672416781) (lf 6715425585324827770924) (lf 59926672416781) (lf 59926672416781)) (node (lf 1630405) (lf 1044953871208480856) (lf 1630405) (lf 1630405)) (lf 16040960235)) (node (node (lf 117110136283269) (lf 1179664) (lf 117110136283269) (lf 117110136283269)) (node (lf 16308953267) (lf 123157382692916) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 127552879132686) (lf 16309182611) (lf 16309182611)) (lf 1007731))) (node (node (node (lf 11074117765) (lf 3522847) (lf 11074117765) (lf 11074117765)) (node (lf 103914386137229) (lf 6715425576528734748700) (lf 103914386137229) (lf 103914386137229)) (node (lf 101717107974297) (lf 738675560435449868) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728715) (lf 17180917808) (lf 1728715) (lf 1728715))) (node (node (lf 1155085) (lf 3359063) (lf 1155085) (lf 1155085)) (node (lf 22542605918217) (lf 117658348077086) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575607) (lf 16510050422) (lf 12953575607) (lf 12953575607)) (lf 7852630117)) (node (node (lf 1224988445433233416) (lf 6346391609265000529936) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8707709974640019669132) (lf 116559775957036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 81372987424776) (lf 15772262603) (lf 15772262603)) (lf 139104127590573)) (node (node (lf 87421443301523) (lf 7084306412609045069848) (lf 87421443301523) (lf 87421443301523)) (node (lf 93091568025198314593222676) (lf 1490998) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771093) (lf 118757188632596) (lf 134704738771093) (lf 134704738771093)) (lf 1139544861982818492))) (node (node (node (lf 79187223900077411688054791) (lf 3522863) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 999903581552459918) (lf 7822338307344378200092) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 499755) (lf 738675560569667598) (lf 499755) (lf 499755)) (node (lf 15101305037) (lf 127557845188696) (lf 15101305037) (lf 15101305037))) (node (node (lf 112710479093899) (lf 3490145) (lf 112710479093899) (lf 112710479093899)) (node (lf 57727649128457) (lf 7084333443002902364200) (lf 57727649128457) (lf 57727649128457)) (node (lf 11806492703664705568816) (lf 882796796832153638) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 1892455)) (node (node (lf 14161207443) (lf 6420241635954756255760) (lf 14161207443) (lf 14161207443)) (node (lf 131403384971407) (lf 9297978763947629002798) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906480325) (lf 747672308155727880) (lf 15906480325) (lf 15906480325)) (lf 16443662515)) (node (node (lf 6715326495144419672198) (lf 7527082313574408159256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857885867424759956) (lf 116561923440716) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 9003074038853966594068) (lf 122610110881943) (lf 122610110881943)) (lf 141304157438144))) (node (node (node (lf 79790579942186610048679940) (lf 3473723) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125906229502117) (lf 92369580261406) (lf 125906229502117) (lf 125906229502117)) (node (lf 1466523) (lf 85222083657748) (lf 1466523) (lf 1466523)) (node (lf 778271) (lf 1098968476816900132) (lf 778271) (lf 778271))) (node (node (lf 7527046286980976582788) (lf 3285391) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3154485291) (lf 112161460944936) (lf 3154485291) (lf 3154485291)) (node (lf 14295867589) (lf 882806692436803640) (lf 14295867589) (lf 14295867589)) (lf 16040911015)) (node (node (lf 83418980840616371454885892) (lf 7084369458605781860368) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737416605737) (lf 138550143057966) (lf 35737416605737) (lf 35737416605737)) (node (lf 1504262754990112782) (lf 135249326424076) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 139104664330421)) (node (node (lf 48932092846089) (lf 1245208) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107957927) (lf 138552827412566) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603545) (lf 1153003976569258006) (lf 48934106603545) (lf 48934106603545)) (lf 3211529)))) (node (node (node (node (lf 4630585349) (lf 3424537) (lf 4630585349) (lf 4630585349)) (node (lf 253979) (lf 6715389547731715719196) (lf 253979) (lf 253979)) (node (lf 31339772813353) (lf 882790748243132424) (lf 31339772813353) (lf 31339772813353)) (node (lf 778323) (lf 130853024677926) (lf 778323) (lf 778323))) (node (node (lf 11342651529) (lf 3342663) (lf 11342651529) (lf 11342651529)) (node (lf 127004935774343) (lf 100066161770526) (lf 127004935774343) (lf 127004935774343)) (node (lf 16980091061) (lf 1269808) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 1099008059235991600) (lf 1892581) (lf 1892581))) (node (node (lf 96217938911367) (lf 6641512492847125954576) (lf 96217938911367) (lf 96217938911367)) (node (lf 90673421238059478307651596) (lf 98967589650476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638143175) (lf 1153040260453302299) (lf 15638143175) (lf 15638143175)) (lf 16040943787)) (node (node (lf 7822230218758660702340) (lf 6715317487938654404632) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339638579237) (lf 7527136373262611120182) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158341) (lf 6125057700878335901710) (lf 64327135158341) (lf 64327135158341)) (lf 114852675792889672658288700))) (node (node (node (lf 13221798021) (lf 3309861) (lf 13221798021) (lf 13221798021)) (node (lf 990895282651873420) (lf 9297969746852769595420) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115288703145) (lf 882790748511567884) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810525) (lf 135252279214136) (lf 1810525) (lf 1810525))) (node (node (lf 24740957921293) (lf 3211609) (lf 24740957921293) (lf 24740957921293)) (node (lf 57727649128487) (lf 1294366) (lf 57727649128487) (lf 57727649128487)) (node (lf 12819292335) (lf 90170355744804) (lf 12819292335) (lf 12819292335)) (lf 7852564517)) (node (node (lf 79724190736521) (lf 86871082516496) (lf 79724190736521) (lf 79724190736521)) (node (lf 26941189349391) (lf 117659287601196) (lf 26941189349391) (lf 26941189349391)) (node (lf 1679437) (lf 91268592222216) (lf 1679437) (lf 1679437)) (lf 1135037413930598572)) (node (node (lf 100615985504407) (lf 6641602569237720039448) (lf 100615985504407) (lf 100615985504407)) (node (lf 99517816152213) (lf 7896161332227578953792) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 140747421515796) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16040845503))) (node (node (node (lf 13355786375) (lf 3309873) (lf 13355786375) (lf 13355786375)) (node (lf 29140078338053) (lf 116558702215196) (lf 29140078338053) (lf 29140078338053)) (node (lf 516123) (lf 828747553117241358) (lf 516123) (lf 516123)) (node (lf 16980353237) (lf 135254426697816) (lf 16980353237) (lf 16980353237))) (node (node (lf 95118293082253) (lf 3309923) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104447402149) (lf 95668786282536) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115624304824) (lf 1071947981182058534) (lf 106115624304824) (lf 106115624304824)) (lf 7047274535)) (node (node (lf 15944596496403) (lf 7822194185559232315408) (lf 15944596496403) (lf 15944596496403)) (node (lf 855780147877691534) (lf 105564793733166) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15906480269) (lf 1098953083654111240) (lf 15906480269) (lf 15906480269)) (lf 1108019665060905138)) (node (node (lf 7896026205551489900678) (lf 100065759117336) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499191) (lf 117661435084876) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 10066722838) (lf 118211661586583) (lf 118211661586583)) (lf 3219847))) (node (node (node (lf 9740061028098951421958) (lf 3408193) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1026919682631073957) (lf 7895981169550786134046) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 4362575925) (lf 972862741596012564) (lf 4362575925) (lf 4362575925)) (node (lf 1827031) (lf 9445705833427346587684) (lf 1827031) (lf 1827031))) (node (node (lf 25840603766799) (lf 3252619) (lf 25840603766799) (lf 25840603766799)) (node (lf 11745452171) (lf 117659019165736) (lf 11745452171) (lf 11745452171)) (node (lf 15369543813) (lf 1071957876786708536) (lf 15369543813) (lf 15369543813)) (lf 1908841)) (node (node (lf 99516339626131) (lf 7822284257551779889168) (lf 99516339626131) (lf 99516339626131)) (node (lf 91880723694654925561987088) (lf 100067638165556) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101173905) (lf 8560027917512914272268) (lf 15101173905) (lf 15101173905)) (lf 1135041812513849524)) (node (node (lf 84122774184073) (lf 6346391615862070296604) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505339063) (lf 2064508) (lf 135802505339063) (lf 135802505339063)) (node (lf 1549287205854937112) (lf 8560172038198548529174) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3457291))))) (node (node (node (node (node (lf 1106053) (lf 3375377) (lf 1106053) (lf 1106053)) (node (lf 119309428007063) (lf 86871887822876) (lf 119309428007063) (lf 119309428007063)) (node (lf 135801968418967) (lf 107762542403652) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622509721) (lf 118758262374436) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 92919001325703) (lf 3547567) (lf 92919001325703) (lf 92919001325703)) (node (lf 30239724216359) (lf 8264925058224903012382) (lf 30239724216359) (lf 30239724216359)) (node (lf 4094074909) (lf 10403102742) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348696) (lf 1153012772662280230) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 3154239499) (lf 3375485) (lf 3154239499) (lf 3154239499)) (node (lf 26941055131685) (lf 6715398563727063498796) (lf 26941055131685) (lf 26941055131685)) (node (lf 6912925767) (lf 1098986071620747332) (lf 6912925767) (lf 6912925767)) (lf 197919140266024)) (node (node (lf 117108525703317) (lf 112159850332176) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691421747) (lf 105565196386356) (lf 3691421747) (lf 3691421747)) (node (lf 5704933395) (lf 6051198666989325418510) (lf 5704933395) (lf 5704933395)) (lf 16577880279))) (node (node (node (lf 4630683653) (lf 3490077) (lf 4630683653) (lf 4630683653)) (node (lf 1269899) (lf 9297933718055750565916) (lf 1269899) (lf 1269899)) (node (lf 35737953542185) (lf 1098963530357309448) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827037) (lf 13288128560) (lf 1827037) (lf 1827037))) (node (node (lf 80396297311661228071944203) (lf 3539277) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1035927981531660455) (lf 105563719991326) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1564735) (lf 14496235547) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 8560181070686570725444) (lf 1990891) (lf 1990891))) (node (node (lf 783713206245908614) (lf 5829873768000938803216) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 130304812884133) (lf 9297978762848117375020) (lf 130304812884133) (lf 130304812884133)) (node (lf 1777801) (lf 1108016360619688046) (lf 1777801) (lf 1777801)) (lf 68726792233005)) (node (node (lf 47830836387863) (lf 6641539518842936737816) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638464533) (lf 112162400469046) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 1098956382188994574) (lf 64327135043605) (lf 64327135043605)) (lf 141304224653501))) (node (node (node (lf 2617319431) (lf 3326247) (lf 2617319431) (lf 2617319431)) (node (lf 10551960982613777399830) (lf 100066027552796) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 864792845495992488) (lf 1071941932861472780) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6241820749) (lf 134153572876356) (lf 6241820749) (lf 6241820749))) (node (node (lf 42334217805837) (lf 3473755) (lf 42334217805837) (lf 42334217805837)) (node (lf 26940786647049) (lf 7527046293573482151976) (lf 26940786647049) (lf 26940786647049)) (node (lf 1564831) (lf 1044925283906158628) (lf 1564831) (lf 1564831)) (lf 16443613413)) (node (node (lf 1204243) (lf 7084306408210998558736) (lf 1204243) (lf 1204243)) (node (lf 34637770711055) (lf 6715425586424339398702) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124504285601153036) (lf 127552476479496) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16040943791)) (node (node (lf 100615985488019) (lf 9297933715856727310360) (lf 100615985488019) (lf 100615985488019)) (node (lf 101716973625493) (lf 117660629778496) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254343) (lf 9002758786880050085908) (lf 65426915254343) (lf 65426915254343)) (lf 135255903944894))) (node (node (node (lf 13355901063) (lf 3424565) (lf 13355901063) (lf 13355901063)) (node (lf 10773348927599370608644) (lf 1277980) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1548467) (lf 1071941932995690510) (lf 1548467) (lf 1548467)) (node (lf 9298167940976408625308) (lf 140753327095916) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 112711552835717) (lf 3309929) (lf 112711552835717) (lf 112711552835717)) (node (lf 128105521160357) (lf 98967321215016) (lf 128105521160357) (lf 128105521160357)) (node (lf 140750441906360) (lf 107762541953072) (lf 140750441906360) (lf 140750441906360)) (lf 6912794663)) (node (node (lf 29139004497941) (lf 95667175669776) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959233624260750) (lf 9298077843139431333934) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449698375) (lf 9002677717688710758412) (lf 7449698375) (lf 7449698375)) (lf 13724904574675183108148)) (node (node (lf 48929945346069) (lf 112160387203096) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638307581975) (lf 117661971955796) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 135249997512726) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3358995) (lf 1204359) (lf 1204359)) (node (lf 972861642219094152) (lf 6420223628153316507676) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9076653869361651925158) (lf 698136016694919176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368537) (lf 135250937036836) (lf 14564368537) (lf 14564368537))) (node (node (lf 92918464454789) (lf 3260741) (lf 92918464454789) (lf 92918464454789)) (node (lf 10847144907794660253702) (lf 7084360459103108497438) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8389107741) (lf 882790749182656534) (lf 8389107741) (lf 8389107741)) (node (lf 1585337444088905816) (lf 8560262118987189125158) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 81604190059559036492267526) (lf 3473789) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538393350181) (lf 95669054717996) (lf 33538393350181) (lf 33538393350181)) (node (lf 15503909063) (lf 1071965573368102982) (lf 15503909063) (lf 15503909063)) (lf 128108541542568)) (node (node (lf 99516339626117) (lf 9298113855443775946768) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 9298113875234985246772) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 107761669537806) (lf 14295916691) (lf 14295916691)) (lf 16577650871))) (node (node (node (lf 11074084997) (lf 3440927) (lf 11074084997) (lf 11074084997)) (node (lf 10478164998020038606868) (lf 95667980976156) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11511025036863824265240) (lf 698139315498287116) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1827027) (lf 15972810800) (lf 1827027) (lf 1827027))) (node (node (lf 11476787339) (lf 3391829) (lf 11476787339) (lf 11476787339)) (node (lf 1384489) (lf 116558836432926) (lf 1384489) (lf 1384489)) (node (lf 4228309039) (lf 15838961772) (lf 4228309039) (lf 4228309039)) (lf 7852597349)) (node (node (lf 26939175854093) (lf 85771570872336) (lf 26939175854093) (lf 26939175854093)) (node (lf 1062952877763674276) (lf 7896125292435443646508) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663051) (lf 6051171642093026263048) (lf 1663051) (lf 1663051)) (lf 139104127639725)) (node (node (lf 47830836371463) (lf 9297870665461944008728) (lf 47830836371463) (lf 47830836371463)) (node (lf 93089501971846011145191444) (lf 116560447045686) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510599237829) (lf 101165002326036) (lf 121510599237829) (lf 121510599237829)) (lf 1153060609204256956))) (node (node (node (lf 2617434119) (lf 3359023) (lf 2617434119) (lf 2617434119)) (node (lf 855771350710796430) (lf 105563585773596) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 864792845361676440) (lf 698139315632504846) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6241755165) (lf 134153707094086) (lf 6241755165) (lf 6241755165))) (node (node (lf 95117487743115) (lf 3408225) (lf 95117487743115) (lf 95117487743115)) (node (lf 57727112224777) (lf 94569274638376) (lf 57727112224777) (lf 57727112224777)) (node (lf 96718788228421268288241712) (lf 1107975678689460260) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16443547813)) (node (node (lf 12013707411) (lf 92368640737296) (lf 12013707411) (lf 12013707411)) (node (lf 91277957943850287122169870) (lf 7084369475098456277038) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 140746616209416) (lf 112713566560397) (lf 112713566560397)) (lf 7986913395)) (node (node (lf 118208171532423) (lf 9297942723055982067736) (lf 118208171532423) (lf 118208171532423)) (node (lf 134702322458773) (lf 1572928) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 9002893894868871446548) (lf 65426780905495) (lf 65426780905495)) (lf 17249050817))) (node (node (node (lf 13745036271623) (lf 3211577) (lf 13745036271623) (lf 13745036271623)) (node (lf 99517145063557) (lf 7084306415907579953182) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564843) (lf 10403086356) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 7969741127546529169444) (lf 6510338079) (lf 6510338079))) (node (node (lf 7527046280383705464964) (lf 3244397) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8560118005452542083208) (lf 8265006128515753967656) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1459221259950268420) (lf 130852286480432) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 15638257831)) (node (node (lf 83417800140907063963435012) (lf 98965710602256) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416622121) (lf 123156980039726) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449665551) (lf 118756651761676) (lf 7449665551) (lf 7449665551)) (lf 134706483601589)) (node (node (lf 31337759285257) (lf 116558433779736) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855638) (lf 138552693194836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 7305658333195195957270) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3547567)))) (node (node (node (node (lf 872488965) (lf 3293461) (lf 872488965) (lf 872488965)) (node (lf 972878684850651272) (lf 92369446043676) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653868811560468630) (lf 738675560167014408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 107763280150566) (lf 761939) (lf 761939))) (node (node (lf 11342520453) (lf 3211591) (lf 11342520453) (lf 11342520453)) (node (lf 127005338443943) (lf 9297969747952281223198) (lf 127005338443943) (lf 127005338443943)) (node (lf 16980123837) (lf 1098963531296833558) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 1153029265336860720) (lf 843877) (lf 843877))) (node (node (lf 96216999387271) (lf 5829855753602429288464) (lf 96216999387271) (lf 96216999387271)) (node (lf 59926403915789) (lf 7084360466799689891884) (lf 59926403915789) (lf 59926403915789)) (node (lf 1777863) (lf 1071975468972752984) (lf 1777863) (lf 1777863)) (lf 15906726091)) (node (node (lf 6641530511650192507012) (lf 138548129792016) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16308920467) (lf 1474612) (lf 16308920467) (lf 16308920467)) (node (lf 1089988771796639890) (lf 134149948997646) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 1007723))) (node (node (node (lf 13221601413) (lf 3178789) (lf 13221601413) (lf 13221601413)) (node (lf 846763051944411276) (lf 7084360458003596869660) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115288719529) (lf 747682759690207244) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728667) (lf 118759604551736) (lf 1728667) (lf 1728667))) (node (node (lf 15944059559947) (lf 3408215) (lf 15944059559947) (lf 15944059559947)) (node (lf 57727112241189) (lf 117658348077086) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575599) (lf 16509788278) (lf 12953575599) (lf 12953575599)) (lf 7315693637)) (node (node (lf 1225005488064806924) (lf 7084261372214724771856) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 1062952877763625100) (lf 116559775957036) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13758980235) (lf 9002677715489687502856) (lf 13758980235) (lf 13758980235)) (lf 130307497500845)) (node (node (lf 100615582834835) (lf 92369177608216) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973740197) (lf 138550679928886) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470204565) (lf 129752305074196) (lf 134704470204565) (lf 134704470204565)) (lf 17249001711))) (node (node (node (lf 9597689991) (lf 3178801) (lf 9597689991) (lf 9597689991)) (node (lf 8191210140077751713934) (lf 112160655638556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1007677) (lf 747682759824424974) (lf 1007677) (lf 1007677)) (node (lf 16980386013) (lf 129756868477016) (lf 16980386013) (lf 16980386013))) (node (node (lf 112711552835723) (lf 3514795) (lf 112711552835723) (lf 112711552835723)) (node (lf 57728185999369) (lf 7822203205952626606120) (lf 57728185999369) (lf 57728185999369)) (node (lf 11806492703664571351088) (lf 891803996086911014) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 7449944167)) (node (node (lf 14161436819) (lf 6715389541134645952528) (lf 14161436819) (lf 14161436819)) (node (lf 105015105872015) (lf 7822284274044454305838) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758931085) (lf 9002758780282980319240) (lf 13758931085) (lf 13758931085)) (lf 16577880275)) (node (node (lf 7895918115861830975622) (lf 98966247473176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002839869819446395028) (lf 116561923440716) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 9076897043945958047764) (lf 135804250415303) (lf 135804250415303)) (lf 3162371))) (node (node (node (lf 9739988966106397196292) (lf 3506491) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125905692565637) (lf 6641602572536254922782) (lf 125905692565637) (lf 125905692565637)) (node (lf 1400987) (lf 828747553519894548) (lf 1400987) (lf 1400987)) (node (lf 15101321431) (lf 1153011673150652452) (lf 15101321431) (lf 15101321431))) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 11745468587) (lf 9298077839840896450600) (lf 11745468587) (lf 11745468587)) (node (lf 15369609413) (lf 891813891691561016) (lf 15369609413) (lf 15369609413)) (lf 16577781959)) (node (node (lf 86321931657363) (lf 100065222246416) (lf 86321931657363) (lf 86321931657363)) (node (lf 26941055115281) (lf 138550143057966) (lf 26941055115281) (lf 26941055115281)) (node (lf 1504262754990080014) (lf 140746884644876) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 134705544077493)) (node (node (lf 10330573028832560988180) (lf 138548666662936) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101717107957911) (lf 138552827412566) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348761) (lf 7305739397988488773654) (lf 53332287348761) (lf 53332287348761)) (lf 3227913)))) (node (node (node (node (lf 1409392645) (lf 3375389) (lf 1409392645) (lf 1409392645)) (node (lf 221203) (lf 7527046286976412385308) (lf 221203) (lf 221203)) (node (lf 31339772813337) (lf 891797947497889800) (lf 31339772813337) (lf 31339772813337)) (node (lf 778315) (lf 135251071254566) (lf 778315) (lf 778315))) (node (node (lf 6198790635083801870468) (lf 3375437) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059360903) (lf 7527136360068471586846) (lf 100617059360903) (lf 100617059360903)) (node (lf 12684992669) (lf 12349300792) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 1153051255569743920) (lf 1925349) (lf 1925349))) (node (node (lf 6420178585566483398790) (lf 6715299469142098378768) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 90673421238057828838834188) (lf 9297969755648862617644) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1777861) (lf 1071984265065775208) (lf 1777861) (lf 1777861)) (lf 1071986469458493610)) (node (node (lf 7822230220957683957892) (lf 7084252369413516525592) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638579221) (lf 7896071254737473241142) (lf 31339638579221) (lf 31339638579221)) (node (lf 46734814781461) (lf 738668407435853838) (lf 46734814781461) (lf 46734814781461)) (lf 114852675792889672121417788))) (node (node (node (lf 7231862348606289805445) (lf 3326245) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8117414155484147122316) (lf 7084369465202851627036) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288703129) (lf 891797947766325260) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321749) (lf 140749837434936) (lf 6510321749) (lf 6510321749))) (node (node (lf 42333143965709) (lf 3277145) (lf 42333143965709) (lf 42333143965709)) (node (lf 31338833174537) (lf 138549069316126) (lf 31338833174537) (lf 31338833174537)) (node (lf 12819292319) (lf 828752501791981604) (lf 12819292319) (lf 12819292319)) (lf 6778560549)) (node (node (lf 9731956877) (lf 9297870661063897497616) (lf 9731956877) (lf 9731956877)) (node (lf 26941189316623) (lf 123156845821996) (lf 26941189316623) (lf 26941189316623)) (node (lf 42336231399437) (lf 9127198728) (lf 42336231399437) (lf 42336231399437)) (lf 1067481769849749676)) (node (node (lf 118208171548823) (lf 6715389545532692463640) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702322573477) (lf 116561118134336) (lf 134702322573477) (lf 134702322573477)) (node (lf 9002984002601856041108) (lf 9002749779680795328532) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140753999085790))) (node (node (node (lf 10134610055) (lf 3326257) (lf 10134610055) (lf 10134610055)) (node (lf 55528894341157) (lf 9298113862040845713436) (lf 55528894341157) (lf 55528894341157)) (node (lf 1007679) (lf 882790748645785614) (lf 1007679) (lf 1007679)) (node (lf 14832803997) (lf 140751984918616) (lf 14832803997) (lf 14832803997))) (node (node (lf 112710479126669) (lf 3178857) (lf 112710479126669) (lf 112710479126669)) (node (lf 101716168335497) (lf 6715425583125804515368) (lf 101716168335497) (lf 101716168335497)) (node (lf 1153027620231151800) (lf 1098969578946330662) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7449927751)) (node (node (lf 29138736029715) (lf 94567664025616) (lf 29138736029715) (lf 29138736029715)) (node (lf 1071961176664260774) (lf 9298023799943902789678) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306960629957) (lf 1152996279987863560) (lf 130306960629957) (lf 130306960629957)) (lf 2007157)) (node (node (lf 7896026205551422750854) (lf 7822284261949826400280) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772796967) (lf 1671244) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164759) (lf 101165136543766) (lf 135804116164759) (lf 135804116164759)) (lf 3260675))) (node (node (node (lf 9740061028098951421956) (lf 3440961) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1026915284316102788) (lf 94568603549726) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4362575917) (lf 1044920335634071572) (lf 4362575917) (lf 4362575917)) (node (lf 14967038111) (lf 9003074047650059616292) (lf 14967038111) (lf 14967038111))) (node (node (lf 2080514063) (lf 3277175) (lf 2080514063) (lf 2080514063)) (node (lf 15772016811) (lf 123156577386536) (lf 15772016811) (lf 15772016811)) (node (lf 125908377247941) (lf 891820488761327684) (lf 125908377247941) (lf 125908377247941)) (lf 197919140266084)) (node (node (lf 117108525670547) (lf 105562780467216) (lf 117108525670547) (lf 117108525670547)) (node (lf 11215841098488869093392) (lf 100067638165556) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1843345) (lf 747674507178983436) (lf 1843345) (lf 1843345)) (lf 1103514964915290292)) (node (node (lf 101715094462613) (lf 7084261378811794538524) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107859607) (lf 85221278965768) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549291054346960920) (lf 91270471270436) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3195149))))))
set_option maxRecDepth 524288 in
private def p34179 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x55611181550c753fbe0bf8fee9feb12dc7a84ff382460be405483349fe3194c32a850290db24044364fef8cbe135a11ec22104793fb605480ec9fd7089c11080ec9fd316343ae4fe7815204827f2c2f900250f8e1f182909fc712dc26e4fe186721d2a7efc0530a193f761c684789fb711ac23b832c9fb30a447ebc8db0fe53f5616f86f500b60aa27e9c079107320e447ec9050fe9238e471885b91fa216a7e8c703051e3f3e46d88de90af240c42b4fcd80f23f2e44a89030fe53f26007801102413f1e17b835c916324044584fc58dd21c3a7e1cf2504cd3f0625584ce9f7f240c44a4fbd9f7a3efc70d82b11c113efe16482bd1bfd3ef67008e2b056e384a490c35d0e95245e490891f0362245a7ddc2950e953ee637a86a89f6f200441d4fb58e960bdc23c4fb38ea618ea7d8c3a70d6600941324faf8d621c127d6c7750f613eae0a681989f53131c12945458a6219042a24fa7837e19fc12b40f58d02131c3e240f181e2002407a4ed7897e3b5a7cacf950d113e9633e878f0f853e8e3e0840106c93e8610e84b1034a091a7cfc21d096604341244f2f89563cba7cec7710ed61aa27cdc48d0e4e1e7a7ccc4830c8619ac7cbc68b1f2b134c7c9c8d511ae220a129c22304a53e463d9871503413e3e33c87d11f1b12ec3e24f8b8ba21fa44174f6f84361a242d2822e9e9f19843d941a18f621ecc3a886c70d51066e0cd800b0341139e01786cf07920b9414044e589ce119427247dd8fea1f6e00287dd0fb53d2638d853a9e8702b42a580ee907f019c41f481d9202207241fc5e31e91178626287c6824f0ffc17082aa80e31b5c3834003809204cc0018e2680df1acc1314003826601146ee8003026604ac0238043008236347098e2f06b63d0c37d812703a2144a001c13300e201bc02380490082384c37d85190a2e144c7158e290b8a145436b8e25107e3dbc0018e010b3216846d68e31029a00e41e7819d0bc207147a7481789821f023f2c7e5102d3e260578351023d3e1e361870e9edf00047b74f85872a11e27c1c38d081d3db601d819c9e5f120c2694f199d6e3cbc52b47a9829a076a2f0c6fb026601c403780430082363464e835b0a32144c7178e2b0a2e17142f085e30bba38a47198f190a82000c41f8e2d1b5a38040a680390d96004c7b680b10b32168431d8e310f520f3c3c04f81807a004a7bfc58b0c753df62cc85fc9ef722443824813920a204a7bccc670c7522467bb88e082e3232c44840038b46000c00081709eef241441c4f758ea21e427b9c41b13613dc60a784789e7b00e41e7819c907f1b5c35880011e7a1c1406088e904c61f9e3f3883e8167089c0594f6d80021ac436b8f6c9edf1ac47b6c7051e3f3c5c27841718bfa3c7c45e8905017e204c0b84f2f8182288a45fc8f5117d20ae797882a9ed71bcc37d835e906b09ac00947ef906a1a2c3f788d89eb33d644154f698fd620c27b3c6cb0e7d3c6636c8f189ecb0ab437a8f638df21f1a7b0c6f905553d7e0a981d49ebb05340ea48278cb2209a7adc49f04753d6648a88cc9eaf06440bf80129eab05ec0c580129ea71a9c3bd4f5185ee0d8a7a7ce271e86384a11dc65f04753d3632d85ba9e97106426f4f498dee144a7a3c4431e053d1637d85129e5708847954f438df60ab240ac49509c51f863f088149e83162c2e0488d911a200647e88009e7f125c2714f3d8dae3c6240ac81502e53ca61108f28915324544544f3b91ea2052477c8fd11dd3c763a887788bf73c742fd4f39920a222a79bc6fb05553cd600086b70e523cce27788ef11fa223245ac915116922ae41088ce8fd71fac455484b9216212a798c909119d3cbe48a89069e5b1f3c5fe47e98fd222e2789c2211e253cae3318f29892a08f2793c2651e4b2244465883c9e4719842b24f2189263bea78fc00109da17f478ec88b120a22f275fc6631d7d3c6e433890110453c4e3328f129e33000435884ef0e0a3c5e445890511c13c56111822702413c4e251823c9e231c5439e4f0f90ce24044864f0d85ee0d7a785c2f70e6e09b41974f098fda2442783c0b50e423bea782c1950a02170a781c49309b93c0622184dc9dff10fc761436788e60d9a77ec0e504793bee17b83329df3128439c87b49db71e4c76d4ef780be048276ec4a91db93bd677284d09de721f4410c90b10413bc613484990659095608e825482ab0554129486592162192777c5850ba13bb6073827306693bae1c68ee985ee126423c4ee7843619441174ee5921221f2771c49b030a135a770c49906653b7e11e82390936067276ec38707dd3b6e328879c9db3063410b4ed7844606f41294ed5906e236e4818840824b04940068126910b1fbc44248558fde21523ecc7d911b61a6a428c8f710a1213e48a884e9da705340094ed184460952767c58b0b793b3613782ee9213242c4844ecb90f63b2648a882a9067235c4194ec7816a0cca762c43d1d87124426e4ec189320cba75fc22101d2209e24f823c8fdb1fb44134ebd843602f41188ebb826e3ae6410890b10113ade75b8b31017e258275bc0bd018e262275ac66d0d1508ee110818704753ace35386a30446094c0df81bd0f21135e110823a89ab135c22884d49d63086c3228481045d1a3e10e866f095a091a346c09d042d185634786150d193abe21184a909a93ab638f84770c75) (ReplayFast.packedGroup 6 0x16dc28150d58d461cea869c0ab06051bfe78b86fea1a312ec27150cf8972138a446c6b70146008c18a80cb111a13ba866c9f50bee2fca865c6e921931b0438750c7898211e2862c6570f59430e4108eb0a18311a411e50bf87ee076a85ec3cb0b7117fe2ff8fd4a16f1bcc28950b58ca616ea848c4c720fb1a04768507591be404281bc715206d40561ee81da9fb306040ac4fa38d7613c27cdc6b111ad3e6623284169edf125426b4f3b871e0562384d0450a191c1e38486970e0d3c7e33d82509e0b14dc0594efd998618ea775c7e310893b7e7d786b1004e3c7a76ec04d067e1b7414745d58baa3ffa75ec0cd0025245633d8ed09217196411c49058dea0aa2002cf3b0009240e3228f6e92030afc7ec48ff8f963e6247bc4c11f4523d61108ede91bb122c75e48d78dba3baa46ac6ad216d232e24690149193019485a48c780864242462c04720f90fa602983e89177014c45d48c38f263e6a460c65b1e0908be10d822e848708741214249843a0922452c6631df91e863c987a08463086c1184233843608ca115c21b045508b610d822c910f106c76e4247843a091a122c21d0489095626182548f3b1e4c3ce479f8f261e7a3efc8870fbd20a64438828901b221c40648a391ae235243cc8d71149217e43c885e8ff721e43fd47e391961f8a44dc8cb1135200e4658802814f23dc05348a191ee228a405c8f71015219e48088669023242c40847fd92161ff243bc90b1141218648a8860829724540a54055922a0152434c91510d121d647a88fe871724141c547ff920a1ffa3f8c9030fe11f5e48187d68d37237434d462591921892439c8c50c49218e463862490c32304312481191861892231c87708c5203e43a84628ffb21cc231438b90c60e2a3f8c8610715052e407814a8fbf20440a540a78ffa029a02ac7f100a900163ef80048faf1f5c00247e38fc6001281fc7a30d8e40fa829c22120e93ffe02990529f631ae47ff4fa784463e9a7cfc6751f3d0b361668fb0a17712dc7814f8980c23e22413c221104d05661128158846f088411b4239844208e211fc221047d0946111825084af088c12b424f8446093a76dc48f1db53d860328f60824f01940934fa589823e9277cc6611df142ce239846f081d42be0da8012a0f7044400943378dba211c1484331866211a419b4fd5804e428a775c2bd215d225638a873a9083240c420889520f60a421acc4bd1dd50b7e16f805b1faa1bd41a98359216542d60a690b4a1730e6c0ce50b785a61c0a85ac40b03b542ce15590b187ea11e2857c3411fa142b60138faf1e2e428a45cc625117217427b0c40b1ec142ae3589010a1531f6c44b50a78802429637c82a68e87198c3a148af921622ba851c6b12051428677984cca13f01a47a2509d8d5e1c1284dc12d00f1426600c81f100f5425e2e4850ca12b189445cc8b912022312849c3ff1e6d424636e907ca11f02b431d508d80c6144a845c6b121131b5c3815087826601e2842c6af202141963a886cd20c9418e37c90628e031c043fd5003a0061fea841c8fd00f516b62d6863aa103196c2de48ed920a23b2402c903100941b618a86b70a8241b283fc85706fd222e103888a90e324544388462a0fb0aec827507b8352143283cc6c100fd41de353874a91770f8482945c3912a240c45d85fc8b7f16fc31485c2a0eb197c11c50738e1e41c634f874aa0df1bac3874383851e0e0c42bc857108122f6234835c9117176c20181d8878b0f141dc84788bff222c2d18905117a17fa836c7130e5141ae1e5819aa0d31d6423c50678672048a1f4c3e9206a414c2eac5d5113515862b0854f0c75412e024904a88131d5423c4405880a102423c50658b6e0f2c3bf43e38dca0f8a03fc7150e7d01f62628478800301f4000807ea0c710041555061803a13c282fc7150e951ea60ff87a8a0bb1ba43a5505b860a1cfa82cc8211059415e17f847891fb23f44455055803a40f2829c6e70521049e3778126a0a3132c1c14fd983d20f847ec807ca09f0cfc147504d80663eaa825c6e30b8e1432824c4c7208f1a0412948478e02211a822cf39112d410e3c886f11f1d175646588448ba717542e9863aa0830d04147503f8e7a1a9c3bc503d8d76168427845ed8f4e11e22f5c5eb0c5e17b281dc6052073162c2f450378ea21b3435450298b4613c2474c3e920511c0643c88e90e0140d637185cf0a1940ce808804911ce1fe603d841591961fe2209c41308da1052818c02b027a3fe2817c4bb1dfd40b6005800703a940ae00381d6a0531b74027829087b709bc0ca83d787b6119c1eb4f3780d23cda813c1bf0cfe17a2812c48308fa11fc58f50238c4e36be26087c283bb07746d781f11c6d07760f781f51b6907660ee800f03b1408681090231c120b2c71c5023859e0b5c70150219a8e35041668d3aa03f00d413d501d895a19bc7ca501b8856107421389d8a033275c2168b888f0305340cb477d8f021a843be47438022035476f47418e861a7c3a050178a4e1a5280ac7930c9a03047cd8727063a404e487884d91ee2132808c6db0e09403e17a834ea01b1b44141500b815203aa804c7510ef50ff63a886cd0ef50fe61fe83f908f1401e25e840ca00b05340eb500390f223a2800c6c91e213ffe010831704c53ff60a6819c9ff7064c1ea4ff9815203ba7fbc7590731)) (q (ReplayFast.packedGroup 6 0x4972939c29505d149c621d829905d10d9633e87c286c30d942378360a4df061c8295235893648d2461c64123aa230a936c2f5063949ae1498412a47b1e3c91e5269830e16ea933c647226949960e18214a4c71b141415261898a1f1292fc6591dc549760c29258a4b7037c78952598946135a92bc4a31e2615747a7525581be08e2929c2f506da232a928c7630765493e3e484e4a49b12ec26e524b8b260562924c4b71e01491e24a90d2a48b125c3d95243892e1f4c2715241892210fc270523f80c20a92458c8b1121948f60e28410a47719e434a523989761f3c27052378cfa3e328f8c4bb23e148d60c2823690ab0d3c42a8574a3c7056c8f15233896e3bfa8dcc48b23721d8c41489130f4145ae363916b0e7d48c614a829f089548be3ab8596a45b0ffc0328f5ca4571d648bf5229892246fa1d1c3a3069d489e03282a4a44b1b2c13e486b8ffa21ac1f543a39066214a119c3a3046546c632991b0a447037c79547a18e4e19343d0522189461eca90fc64d11854876251823aa4371d8c78752198e421ed2458c8b10b55485e14f90068d371f8c34d4fc1884e3f02869c4b521a5485624487630f39484606d9210a4270bdc2628362a423033c009520f84d20ba2906c38d07a9150e2988542a40f1964903520b8cf21f3434a52098346083a903c82709ae00cc069817700253c3e2448f0f0f394816436882e854f1bd415352038cb2135a6d3c1251b4d47f624f91fca4031bc40d051ff8b1e0562741c2b51d0522ce41488b2a3fb19648d251fb81ba08dc199832d030647da8fcc32d23ef1b2c14051f58886021c10a51f38976124c8f8c7cf09c547be24786510e421e7a8f6c7a3065d47ae13483d2a3d3124c8df51e78b16179a8f2c0dd1e25478e3af83d4a3c30a1c1f651df81ba08da8eec6770c0e1a528edc5310ae947660c683d4a3af018400951d59222228c34251d381c20cca8e8c3cb0ef93da67b48574a39f19ec76b51cd892e46fa8e5c493238547260b3822e9e1f3c3c1d951c796e602d477d51c587b211cc19751c389761f4427150778a62151a821d0430de241da8e0c19309ad434624890d0a37f12dc27151bd8cb23dba8ddc38710e146c633b91b0a373121432380c702da08ca8dbc44309c946d63e891b3897620528d8c6010d2946be37782a690ab215445651ad9142209243cc879122146ae367827ca35314c432687271186031c8d3c90f1142151a8d2c0dd0479468e19691a185f61cea8cfc6c70ef61a9c39d4ec3896a10c4761519d807209ea2bec57d17bd466e3e884e4a3330a4c1ae51978d8a09f28cac6591e51464e13e827b0d3a001c15451918cb208f28c7c4b5087213828c6c0c101fa0db48c5c249231304dc8c3c80b1061461602386e700f63f2c286480f8d7e445a299c02f04fd0f9e162911687cb010c0988074861f07bc88a88390001029e3fa87f31eee236c7df82631ffe1434187830707ce0f940d6880f0fb614cc0534ed380be3b4a8c1c6e7051d460688b81331fa545fe0a78398a2fb452c23c517b80c2425a2dac5b51e7945e600d81331fa64562001c07b000600028bbc6790f8545d600e81f5210640f28b9c6c50e1d45c600c909911fa428a7d1c5a71f45218e79c8047003a1ac43ed84f109de14cc32385750fd6218a2d8c0610b6145be36e8704a2db1b747d7516b8d4e1dfa424c49509b90d1e359801b0dba010c3fa87f31eee236c0378265118e43b41488387090a0d141a3887110920c728b4c6a520ed459e00c9028a2cb0b1c35e83ad00ea20e41325131807244c285cc6bf2171458e33f8ed0a2c31b147e2515f8eaa0e628aec06507fe0aaa8adc0390d9e0f3c14051598d66445a8abc6d1007a140a8aac4b51dfd454e0568f48a2a301e4881c4152205453e36d801b229b1acc89f514b8e3a0c0a8a4c01d00f5451e353869f0efd451635986d71ef6445a84dc0170086426a8a1c14d078e06728a0c2d9212544fe3808078a27b07d4000513b8d6244da89cc6bf09de098c29e83051ff144de27884ef0c8e161489ac5471142218a899c31106fd43fe16e90fea0831b84820513185ce1b14897c3c7050144b637088c4a2530ea4894512b8d7e13ba890c6e1002e04b489051298d7a0992893c5350e3d44961c68410a247168c79251218692447e03c911d9fae0a3a88dc6fb055144061e19100a233015c09e80a920cd445e010831104c5445601383a704c9444e3678280a22343c447048e386fe238c383510f8c4e17a2886c69d04fd442e24c8efa9d9f0634767510983720562883c6c504fd441625b8ec4a207239c3835101864a09ea792c6bf04c63c9427850ff8dde1b1487ec2ab05520a041ac827ea1f71b4414050f98da209fa2e1c0510b92170a854c1490146007c85450f780b2080c04f50a9a152014287ac02f04f543ce3598f7aa1e33ddc13250ef830a126c33184d6a17300a427882650b3242e2876c6dd05860a3a875c7d509b21f1a80ac8db20ce3ffc0089014a0cf1b9c02988db20ce0a3a874c99121cf264c2f9898ca12f0d6c37a82ac920b053483d90048b630d6c48245958b2a1d640ac45ad8b6216b2028c051212d434e21c84dc86470c8c38c90d2a1cb14f439d50e3896a137a870c6891022233a86fc38d07a1239637c82a890eb21d447250dd872a3fa286dc2ff0d51436678b8706a1af) (ReplayFast.packedGroup 6 0x11d431b8c35188630ec3a6c6c50dde418c42e43818c5a18e496786330c6e3ab423b847104ce0d7c04782af014a0b1c16a82d10702159400a846b06661d3465688030a82146467f48038c6618dc9728cc119ea33fc8a090631e8a14742f4474d8e9a4b9c681474d8dbe0c5438986ef100632fc67a86c50d6e41b435488eb0e9a1f62401c6ef08ea18dc093906310061b1442ec6a925821d72401c6330a0a18dc2f78cc11912333c2a085cf165d0e0601e8521198d029604792cf10ba0294274895b0592148461140a590ba303418a8bff08d611dc19992cf08e2099c1b18cb1002a18e410c82210c5a089c1118565183a1adc836854111e223cc50f8a7b100605c442f84f30242192c07b83390256032c1c080a5095a120433a8249105a2084408859f045d217623b847104ce0d8c0a08227044611dc238826702420d8a047c47708e2099c1b18339259e11ac1998227044621746648015011e23b46068031005e30f46228c350d6e0dfc1318f7710b123b618a837f10b223b47bb906d1f62256e4ad803d0062305a4adcc1d005e3302047c6390c5a311c6128315006215946828541158e023c4ad485d88ee11c4133835f06724b3c00a89c1188a217435c82631076216c1bf847708e24b241b149c188ee11c4133835f06c64b3c23583330c720894316822704463e042b289c1199304ac09049c18072089c1128f81067200544e08f3519913d8e1ff902c9e6b089c1128f8100f21fd43fb8f3910b60dfc18a8c3d185e1adc8b38c41259614946214cc98672311c68283150a822b1c16e88e31a3d270611382251f02270400087f50fee3ce442d804906fe0c5461e8c2f187e1adc8b38517188127060228049044e08947c0822303c2270466481d703aa3cd41ff8c7b03de33da79ac0451992450479a85d903de07d463e4cc98e2630c46648c8e9e6b1c4c61d8cf519930c542a08f34938301140248c811a1e32540f7914119f9217600a8c45186a332c099837f10b22174476841520da330401d8c7100062356112822303c207bc0f18cbf1912215e1ff81d484cf215c1338c988e5319bc942426784ce215c39482af25b20b1c16482a90dde308a394c72910ae32c46228fb11076216c46a8227044604a4629472984ce11ac23b8333259e215c6588c450c5a18cc31c86371d5a005461a8c0d0d720b1c131883711b61ca44e08c37008e41024e0c713186a1ae400a82c704c63ddc470883708d611d48448c430dde0b8461d89c10fb21d3435486c318922c2e1e983a91635270636f8519187d1ca623584770666089c1118cc91585099e619862d0c724b3c018856508d611dc199885719623114113822304ce1ca47d8883b11de216c83688d525aa317a46ac343025e0dfa394c031044e088c660854116162b1c1a1808f023e3152133c031055e099c660854116160d047b18cba84cf0abc01882c90562099c2a08d0311aa3352133c2b10d720abc0168713002a08845858a1f0e520dc4479895b0fce02347b182671382059c639485790ae32c246ac6ef0551215e3168639044e08947c08565259e00e4017846b08ee0ccc42b88d5187a303461786b7200630dc15486d50dde310c16a92c6a0070aec96648d5844e088c18a88d50a822c2c7b1812925c13d8e31984711ec60aa246ac315183a235466a82a90dde340c16a8acc91ab0d0415d8ac290af00e40178227044a3e0400a82af25c60c549738c1d18f204cc46a8cd506821b84023837f10ae0a3a46ac2af044e08947c082d905ba33d468181ef0dae23548018002a5cf1504972c6b71e673ccc83652e3855e00e40178227044a3e0461e8c0d185e1adc9668c3705ba310c36b92c6a59b089c11183410dc2011c14788431e72459c6208129185a15bc28b8c3e99930d0c0948c2c988b33249668c4499930c4418a8cc8a5c34b841a1833f19b94b8631c86330c5a18dc62b83411ef14b7e11382230251447e113822302523c5419c812b223d4b7624092db895a134296cd2d905620b1c60c52d999760aec60b52d7a5ae0b2415e8cbaa5af331c1588cdaa5ab050408f52d38d6244fa968c2c91ef73dec03752cf844a089c00952cd862630d2965c225044e4b2c16a8c0d005e004a965c227044a1b5c9638012a59304ac78a52c7844e08947c08c3d002a00bc01c8c0d185e3b7c38185a711ce312420a86cf258a07bc61d82d925814b16113822300020f94095812118594b0e0d382449f5b197424e8faca5830f2413e52bf818e08c295ec29308760bc295dc18d0882084a95cc641018e08c48d692a8a56f1b2436385b89deb1f2c3218ef50f3d21fe436887ea56b1c6c31d52b38cbe02c431d52b18c8a4722957cf13006649620e7c1c9039e004a956c58b0c0616ea93ac3cf24e94aae17e8362a553190483b52a78eda1dcc35452a586ee01cc09d52a3897e19fc0e88252a5431a9434e877ea53f191493f529d897e06f4127529b8cfe06fc12852998cfe06fc1295297897e073412752958c8a49fc4558688a52719b4948c64524fe4a3e455868aa51b03fc124928b9eb21852406c80d11b14a26072823ea50f18d431885e8a50b0924941cf590d114a063029268a4ff122c05e8230a4fb128c3d8527b8b0a17d42d552798c9a469c3d052218cca488292cc66524b149de0c283d6a4db11fc1b5926ca4eb1b3c141525d8cca))) (q (q (ReplayFast.packedGroup 6 0x1054278800300f216640f08047008a1bfc66b8c9118f607540f788f28e9b0ab4113822517fe3e046418cc9182a32746228133002e00c416a8b2f0e9a145c69386d50dea335c023911f00f231843f988db118d349e35887150e961edc68986d90e02333e00b909b00f23184023835b19ad1d360188c9d055a30545ff8c4519062cbc11382251f021bf43a64b2f844e08947c08cc90e2a1b2c3198471165e342c37986a90a261e1c3e14b2f8d621c5409980170d960b5428b8b2f0daa1b743a58cd706720d6c630909b0fea1fdc79c885b09de0dfc29e905a9993340428b8cfe9907305464e82ad17fe3114099801705aa01248a84c45988232740188ccf1889256e364895a97ff327460a82d5055a2ffc00b81331a4e332428b8c831989349e36d8049166601e4662841511ce3ebc28f8cc097ff327416a8c410a2e2ffc667c12b1e2a2cb2664c2d50dfa18e4319862d0c6e3bf48bc9145008e010c0228d0f19ae318464885b1212e0ffc1794c9799fe2ccc6604c8385aa45e48a280470086345c66c885d18c5311616a8c45044a089c3658f81002630f400a8039185e320c962807503c217646184c838fea105479c88e71f46422c7d78c49188e1b6436e8715189630dc3a88fb8988b08941138c3f17fe1b6c0248f81187a00749694c23826630ca5ffcc35187e2cce024914e965f005c7d788e7082a01e40248ca2965b04c40998c2c9633014c46b485785924562156cc9d044a089c1568857181a30747c08c17059245647bb88e1044e08947c08c1705921c1a42bc85719411d3601886cb0e2a089431684750c6e089c29680130de600e435487b70b761d343ae4a1f8be207840fa81f119ea31e401c888c90af327416a82250442089c7c08857186a1acc00d870711c2239c7bb841504ca4b141cd81e103d607c46188c2f138300ec3c0485785aa215c8ac8f771381215e0998227044a3e0416a910310ad256e2aa807e90af005c1128223000601e40f081f503d6011c65f8c8910ae32ea156c2ad1939238e47186f50de23382471cd270df23372382c0490a190ab615682d522060ab416a895b21b20b5400e86b109d23f54278903d0b32327c50f8133000601e40f08705008e088466f906b18e51c1650f800303d6078411282270e0a0b64471803f0025238e110822311c5287e1108c2f18920f2c0cd81e103fe01ec0228c308e0b08841118133000601e40f081eb00921c14471d22d03360f2c64b470598f6424c63646ff844a088401c8198855b256c3588c0d1836008c15682af05920af460b8c190dfe3f5481e8c1122b6309a37fd06318521b6437f42ad8e0a1b5436b86d90dba30946148c190802418c156917b05b20ce46078c17025e0c44471470580461ac411282210e0a42b44708c111e723ddc278903d101e16646138c17079600e40cf495b85a6256c4e0c8e10e0d256e1698225044e3ce47bb8fd50e0e239c20a895b181a30444078c170072004a4adc01d03ea000c96248f18e2a3ee2446c225044218b431b8199217a065a2ecc225044617640eb485f8d621acc673803d1979200e36c87048e9b1e8c23b846b207e1df41f2c2730659032615f81f500f502964018fb0806332740188cae80eb01140f18074811f028c09780ca806311ac23b8333259e023c60a80a50062328431686390062159418a874c814b00546068031005e00b461e8c45186a30bc052852918850296164806f107a05c485185271881023e619808f259e00542358477066604cc05283e50092032442c8c6525be0d6c66d82bb0dce447a42cc0490d5a0b5436d913e819301240998315002a028c42c885f1a0600f401d8cc718fe0b1c7d88837107620f43eb8801082a03240ae807490bf04cc13348598d5a0b5436d870121350f9600a888d02660c5468682d511e21fd4421885906fe0ce442f803b18f64b7c6308edd07ca335c0f181ef0dea0ab464888f387fe33da42fc6390c5a217a478c6ad0c720894319862d0c6e089c79c8f771f623bf47c08cff11db1504277488d862a18e43168227044614542b288ed11e204a41ad874d1a06335416a888c91e30c543a68c5e91db04cc1338d0305aa23ae881909a911b011c36e911e900720f420a8002814b029416386b9222e20f420a808f259e005411382230a32460484d8049008e31844018cd690bf159467f874d8a822cc21c0c4cb165102960998315259e00542358477066618e4112862d0c6e089c0528381055e1d347c080390d8a09bc173856510be2cc42a08cf519aa31e40f7804700ea1fcc46d83e31a121d443bf85250b75217e31686390aca11ac11086370f6a170442f8b19143e2ccc596876302da320a42fc54119ea341c63c83ab16351d3618a846b08ee0ccc3a686390c5a2cc429085648703029418a806d08d611dc199838125b22b321c0d161011d02962358477066602941c082d1062a2b3a1c0c08f05ba0e0442ec2270446200e1ad8128870302940998315259e005462a80a307021fd43ff80cb0e9b15042908cc08703010c168801500f1029605282dd05c232fa052c08f0dd20c548b980a484cf150444640a588d611dc19986330c6e32fc09390631912333c2928cc50bd2172c59e408f88d611dc19986390c6611c431684750c6e3ab4133835f011e0abc05282c705aa0b4440183811996347c3a68cfc9007) (ReplayFast.packedGroup 6 0x179c66c8cd719aa31cc4f5c5c90b46079c4f54c6991fa4262626c33911b60a3a615ced504c530a601b85571fd5309e23b846b0442089c07680f1006a0cba612c225044e01a40094c238d7e00a47e9826298430ad403c4c1f8d5a0b0c3814c1d9a1e325466e8b491a2d306e328848f0f3d306676584d0982f11c431987c4982701a488d4c11909a2202607ceb7126130366068cd105aa336a606c2bb058633b25ffc7b703412dbe1a0907f20812da600281728a7f14fc4304b4983d617248c2485780623274619812f0266314c02b8c14806300c42918031259e00b400a8b49193a2da46198ca118de215c41e81712146149c6544b69805e32625a4ccad0a5200c2596d0f310ad2c2e01792ce95af32641628c9e95a718e4319862d0c6e30fc1888efc959332ec19f8c54943f1c5482e4a0f99764b5c76e8cc6929324a44a480c71281169e23b84710b4d1bb6377870e855b23f4276427d98fa07d463b412980f23f5c8204031855a00c4656408f85a233e2018c08f193a00c423b846b08e21b0413e832d025230943768519183e1c3c16e835f0ade4b7c60746ed984a089c1128f8108ee11c437786ed0dd64b3c60c835f00720d042928c111852307c60e86330c5a18dc61085e50b76168c2e38b688253149404784710c6604a43a6c6eb0f8d04a664e8129165a11dc047847106c6089c112846b04fa0cb47c083e7044218b431b85190e9a0aa4970801304e600e42dd89670576011c5078ad300f22b5c3f9816d11b632048968c4e92cf337466b87e78ade315a3a6c46b08ee09f41968225044e20d22d3c35f25bd0f9e00b801d187904a6235847704fa0cb401886c1011e04a21c0c6ef0e9904a6113847708e2088c094838106bd09f6047852104fa0f9c64e847708e215ec2d38363165a1f9c400c96712fe0dac4af47e7993a2cb423b847106c611ac4b492e10dde0aa417084dc8dab3d4c39e43e78062148413e86c1011e327423b8225044211c43168637044e1cfc351801307ce1b54292870f0b720b84173835f007e4b7c59692e10fce10f4221819a8fcf00c43908221161e2d6c5178b6312ce11fc2bf92b916dd1b561f3852104fa327440082af0daa1f9a400c03107ce089c11286c100260054290827d011e327423b847110020e0401c835f0a4a146496f8b2d17fe2c2c3fa8f3916922b2450f8d00961701e4585804919ed2ffe00087f51e722d245648d051d5a33fa5a4cd111a4a15bc6344ac99f46415463e48018c5a11ac1f38227044a004c00a852104fa327411084750c6e00fc1e985250b72066c0f08525100230d46608cc5199a000c47e90549003308c292851910022c2c3fa8f772252341c4078c4887cf089c11280310d821cfc00980150d461d04290827d011e327423b847104461e8c292851907ce4b7c19c835f07021d343f38801024204ac5858ac919312c2e03c8001009207d46854ac98fee216c564905118992b263fb885b226520063f38c3b19ee33d465f80490d7e46023f3c2c705a232fa3a6c2e10e1d0f9e0a285250c6600c43a087a30c5a1a542c0427d811e309423b847104fa0d7c96f8c0f0ade146460f427d993a023c01886c1181a09f43a0873d0d46307423b847107ce169c1b143e78a7a008c15492df05ba0b846078c171836028c09783110d7e0f9c7db80ca8b4f15ec78a427d983a3094360847708e218b431b827d070230641af83410e9a0b9c9609131184e30442e085a716d51d36360838118320d043f387a30e991f9e60d846b08e230ac26f84cb16b51d3660d8c1d0c5a18dc61386d5259e00e41378c110b82169c1d58b488dab11ac23a9197259e00e41ea43818dde1bfa13ecc250d8209f436a8c45182e09f418887e70e9a306c23584711856137c1c047e78c6618dc170906322ba14946148c130bd230842e58ac88e9b306c60b846b08ea1e8c5858c268dab305c1888c2508ee11c460c835f06822c3a13ecc170daa1bbc3768c1925b2307c1a08053101e3b54147408f993a00c438a874d12b63f34360807f0e7a14f45ff827d1f8a0abc3f38c0d182e3074188880f004220ec400808f10ba303a3f3c0310e2a1b0439e807f17fe09f43f38ccf8036005c61a47e7844e088c01886c100fe1c5439e8bff1f8a15ec09082af04fa14f44ad8c9d0fce01246678cc1187a04cc188807918be1fd43ff808e999f1f9c02480310e2a1b0439e807f17fe09f429e8c9d044e088c15785250af215ec0908b2d00f21fd43f98f391f7e13bc27686970d7e166438290e7198909f637482dd04f92ffe3748bfe8fcf00c4360807f0a7a1c5439e85190dd2256c64e8cff187e1f9c44984ef0d7e330c13e82dd17fd1f9e09987fb0fce400c661827d055e333c84d92df18c1400e163880e9f9b0ab46564f45807249d213ec46b0c5a11d431b827d254e1aa43d887b70eb91d36156874d1959349e0248fcd2095320e2e28704988b0abc387474d8dd200c42358477065a1b2c11382250e992ffe23b8471044e088c2bd874b02420d723a6c01304d61c3a37fc2dd0e1d0ab664e8225044e0ab460a82d517fe3e04622801702661d3464186ff009201e420a88e71a4d3cd68458ead8ade317a693ccb121163282641c2ad0a2e32a2597cd1721163402479c0430a2e318a37fc133002e089c1128f8105aa088c6878cff21161ac447088e71e72)) (q (ReplayFast.packedGroup 6 0xc1420a8079002a043a094c0cb011e32bc110822719ae2ccc65d8329006a043e2ae80f28197023c0188857008231f4065806100be0f8c094810f186e335c64580170db601e43f984151f7e239c0288c450a3e3362087c08f0062032c03083e318fa04a402f804110ae1b740d683e7002e006461c8c3f1862043c6238c2f163224043578c3b20ca31220d6c6dd0062017c0208857011e01e43f9841511b6239c87681ad068233a46468b4919d6147c7d78ce6835b00c4020808f0dba215c03c87f311b60a447df87f500c2017c07b82191a1e32546048c1d0a1a19c42e681ad0a3e218c68241298062010442b8ced1886336c68f801702510f8e0658caf0e2a00c402f806118fa010442b808f07c60fa461f8cd71922005c03c87f311b643b4474833918de344a1f4c08f10ae00c40208c7d0196018402f8caf0e2a0f8c61980f7011e005c03c87f50fe6105446d8fbf11ce321c36d850d0ce232bc38a8745011e086481a80510b9a0fa48768fff067206b46378c0b1a36218c28f8d0887d3023c66c851f1f5e33521f1cd0d1886336c64980170dce0fa403c8d230fe63134637410f986230dc1f48c4a819731f4065810f1a190dfe37a905e853b2ffc319847108ea18dc3ae87a30f85043e61f8c61011e23aa065ccaf021e1b2c63e80310082215c04780cb0db60f8c03288c5002e01e43f987f7082a3efc42d88e706fe31440288c63053a319c28f8f34853b0194628874505390dfe0188065195e1b2c0038857011e15bc14e8c8d192a1c5437a874b06720a5413f830506fd0a7636d8041050a32bc365846b0c5a40d402888e3118e2b4c68b8d011a361c542aa829c95a70a14471808f195e147c68287150e960a5458048c7811e42aa462c6db011e08646008c2d186230343fa87f31e723efc28680510ad215b4620851f07ce44ec61e43e38db600c40208caf08ee11c41ae83e307ce005c61c8c2d186e231c2b78845188e226c38a851f0a1a31bc62085c718950f8e238847706ba01b4018806b0db6010442b808f195e18e4319862d0c6e088c03c87f311b63efc28685c5118a316462b90411ffe3de41ee871503b20f8c6378c6a87c701e43f988db1a4e0f8c631820718b9231636d80310082215c04780790fe63efc28685c5082a239c46d87f51e7211c423b835d00da01ac65782230ade23146778cd10e2a3ffc1ee8c6f03b233cc69383e319d6081c67248c5811e32bc31984711dba259c38a874b18de238c3e190851a4e337c66c87a30a3e1cec66a853d100b1ac427740cb8062010442b808f19da310c632801700f21fcc46d80cb1926019466d87ff8dce2312065cc65188600c442b810f18fa01b40d1806b195e001c2b78d1f0dea1c5402086cb01960c147dd827e819732bc38a80a3002e023c235862d00f21fd43f987ff1f7e032c81a853d1a460a765ff873a821f31f4018804110ae023c23b847104463f6c66780790fea1fcc7bb8fbf15a60a7419c835d00ca0a540878ced198e310c6328c9323020c4405187db0d2e29b40d5850c821f215c0188041011e333c03c87f3100a3efc36d850d18fe315461a8c890146043c0d587d698ff215c0478b3295a734346748ad300de330a14ec03118fe01b4176829d10ae023c6818d0b166633e2685d05f195d340e018806d05da0a7403288570082023c6678caf00f21fcc7df87f51eee33b46638c4318ca324c40791810ade40d468186bd1a3e348c81b8d2099f331542b78cca98ff023c42b806d028a253a63ec4710062018c23b806906ba01040478caf13d6145463e8cef19a231648908c3898fb023c63e8c6718ca315c7cd8c5e98fb30343f9841511b6239c62288c7225a347a622ccdb19ba422c66a4c0da13630ca4f5c7150de61d2a047ccaf055e31144f58c0d18fa2b5c0188069055e31144f58c7d0d962b5c018800704fe0c14047828107920f1c606806100ca010442b8d0b05aa31fc6218c9318ca00640f180a31a1a1b2c235862d08ea18dc2b78cf91a3d342e62289eb181a0abc63e8ad700620184365800704fe0c14047828107920f1c032804110ae11ac31684750c6e33a462c8c7518723234051856f0032078c6778cf980ee1c547dc87f50eba1edc3ff87b121ca032a63ecc7d19da0b3c65e4c7d85aa0b1c66349eb93d63052047c08f05ae0b54672408f811e33b2622cc7d0dd6311263ecc450dd231f256bc03515ad31163608c44997f019c2f248998d92331431c82250c6618b431b8227007630940098efd00ca1b6c64481eb0b92014444c88bf1efa15542814c9f838a0842585c1fd013d2b5e365832904fd27ae64f8c9b00b627ac64e8b0b15ad327e4f58c9f05723272650c55d1fd527ae65089eb012a4b3a650c08913d531f623886330f8d27ae15789eb18fa015c02d805d00b2322c6468c5119220af464990cb0ade325263ec03100564b3a4f5c9eb18ef001c015803098e711ac31687410e7e1b1c3d84c6f8de21d2a4f5c9eb010b050c042803093d7148c0d182af0c6618b431b809f0a4e14a428d804100ae016c2f3888d0b7631bc63986cb04fe0ca463b8d0318fe34344f58d1498ef1b7415e8c59187233ac67490a918e931ce31b862d0b7618cc0d185e718e631dc63e89eb198a0adc68a4c7d9a1a0adc6614c7799820adc6814c7398fe0adc6384c6f8c6e18b42dd86330346) (q (ReplayFast.packedGroup 6 0x43c003806f011e32bc1428047059a0d1c2d392e107c61fcc46d9041051e1b9c68743e3800e00c4019801500f201ec09885b703e2318a1a3c00700621b0414e42cd8a4a01ba14ec7150dd21aa40b8c17104fb1c5410cc46b0c5a0a720b8c73b01ce1cf2087c51900dd032e35f911480eb00d4009406f995a032c0368caf021e01bc00a801d00360064612851502e101be08780cb195e09f410c80750b9a0864657855d0a0a023c612885d006e00cc01a8c5f19ce31e466080430262332403c81f10fea45947bb806f1a0d01d6065810f04fa086404782cd184a00dc019803519ce01d409581311e2a317a166c0cb021e09f410c808f0a2a3354094804719ce317c098807919ce4b841f14219995e157405a808f043208841138007008201a403180f31fd60ca40958515198201e46038cd5068e317a13ec10f0196023c6578477044211c411384e904fa0b34003804100c60d742ae89eb194203cc0958305065201e46118cbd15920f8a166c27d021e032c65782cd0b9b11dc23889eb02520d72166c27d0d6213a408780cb011e0b346688047259e00cc63a91710bb10b3609492e1059a010c1f183e9826201e21f1c7f3082a236c47390ed18890b3662b83e3008e235a13ec10f019601a4612803304fa04ac64e8131059a3c5462742cd8b9a04ac612803500d21ac4047813107c60fa436b88e111ce3b7c7bb84150b460b3403d8f1511e517366128035006601a442e85b70256023c65782210aba145c07883050b9a010c098917119d5173662a912318c516de63a8131189d09f6065810f184a00d401980690d62023c657827d0b6e31c4845855d19021c5442e8c4f0086200c6118c85060a1edc63945b7811e043c61280cb006600d4358827d195e16dc3fa8f391eee15747d18fd50b9a023c6578517198a3464037c06f0d8e0c1403f45d98a2e33aa2e6c4e90a2e2cba2dbcc25006600d4358827d00d201e4000804303e223cc42e83e9a1160f8e31c86330c5a18dc0948f7884fb001c11188e111ce3ce47bb841509e201e4000804503c20b346368f630bb209f2166c3e311a901d61118cc118f21acc68286d70e0623844738f77082a0b34000807519ea07847b18c8e87c705ac1324171998231e43658ad706520a0c1e382f0821f032c657810f0e2a05c41f48015003a006c00c83e3011e32bc11082270aba17340798329198231c436485030a3e16dc44c8ccd141e3f3c84243e9995e217c1f4812b19410fa642f80b5011e32bc110822710c6012403c87f51e723ddc2ae80f311220c1403783e90b992246047804900f21fcc46d87f51eee3ce46578715016a08843168637044e03cc182832900de0fa45078cc10dea1b24281851f0e7622647ce85bc90c7023c6578221044e1574650813f01e6318418283290086330c03c883900dd217e657871510c6157442f4863806a00cc003808f060a036c4318f7700de3262431c863044a088c3fa889700f201ec09881e119461b6c28685c51e2a075c62781e318a1218e11382230092011c0218cd718c20d6c08f485f806a00cc01b80b5011e088411180f10256217c3fa807900020124023804503c233fc63d8cc319ae3244358830f1ec633da42fc08f195e3ddc42f8c7919821acc132873f075a1b1c683485f9e7232bc1f48c7b1f463444363873e87d31ac4047821900921b6c03c87f31f7e143447187950f2e1f620b8c08f195e08841138ce9009205c41f480790fea3ce47bb88630aba03cc01b803310be339c63a84f11f461664678903f18e5218e0478caf060a0ca40378cbc87d3088411383e882e301246578221044e04ac0b88015003a03b42b18ce682e304ac6578ca102561b6c60280b5011e08641108037006a217c6738cbd10c603c4182806f106e20f47df81710a1a13bc29886712275218e2ae8cae821f032c657810f0256218c6748cef0092328400a86db180a02d40478caf0432088401b803519ce32f42ae80f1060a01bc41b883d1f7e05c4286856b0ace44ea431c12b195e18e4319862d0c6e04c443188911ef232840038f1491231b6c0478caf044222442ae8feb01e2005401b8035060a33043598f7a91231b6c02480b5011e0864111801d21161ac447088df1e723efc277850d0a7a15ac2b38feb2276001c7f38c0290c7023c65782211a1e15746508c2901e2005401a8cff060a330c845889100dd043e065808f044a0884111810f118a218c68786d7118e422c35888e111ce3ce420a84f100f200042cc8041008a078464881d507fe33dc0f7904d18f5231e0478caf044a089c67f803700260f8c020914c90c702d40478caf0432088411380490db601e43fa87f3082a3ce47bb8fbf11ce14344638c0911d2238c68288630ac601bc18280f291c719c435888e309dd23a66048671016a086401b80351a0a332c358912b11c714c489b48c7811e32bc2b7908b1666173401b8035192d17362ae8221044e173409f80ec918b32bc1128227002a007400d886307c615bc8eb85cc87c718e411086330c5a18dc1138efd07c633fa431c221044e34141f18cca8b9b08841138c5f07c631521f4c01507d104a609f8f14821f032c23b847106be043c6748cef0ade04a462c43e9803a006c6738cbd07c7158c0d6c32901e504a6111813f0249043e09480cb1962011c0478caf0442089c8208b6f108a) (ReplayFast.packedGroup 6 0x34363ea8e349a170e443ae4d0987a60f54683c03904fd341628f85649a070e3c0094d018e6e09d41974cff9dd20e443544cfd9f3e12cc1d14cf99e121e7a67bc663047d2b5e56b83d899eb1d7c1ec4c978f1a325a679c17d002533c61af8ce706c533be29a85370605339626b8ce5047933b686d847899d700d48054ce980c2418a673c0610555339601980ee99c708f426b80331ff1338677984d491970de44654cdf84d20bb266ec479076e0cb266dc39108f133660d8824299af1a8434e8790996312646584cd598323e82669c2531da2017c0914cd19d961332667c0370a05333600881da8eaf1d5c3544ccb98de217a664c55d0b01331e02b85b6998b016c1524cc3815e0c0a660c0ff0cea092265ec60323cd32ee27a860f0b7d32c61978caf876e11e2651c681098e1f1a650c193047d326e3a486a899330dcc7974c978f121aa25ffc65f17fd32560609076992716342dc4c9185f6449a647c88509a132363079268991719cc1244c898e8e449a465c483243e232c489845b110a134a643c4bf08f132160d18210986b126c61a4c81836219cc1234c7f84e20bca63ec2fd10c531ee328927e98f313dc3694c77885a135263ac473066931ce03981f898e30d3c427887a98db126c26b4c6b85ee0cba633c4b3231931961639180981730246054c1f8dba307a631c221256531862418ef498bf19b49464c5d89164ae2064c0470191029601080a498b30b248bc474380121d0a448c66b1121200e357880298af130491e4c55810e49c2628c58b2501313e33992c284cf04bc1334c4d890e4722001c0170005312e160916c989312648f54c4780523c92622c0272051310e0a990be8fbf0134827421f843e1f7a0a5c21f029530162458c048fef123c3fb4c41805244aa61fc053230530f632492149877125c91c4c39804e3e8a3d0c48d0f4130de24f91a4986b197c8e04c338cae482a618c035220130be15e8edc985b12e448a48a58442229212ac22304a930a624a823a85071b2c14143478d9a0d1a612c03d21f13076332927c981b00f48064c0b8d0203d442f8ed70de21e42604c4b92531301e2628749052e3c32602c64f257d300e32790a1257d300632784d11de64afa5ffc4d7047a02a47ab4b6f8532015c1764b69832208fa5a4c48f0ca22084484822f23c63b6a599c64902d2123c1174b2f893a06343ba83d496330a4c8034ad38cf236ba564c47f06f213322ecc64f0bb1283e24f920692cf037491a494d81be49ba490c1a50d1d24063ea80f491e719ac322868891d73e2c12348e988de119419748e38842135246ac249230e04e2463c49b0475028e051801f16d1231633981a7048d22662fb8614912317cc7774863897a466242fc681098e1f0a312c5310c8e189242ec1bd097e103242dc47308ce09a419747f986be0d8c05491d68fef194411847e78a5e129a37fc663047918e639c8f4e8bb302fc11844a78cea1f0c3df84a70e8a3da412445cd84d20bca2dbc4c7049d169e23084a90a9a13322afc4a906d60bd426684630a9b0f7c1a54283806a0ca414144cb8a9a157c31d43f3803a1ac481986db0d62404400e88e111be3ce47df84f10bea1c121f8c3f308b20fc21f3c01b0d6640ca1f1c04721d90eb6365832704fd0df679c8f7721710d1e01d90d6866f00a435f84f0859b34c41588d2e835b367c6d082b51a6504a60d3808f83522a7203ac225044e01d2042c3e1066d01be0378c15010a31dc9678c77035a023c65786330c6e017402d808b0112015c02c85e7025211c423b835d0446250c48c8933129a069c6468c8b067e314214ec6bf00520a720d6c52703590a767d183ad1e4d0866373805311b63f8414741ad80de30520b8c0290d7e098a094c12b1942215a087c0631e2901be03785191946043c0378caf0252006c00e8221044e14841f38cc10aba06b2094c049021e01bc0478caf0442089c09481710a421574650813f01e604ac182832919f2308c2d34171825232bc03786c10e2a05c42ae873a82e301bc3748caf0e2a04a4024810f0d82023c23b847102e2086409580790fe6236c3a5833923060a747dc835c853b0d6c64d42198442089c076873901d505c6374827c825332bc03786c102521c5437486a9043200c4657806f025205c402f80610d821ba438a8049011e215c03c87f710b61fcc7df88db193a11dc235873d060a0cb43a5833906fa460c645903519c21edc8658ce305ce132c66941718dd21c5423b84711242432c37487151f7600c2094c049011e215c03c87f311b600c464e8caf00de1b040b881290dde019414e86970dbe311c8c086ff19f10a7602480790fe63efc286829d192a17242928d16853b15bc62885250b92318a0b8c04910ae01e43f98fbf11b600c4030805f02e2143414e9041191614942e48cd8853b00c4030805f0a0a149460e41718dbe1b9c66e41298a0a259c9709182821f32740038031006a00cc01b801500de023c23b8471021e0a74377817102520d8c15482e1059a01241a383e30b4e0c3c67c45a79d5a34121f1c007006200cc640856f189d0d1e67e856f18b90c3e06581ef0ff220f2166ccff18f6330c6308cf70d7e04c41874129800e04a4018417180de0a743778007006232bc360871502e23ee214ec2cd021e001c0188caf00de1b0414e800719ae33742d387e6859b))))) (q (q (q (ReplayFast.packedGroup 6 0x12e4780530789724c1624984e2a607106c5ca5301834e07da97bcec925ed4bfe07f8c4e82c3193c83b414b82c2052a849c4c121254bf625a843709bd4bee01a82e8a5f33e8c1a75151897e45428f0c29310c60d8423991e09dd7014c7758c3ea5ef21ec56452f3a5e6218a756c245034649ac58c87b71d594bd607b835ca5e711cc58c4cf399e6208a1d5c48f07554bc61c98b18a2970d548a552ef8066402a976c0f510be3acc63746d58d8e1b52975c29f06b94ba61c98478a5cf0bdc77d832f006a3b9e3628280910f1b1419843ab9042242477383ab1db521fe43f8886a4a305b492843b190ca0ec2972c6ef19cd21fe43f84cca5c7121c325816d045d4b8625484d09e0f123c328882112123c1a640c4b119013c1e3fb8f070f3d4b7e0da8398a5b3208411750fb807a43ea96bc82310ce0eba902c1b10ce60fbc9028246a5ab003418152d38d861dea967c4b709bd4b3678d83b2a597002c007809ea5930ccc1979113806a444a86bc03500660f42270c49d21ae13823b4c5d31c511d9682c8c048d331da434c8764a58f10fc61d52c588fe0c6a64dc74719350c7623f831ca06f110481b4d09893a34243da52c39f56404a960c3d500720f4a95fc58d0c754ae61b1835f00c23f9a959c49d0eea19743da528d8986138a940c501032a3d3293ec65b0aca18d42e05275a02600bc1e8527189223f8a936c2fd01aa3c12934c4a9099948f636286c307ad48e635386a30f2148b6301858b242f13d47a652158d8e1cf2905c27907ad481e93087c10cfa480637c8790a3c31edc8f051eb8cfa1f1a8f3d20507d5404e1e8916504fd0c7e809831ea3c7015c7f351e186a6103a8ebc58b0c06196c27a85b8839b07340e38012a39346348e0c06506b940de1c69036a34b12c46605199806600d41eb518d86c60d748c3c6f505553dfe32d8f7ea30b001c09150d7a1ae30728a5c0af2295460e879802b001a03aa838d07122f145b6332916d244146063308f4f0e5a39da792c1a31e493d96331849b1ec945ee2c9863aa2f311fc2694d278eea349a8b8c82f19e720740fb48a5986a126c110866321de22943a18cf318d945b607a87151ced45961e886cf07a9458624d818f07ae00d411b4c87871a321a88fc6730bea447a684c3d30d963422677ccef08f10e8e3a283a29e6b3cd418e4285850a103a82ec18920b9457621184cc83ab017c0ea515980ae027a772cee509a542be1c690aea2a319fc0e882569ea73d4c63d454d905a20c43fe88510a99453e25c8efea29b330c23c50eda1da350470a82c31c711d36374874ca277040409b50d78796496285fc38d0ee64a9c64b90be9de73bcc2684e838b0a23ae33988ea9ce7192c89d4e6da1e600ac86b4d5b8cca49641e587b4856f0adc7398e831ab50ade15b82c3059e39b28a2d0f721e6016c20b51418c96120489dc169045d44de02b805b06b9445e0e092169cef217c90080f49aab357c74382b51ced354624c83b7222d0ade6a882b71aa944ce0b4927aa25b126413990b8a25712643b987350f5d44a605f822ca247123c2ec5121891e3b9a88fc58511d53f362478fcca2370e342064cc780b2331a67ac48f19e9445e1908478a22b094c02f8ed0a20312640c780e3046d43e604f90f3005a08da1a4ce131b1a0d2471750f38056027a65ec7910f7232f26ffcfc50e9a1c3a69dd02d00b2027a159c2b305960afc6ff42b39a7a0acc69d50eda1da0b0415f8d46a1db386c16b8d3ca1cf1bac3c886a10e1d426e84d90e580b2076a86cc05b0555435e00680eca19700b41eb50bf8536103a67fc4c519fd42f62618ee8a173038c1964eef8bea3bba857c1d1082142a60d283ee9943197c65050a38952108c2684cf59dce3b6c0ad8cf49a3f1a042638d1ea1370e3c0a683d0a12f120c3ce50938f1e1f1a845d0a10455115622a84cca11306341eb4c75893231d41e8507f84d20cc264fc435193d33fe3a4874719fd41f607f9188a0e33044936485d897a088c0de885d08f20d442db506d9d021762835d0590bb141963ba83d8a0bb09bc1eb505b898a1d241af90518df2328a827c391209b1cbc39a86a8a0971dd465d50378526217281ac4810bb140ce3a28783194540a631485e69e2b131c3408f14a023015c02f820ea01b081c12950079d923fee2568cc09fd7070c28885ea9fc318a431a85649fb706341c78f8a9fa73c243fb4fcd9212208432887f70f3e02d4390910a9f7718f47714fb985f611e27dbc1bb215d33de0748cf69f47131c7cdc0f720f93e061b98f809f1706d48ff446190d2213c143842108c13e060928d8c9efb12cc1244f7b844a0e3c7744f798ca2123c7a9822e9a27047468948798faa217a326d21f10f219327b2c18f25113d8e3048212991703f42598c8a9ea73c2476d4f35909a2092792c0f70b6d3c5677e923488c34784230834a9dfb3b440548cd2855301941544ef58d023b5a76eced1015e334a3bcc77907a93b560be818f00253ab6239835e9d033bcc2694daf9d96134a6d0c4ad1a6303fc33a8c9509a534be1eb8c250b7d349e24d8ffa992b3b2c124464d8c9a1c9c64a4a87895612b45434d25839e094a691c715065d348629b8cd29a3f3d94030907c9a371a748384d198e6e31e268bc28708423a0268ac47308d20f4a689c11b00253446138809d05e5343e129815503b5) (ReplayFast.packedGroup 6 0x4f960d284b125054f8e3e987b0a7c3448482c8246a7bf313482c88c4a3b30e3421a91d8a1a7124c86953dd89861a0484893db84a606d468953d98c8a24c29ebc41b099d4f5626287c0a24f1cb489353d38e661dc43da4f69821a3da29e8c7cf1f4922c661e876311614f3e243822ea253193c894504b831a412a646c65f19190f9e16783e68e8708843a14cd989623362978c43b25e14176220905c9f1705ec7c54c8985fe32221c0c6c307014ac624392b088ef11dc037872108d60cca053c053014d157e429855ea02b017c80a5139805244e28fdc49f23f5241602f89049807122c601427d8d4a09f29e2c48127894c461129310a79b27142fb8b3ca79712343ce53c9891608c29e3c1b702b14f167798230a21305e488453c381fa4de29e0c4ad11893df603290049d8f20843fb80b509320ccc2398b489ac32d243fb84731d8d1dbe1c8876f0eb934a607e8f7c81d7003400380ea999f4e3c345471f8cde4a3a096c12d1a5234b40998d608ac7158c667430186021c7a9dfc4811f2d4ef6245822ea77712743da53b995a20de44a953b79ad638b42a08e24a76b061410b53b38022002c07753b187223fa29d7c6650f694eb6057847899e311cc1c68cf0a757002c1c781812025328624d8ca09fb3163c7ec53a99a7e38ac1618e12a72f0e449cb4c878446321a600c48b18014e9e76a84d687070d041c15399890208c25b0c6410c7e2d829bed29513fd29b69be8a6d06f64e62536ca6d126546668cc8ff8a213164c88449858c8218fc4c2511b838a446a1c1c6e10705356e24e8d5a9787190c31f8bc2a74b3b2c8bc53a3890211fc51249e193c2277c2fb8bbc93c317e42f989e094ab1914320863f14a94e8655885f3156d4e7e245837518054e7624e92a70f694cae24d8d031daa0f52555d39125b524e6220818d2655249e49a8927180a24e24fec0bf13f903ce86b80f294fb29f455c872715553f661c78fd8a7371b2c2995109871e442252cc6430c8a190452c5399926a0dd49be53978ede3fa252fc6430c8a18fc52f539597762cac6028a50a38b12648e24ccf8d92333a54ecaa7153a29d298ac4c10f124c529c9c189007d34a6098812f1a514e46240847f0906289a9c7cf59048d4a0e3379283048d280606080bd140132562568c94995f325c3e343c3878632ba863c38d218d4e3666b8f1ca7172c844ba9295147d4e262ed8252a70f4dac4f985f313dd4e16239846907b14dde9bb8bc69c3b06fc30485e69613017c030911a94db0de453649438c8619045f1436992860da256acec91f412b1624d82211587340c23c434386860cfc70e49598d0643a21b4cac312b20da45624ac396122b541bb896492872b0c4a14ee589063b9484b5383935a17e455846ff81be1bfa9c0c66f095a4dfe3458f5904914df65378a7906ee24da54ec42115390fb625483eca6f727942fc8bc0a6f312cc394494789563cbc8bc8a8286d30da41b6894697b3190c320863f17b14dde2f98bc0a50b19bc2569284a6eb378c6a281e31b694dce216842312891de61ea875122ca1de29b5c5f712ab17e45f34943a6d625541ba894295870de41b9837b15854dc63358f94a6df11fc2418962a6db17dc5e34ccd801a333293cc727091a49e29b5c36b06de25024acc37106d225629b4c65f186d4d9e971905919014d960078007033d0d16259821d06894d8e11181d504ad4d86199803923ed4d7e32e8f9d0f614d760b692d725c50d16764886910e2090c1a283eaa6b7407c8ce8236a6b311e41fa835ca6af061c11f53558cca068299bc4b1266d4d4e3a487908d9f1b3c3bd4c518cbe3142187c01d061d20e603d883904c54d4632f823c83ab101c23c411f823e07528bec011072645f285cc26b217145b6251916ca69f038c0c18236a68f100c2244407880e4d1a43fc4a910fd04b66b58d3f025a36328c2c00923094d361018252a59700240038120a1cb4b2c872534b805e027a6e5c67d0f89047e008800f023d1d5e3ab863a8753344c63743a787520e9c6e553498cfa4982902c4b1083a0e1c902534782a63fda9a2c44104de024c1745343870e12c490242398cc6060c11c52f1836e4bc29a0c43909c9349633f8d2499ef127c67b533f8ebe1eb25b4c65f093e038c5b450398cfe40e2912d1ab244a1eba99ec0b51e2535b66b6901f1c054b361c392cca67711f41d9423981ca08e299cc4830f3d0cee19d83ea9a4318c46905337905e21b4854533585ea12143fe50a9870e107c85442ef810e0bba1d2c41f07650d2e24a92fc8637212c3fe83a506350a1641688310ffa21441c2828506954cce24a90ce8c73128431c53318eaa326a98cc26b263141ae8358cc0a65f106c668532d83623772995c60f0d194ca6250847890ff106c43f53278cb613d42b25325865a1c54365873aa59b121c96692e2a6473be439c87b70f1632447ce53218e5e1cd464b4e779cee1eca98fc011001e048a982c4bb260939de3978e768a9f196c31d854f0b8146ee25791ba9e373c6c626531d890e059c96b8c4ca6371e3c81d531981ce0cb2928c48725c63c6c92853178eb6164c1cc5303a5921eba5d9cbcd26062eca98ac395081d4c4e14984bd1e194c461cb8478a61f004400580eca0db12048364f09a5c63c2461e530d88523bcc626530b8756323a966c16d25994c2601580ec9e03)) (q (ReplayFast.packedGroup 6 0x3b4488a8bfea99f19ac9c7532b8022003c99554cd8f161e1c35454cb8bee23ca616d3fb296a30b279ac0bd1e6a4a7aa19c18d28654a26251866503224a22815c2f720553d4617b8f5120570d7477d902b0659532633c87d109761f0aa63c721256527062de89c10b71095633d8254a98b3b2434754c3816a209aa60c67d0f7d52fe33d89151da6094aa5ec5271a9d45c68b88246a9773b247cf523b8cf2195c3e18f910f89447e32c923a8b57192c0b685aa9857069c88f429180360ad40238c2b052152e6190832708f13f7e37587590d513f2e37387051f963f7aa5bc0950112004a820c2bb208152d605480331da552ce16b913ca9633b44a57c465047949fe1eb8c2524f933861bc8ce124fd43c632b867b0946135c8c892af122a094c0548ed29f231bc47c84edf889e388a012c0250e063b7c470816b21e10fa602183e8a71f18fc34440a3a242028c3fb52678cde4e3c3435111827e3fe2366d0c70f21158e01b85630a061b343da48478e2e02b429d47018dba011c35982cb0036211c148870100f6107c888916e8e031acc38048478dba1acc1658846a2cf00e487f4c6998d2459a472c4ef24ce13c2458c64911610a96472841105490df60a681fd005a0df289cc033227152b620d92e0a9572e6458d87271715436637782e321b130860238c20a9534cd443e54a78682529600b903ca5a31adc014831325a105460a8815508ca135a38fc4810c8a1c7c11854a38b1618042dc52eb82d208b241ac333065e02a441a50d7897a0bdc1c683591ef6089c23b90d700262c2497551eb897647aa9d4c47308d20f4275ec0d91d7928464dc8ae908522bca4d8ca11136140ae36588f080eb01d401842ad803a0ab403c4e1b801640aa6a3d315193534f69d48d3d1a8e0aec70d4d3d85aa0af469e54a1884e0dd426a549f86ea2c02a4ec37b09a9526e1bc917887170e2c438529d82324a72a4cc4ad18bd525e3c18890a187430c467549588fa10a4268549389064072a48c67f283d523e33c87bea91b3eb4309430f85960c3aa45c4c10f89522633e85e4868703dc1a154878f924c12a42c68128f551de25a9476a90710c47c15481896e3c321a4c49324910d0e1a18348a8ff0374196547d834a333aa3dc7cf1f1951e63e78faca8ef10c48925475988611e2a39c4bb0f81150635b8540a12b425477750cf8922433aa38c49121c551bea1892b09e03124c780541f8232507aa36c443109151ae25584d29f9f1f3c31c428da2de3f3c146546982b602d4116546789160c541184f3f89761f3c79f546582324242a23c645288d518e0d38de8a8c3185c475545f8c8a12049ff545d8c86120c9ff545b871a404aa2cc8a111a5515e2fb9445278151563e59096a8a721dc95454519f261342a27c4a10f6551363a28574a89751147cf54498c8a2372a23c68711564ac2a22cf590d0d4f7e260868104a6217c20184e49ed312cc9ef48b39f3e14c47b445aba5c622cc2d54f0f9e1e244c22c8c8ea8870bd467ec10d19f9510606f8ca0a87f198c06f823ea87b128c11f50e38862438a92ac4c7253139d633192549ce312741ea4d539cea39c415d8d52a877131c6694e1d8cfe3872a1cc09b042d50de42d8c48a86b120c851543384d20f5aa18c8ab0c2938568ed88a9103d0ace1598e14a85f233c4848c3ca85b068c347540589765012a15c6770bcd50a633e85e6a2c712e48b14fc7896e3f1aa13c67b0cb21a52a03c6b9280d50961898170a847189c26b51e189824782a10c67d0c7513ce01484f2999f19bc2588cce8e131c24402541f89863b4288dc4352235167e2cf8860969312441c684311691507624884e2a1631d7c0ad8f789fa73f4c60d48fd8d6223f483048b98d6222e241cc6b910710fee1fd90b095c7050c8794a158e2a1c641b146a38d3a1a8c39f4a1182d6059c50a49b195c628440b489b0a837011400d81e9059601eaa0cc495237d505e33d8694a82b38a46a281311b2547663ba91d891db1adc4764de1a82a37842e58e50a82b17242e38de69b6350546d885a11b7150562d285a31c8d0b1635c82c4a7c7195c9f142c586260b14131511d8b8a04ac80a4b0b80b22c2a7e8c2c3008e3f4247ec8fd1fbd40f615d8133008e44747ef4f17a07a3c5c7d748ed804623b2a08c1ed0b8522e647088df11ce3ce47df84150db6007483094110e0a13bc2c286710a62191c45c5413809200640f7807aa25f00e48975411808a07a48a451438072450aa07c6b120c117562ea8f32a81b053410081daa107420c830540b8dba011c46f88e711b63efc20a8fff0a1a06a48a4540996822dcc1b58bcea7c7125c9f154078626098a026c04d057a0cfc7e85405833249040cf4987932e1c9c4c35403892a08daa00c95f129e0dd44bf4fd18dba3f421a2c4ad08fa0e1c266834510f54ffe256866f1f2d32be25e8caea7fb03fc9c0490390fa220c41089091146240c76d53fb8cf612e412953f9834a3e8420f9170a7ef007435b84f089e71afc279483986260b1c41c51138792444a9fac4991dd23ee43a55087802e0aec8434c21803630827efc047057601e2799c6e71fbd15062a080231e6538567018e15056a35029f9ce811d614fc624a9350a7df18d431585b8a7db2cd43938bd4a7d7279c4e180c713413f0e32d85b889e73f0c27953e991561a1a9f3c4b91a49) (q (ReplayFast.packedGroup 6 0x85447a819880071ffc36e82c30006005c3fa87f31eee3efc02784f50a3e14542ab85551cba39446ba8e6500a23ec46f391431c1d013e00b841511ce0b0c3ff83471cd61abc8b74017802e0f8a026c14d007613d42ab855311ea3eaa00bce33210e35d42ab87ff00060f1c1418e650d5a38cc0268d99296a379c60f88df1f7e1b748ab85b31cba014437340039c6638f416b86fd00da1ffc0018d75002e387c17886dd0e02421c707841522b601c200bc0170a2a39440248c591c1e080403083291b31000e3ff804f0a2a000a027c6fd00da38f470f82f10e02383c8ad8e6b0d5e013c02682f39bce52d46cc40039c7a0b5c001820100c21d52001ce511c7a000c73482d70dfa01b417985b10eab36640988c210a3e3972100ce3305aa145472880490db61ffc65a86d1188238f40018e69040235d400b813310b201e4732841511e2239c84e8e6b068e3d143aa875309961ef4a5c42019ca21b6c1008de70a3e39742ab94110b32455a100c2d50ffe00ec0a694b5002636640988c211cba16cc10089eb22ad308672886db0ffe07d40008557082a0d1c038c8e7213a39aa001c2d50db61ffc28f8e5d03ea01c446f88e71f7e1054028856f0006379c6108d9898830b648974c21a96a35d2596c2d51c650f8e1f18e0e93d71d0c7d5495b87c6387a3ffce330a461ffa420c4e71c79092e091824b27591ffe3ff8d4c86ff0d6c1bf47ff8a42398416a91030a42398416a8dbb0a2a147c7288e5d009242623efc5231a990ca6373813100da1b4407b88590ade3994734895b0e2a147c2aa83290e760514619858087c738cc00dc3e31a9a006c359c51b1ca10f8e35987df1c921afc023801b1ca21b7496883e311ae399419c89eb1cd11f7e00d86e78a2a3942359c6b31cc10f8e15886dd07c6236c88c46b38036029e28c8e508037029c00d82638a52353200dc0a70dce014c00d82631aea0084099903d0d72308419c8e65143e39a2131c01b014e0ac42908e490d7e1acc3f9883711120fa4a0382631882366473283050a7a42b2359c6e700a6236c14787df0672366409f80a9024a419c02f9048814f39843738b2d1cc235d435986e700a60ac46598cb720ea353400d911911b61ffc1f18d99067204fc054812300be379c42080a700f5446635988df0e0541d635982b120ea3f5e46d9119185e3662610cc211fae2c2a856d111027e1d0495780f0a1571b6c85590ad11be36ec7df802d00a2379aa8ec1f103d636eca5a8de6815b02b42a58f488ac3088433e858b0ac231429d7c4a3275d52be128824f0c4e52ba841c01d2105528e005800703b52cb61648b2ca90708949088476a5d34ac445594ca9ea312f417b835d053e12847a89211044a4ba27a8c4a1097a0bdc23b8f851ea1435e24c90d6a63712047ca50418cfa4102042c48110f621f476488210d1e079c117404f809e0212838c36b20e111862578460a3f7259c8fd4ecf8c0a3b3a975c64b25d542f611190bca10f011c8435041838a4c6a632c70d18c9319e3378c669617011c820402d805a2c2a9e9c493259d4cae005932aa74f12d4a4153598ca6528a8ecc49d23b1450e0ff9142a64719849e948478d8640222a8c551108d32463988c90814f0ac4053431b890a0c6a2a6c4af0a99451601591449a1f4454687455f9106157a2d3c4bd26b1114e22985a6a2fb08948be42c1a64618e2042c2c10109481e2629206a0e312ac838446186de1182688c49b274d33c62368cf090ff11f443f4c6588823442010c02118c942a625890a89cef128473b551b8cfa178489394ccaa3319f4a6687c2aa2f19f4a8ac497097651ee3e794d528f5544e8ad8330aa23061c67b550f895a526aa68c6431609411e82394d1212154362c785baaa170db46b85451a8a21a2291dc7cd2475474e250873923a53f4e05f8fd2991f1064647547f893e51fa997c4ad265e3202a84c41b070e4cea9f9c48127e5541e1b98d70aa0b0db40809448a313121c2ec4d719aae03f48c44d6b840e11326b4c4810c9e08ba4c3c48f0f96108426845ab8b0a16aa18ac433130d0c461888d71062a35ac6b455038cde3e82a2ac64328a954061b584cc9de712047799140a9ff19bc32284d1287b220c451868aa43348640374e858bf24e3a6bfc4c506b935ee33686869abb1994a1e4d578cde34a26a9cd7f1a560ad46bd44cf9aa6133c74282b51ab9133e16382b11aad116e4878913109a221418e845b099d53f60398d36a5ef4bdc660530d9cba173c6f14e0b890e4c326b5c3131ad50a3636e828c992b325426a4311862a382c1888e2c862b0c5c18a8e00a687106c9a154fb992e205aa60c78b29814b3620d92cca9f312f417b83630442127c23c8393072a40aca7bc0d301c6004aa7ac09304d60ba2767c7751d9d261e1498f8292bf261c4af54f38c8a53c63218a68a9df0d8c478835c827304e4406868a81db003400380eca9db12e49214c199832091aa6ec00d000e5372a75c7930c9220426d7c4ad06e636bc69454e98986245270ace150bb1449e17f9126a9cf12aca328b50a0fb41f466054e58c824ffaa71c1a70bee4a0aa70c4c30232093aa1dc681287552fe26194bea9bf3b2c7cf54dd8cf63edc08a8250a9b71b0c78e54d9901a04e2a6bc5f70d1153567c887c2a9a71d147c754d182223b4a616c4950cb2464461684d697ff) (ReplayFast.packedGroup 6 0x1bfa08fd4df1e5d041e23e932e8197109c9cf40c98952029e3368f96814b1f2ca2e40a18cde36ba03dc6431d6901c632191d51879014624c90c6804309b4635401b984a00e42df4017854e42943df400384e6340a000ce3300a2387c010801b1a9a000c724801d00e2239c20a83e91b32018400b8e6111c23ce4402853d1eee32d400088ed284a35d470780a9027e3f9c01a81230986344c7f680ef06a2127c23c8153029e01dea118252800339940288e1f0042006c6a680031c92007403888e7082a0fa46cc8061002e39844708f39100a14f4a0788df1f7e1ac46598cb706fe39a436b80771ca2145c72e9055188a39ac6dd86c7000204ac09985811aea02a47f38033297e048a000c07111c23ce40018e49002e39843588c451b76008400d8d4d003a239c20a83e91b323ddc0288e1f000252cca8e8e3d1aea31048018e0e80ef191c00e80490e0a01e42b585670b0a04cc89a40718042005c3838e6080a3000c7248021002e3984358916f003635340018e49002e39840288e510a2e3974023802111be239c46d8415185e45248438d992a3a35d2028c01b1a9a011c00b8e610dba000c724801d004232cc65b850507e614b402888df11ce502c45c88db1f7e10546f38e3d185e1c1403c8207223a3662028c0171cc2008436e80031f5e392200dc021002e39840018e491c6601c470f801b1c1e146c7288051210a312c4208e6a80a3146c72880171cc201c470f86dd1c6600840018e4911be01447eb80231ae901c600b8e6100e21b6c359407180e200840018e49002e3984358870300a3000c72480171cc21ac44708f3909e2166446f8fbf0042149c28d8e5d1ca23c5c62280511cd636ec6f381fd06fa053479e8e0e80e3008400b8e610006392401180291aea383c16d85270a36050c72e90ab1ca1008603880211a9901c600b8b2d1cc1008600b8e6100e201dc73280211c3e016c03d8e69055e005c7308cb50d9600bc9cd8e33050243f41d6832105a61bec71e8e511aa20fec2b78cc506ae3662010c0170042398203dce33055e005c7308cb505aa0af416482d31a9a387c7078e3d005e0eb416f4077855e005c73080031c9238cc16a82bd05920b4c6a68e1f1c1e38f403b8d7504ce15046cc85b11cd101de2738e6b00b632d461882df1cd21acc00b8e610dae000c724852715c639740f082030b42170c6f340719c1e0b24719404d8726492a010c2bd1c65005e131804d1c7a005c70f80710042383c36282e71c662c2c7e28e6880e3005c70f83e3108a10544218f39002e387c0268e3d0006392489882e71b7630e473591131aea421c719404d802e387c02380031c9200746598cb7057e0084707804d1086211479c84151136032403d8e5d03c207bc0f48dbb1bce053428e85b51ca239ac79986bb0ce213bc83085310c8e167484a404d802e387c15f80470006392400e804d1112224c7df87fb019201ec03c8e5d03c207a409580711bce14747288f330b8a4052026c0a70042383c00b8e1f057e011c0018e49003a32d445d8c3f1ffe379c19c83dd009a22743fd80c9282601ec03c8e5d1b7607840958039029a16d473586bb20c216640ce83bd079a013c038cd99026238ca027c05f0496047a026c0171c3e0afc7ff83df187e0ce445d80211c1e3ccc0268e65143e39a45858e32809b19c402380031c9200746598cb70d6e4fdc27785850c8e14c402688730fea1fa406485d0809b14c43388de7000639246598cb70b0a13ac32388730fd217446228dbb009a00e43ed80a1020e3b4c6cc404d8b0e087c312402192b6005e0268dbb0006392400b82dd1c1e1afc1718d4d05c238f471982af0a32394402480211aea01c43fa8f77009d01c60018e49003a0fa4a0d82f2809f000c724801705ba383c35f8e3305c6353428c8e51009200846ba801d05c238f415782c502e23994182855d20f242b4734856f1b3101360018e49002e0b8c6a682e11c7a0b7470782af00e220f420a9413014d005e719804d1c1e14a46a680031c92005c6dd82c70a323944024830f053a013c71e404d809a14a46a68cb51c6604cc0988d751b3200d403090fe80e30b2c065404d809a14a46a680031c92005c6dd80270a32394402480770fea3ce461c8e6b0d861bb2027c3811cd501362948d4d002e36ec0f781e31c7a049c6f34017809a1bbc0018e490a52353429285191cba39446f08049024e38f400b91751f0e39aa026c04d04c6000c72481271bce013c44788bf0a4a0e0472e8e6b03d616842fe404f8006392429283811cba4154735404d814e14a46a680491c7a000c7248cb5002e013403085b122ce38cc7348e0f0dbe1afc2868021112e35d479c8f77027e44e2026cd990a52353471e85251cba07d402480031c9200746598cb70ad215b4719813105a244f48ba87f50fe639ac79c8f771f7e456c3828e0f0d2e20e419b880f0b362392001c0030fbd005e1688e328007000c2908e6080071ffc0018e1f0a2a394436d8017068e39ac28f8e5d009a383c16783e7210a07d40f588df1c7a379c7df806507fe320c3d4404d8ffe005c28f8e5d0006387c28a8e510db61b441008c4122ae019471e85992822379a00bc7ff0a3e155c2aa8e5d1aea399400b8e0f059e02940f081eb009a379a00bc5530aae147c27b84f50006387c03687ff00760804620800f00ca)))) (q (q (ReplayFast.packedGroup 6 0x411c4c64417871a105a398c7370e621aa2801d0030025411e2fc8924931f190c31f898ea07b536430a50398a4e147c01f438189860e021abc16b06ad203630a880d0275405627f8fc2a0073f947824fff8a1e1aa27f4c62b01653f5e17b8fd68ebb16443ae4fd7893e42e27c5c2f71f15238e1bd88e29f173bc47eb912d1f153f5e2208269010e49ca7e2c47d29593cee0e18f3a9f7f1cd43bf405d8386179c02e820e9f630e4c9944faf8c7e19045eb4f8b81a6004a7bbc46f222a3f927abc67f09863b4412981c91a253d163048fea854f0a9c85291ea9e7b4b9c3a690c89e7706e40094f33837205dc1084f278c123c9a798cfe508f13c9e00994b724c93c5e33680709e1f14442f34f0d865a0cc436091a08fdf19bc3f78d5693e727cc9588b929d774ea48f683d69d5b09a477883310f463452744c00f000e0672743cc9b25713a063c18b0a9ce315242c0495592aa27c25f8d38717e13256214816721151efe07f8c9488a7130c878434f89560694229824310623b243c1885110f60d3c3df4e6b8e8a53ea34dd38715c50b7624082dc84bf22ac75a425d84ba097c34d4e6982d607da732c073085607e2730d3870c263a6a72ec1251b2d0eae24183ab25b510162028759240101de0da817700ed39466fc93dc9c9348e46374e3d890e08c2719c05903bd387e8d48b3a9c270bdc2498f21065a1b2c89790fb0b7d383e0768fe69bf7467c9644be797ce2e4a6fcc49f269d37de353839897cf1d8c5f34de7a45e18ea6f0ceb51eb246926b0c8211ac120ae4158f9e9b7734a46ced059253d1b1615990ed0d8a37fa353c6a50d4e36663a58ca29aeb060c07194029abf114c121878310623b24a47885110f60d3e3a2834e88a712b421181a5048620c44178ec910a221b443d84529aa312643664d4d84d23b022b3c6590acd342e27d85be99bf127c5f44cd58e4241da662c67501fe385265bc1a502d24f8265acebb0fed16e629085b898e3344c93644558b9a337c2198d1e869f11541a74ac986e612ac17a8c71159132ce7bd835903b5320e3be8e5a97232cf48d48bdc8d9b336c3664b7b96f62e4262cc42319a9028624180a098971c7ca2f812f270131069c386131c512dee9588a62948b29146268b7a987f0a4c8f080f71d5930e61438e88986306949334c2f81fa12cc039837111a9302e2638223092e52143e78c0b229641a442f4c21813a4af260fc4c327b653a25f4c6592322135c0198915897e0b8c0548914972b12d421b8848867720b441787fd10da0cea596c4a124752c2e99b8fa095c7184c72f4ad78f9e45b250fc643243e3cc434549eb895a0dac4add3a51f3d23d613d91ab003523b6328881f120e519c60d48e78b1a4b4a289c6f70a25239629a85370eab53343aa45a58b4a3b6a470c8cd0d15237e33e858b0cba1eb43d9877108ca11aca8c92b50f89236e04c821287c7183c1f1483f8cba3e743d645138a2620fc45fc0630b6d22ee218927091734cfc96648b18cba1ec43d684670e661cb464b94fb1fd2326a44ec4970f9e1ec244dc481036219cc60c48978b22342a449c7170f65102625584088e0712e433f870322c521ce21484ad25ed095e33f81cf04ad2116375880f0e1d210606a80e5002520e63db8f90901f1b0c36093ae8fff1f2c24186431e1e51523fdc4c7208d1ace11d926f08ce119406c80cd0d650c8673a80df0cc608e40bb83208fe7061488492351d7a070c040820e8fd319fc2c5865f04420944a58908f039d1f7e79594b51edd1ef624f91de8dfb197c2c586fc8f57061c6ae4755839e1c1e30190388e0752d412947018cca162c3ba81930dfb180c2de46e78cda230a370c4c70f1e42ba36ecefd1e551b5e2c981c902fa3cea368c1b703823af2359cf8b0d2e3edc12746af8d2e52ba190c23d08ca1a5c12794b103760c847db4697822a41ea323c4c31a26093a312c115252d18763e4933288a7114c1f7456d8ada42422fec6430f961a222e5c65d2a29170e34082d68b6b106442445b39eae414a190c631064115b608a856c8b43125425c8bfe868f128c33285631aba00ec1a385030d924eba2ced0491e264964a5a90908b37195c3e986948b0f1f3492b456d82223d5c73a456b9eaa004c28085ba8ad31dd477c4567893e209c06984d701c652fa2aac481085242846264553898a48ea2a0c4231de514760d4887e8a1b196424f8827296a135a278c1d10f1e40e2277c35b082d13ae1c6843518ad139e3058694882b120c96d440986e641b21f9c09b041d0fa63c785ea87c7026c10943df8fa21a521e6c4c124750ef62488fdc875b040407f8a888703344c12b437fa5661dd456b437d871a39c21b3c8ab23110d5e2fc8c3d1162244430e88a31d090cde24f80dd1df50ca6194841f08462e22194c9d708362792190cebd218202ca187c1771d790bce5ca8be90ec62fea171c67b039a094a16fcabd01fe2652125c02904950b76740823081431f2c05041518442054431d42db966617e4a1842d78976125c330947a857f357c15f8e86859b172c2e38df68597004c0cb819d01a64d42162c38724350b0e2368366856b13147864283a3ca496c351922084cf37dc6fd85c71bf1098e09e90f284970cdc35f8f26843f10243d8420188ce1eac3ae41fd8dc2529a0face13056a34fa0f4c2cd05760b1c6ce41538936) (ReplayFast.packedGroup 6 0x164c33e87cf0bca1df468c859e845b1f2411687cf14bd08b6a0a812d270602d433787ef0d1623344678ec9104222b4118822d08a2121c12381e7139100d67908035065d419e4d085f914b50af672a8e19057a38a27ffc47908e23fdc2f44feb98361e7c2448a389f7f12e433f822304a64f9c05885d29ee30bdc24991f91e413b8655f8c1b140d07760ee8d351a8207cc6a24ecf942e26dc57c82db1605387627e8d009b231a7486a4d598c6e11c250ac4b705ee124c79086cb142a1cea68ac2251ee134068d1833099ab09a468a8ef0948319bca228d5685730ae46ac47e7865a44bc365c3330d960cb2238d31708f10f3e00994f701650e961c3816707490ea62568373079d013e0278994834314c408684a6809f013c3e481a105bf18e4160cbcf0f962ff20d0cbcf0342162c02787c90f962ff433e865d11be39dc3978735157a5464a668471098a18ec1d687e683432f3c02787c90f962fac5ef8bfd0a6218fc7d28bb50952068489582c114ce12048358abd044603d467f83a885832ff4895867d0582488416f8abd0e5e533425341a19f4a2ed4250867d0a622fac5cb8fbf0342299c81a80bf259a20943af85a5914233543d741a1844245b43328c1d05be2af431d92a10342129a1e7ccd11aad0b068b68bfc809f013c16085a51f5a0f3c87e45a58b4a013c16090fd197219f468092608b4b29044c0804f148242646c890fd0c72169489c8e5e8b4b297c75a88cf104224245e08a5117a6169489043a981ea42441d491851fda0bec38a8ee09b2b043487f4d91824a2a146cd4a558cfe06fc1c0404f809e0b0434187d51c3a1602027ca4113021a0c3ea82c1009e29546c7c65d1d9d2956341804f24aa1f541608a551df21dcc2cf91090c123fac092906694ab013c92a8a4121322954852404f8d060b040278d2d8c063ffa027c6830faa290416085c526f643f429e87391df21dcc0278125150a167c6c980010dc7149c28b851f0a4a34b46c88d8f1b2a01243718709803a1c22542c0ff02022a12680ccff05ee12646804eed89323bb28afc67d0e5e1cd467f94cd0bc144f60e981cb200544e689c885ea0cf400c13980e709f202549c9404f8cfa4a8c0279090a05b419c94385eb0bd244b4288850f20061cc407384f91fc13eae8168faa9fff162c3ea8775256619f43978735299a179444b8ffe948329044ca459f8f6e167a89ac77720290f3e29e858b0b320b041cd83050d061f548eb84f51c9613cc3019217079e38421d4d09110be03d498f918507512b6e1b9837b15b53fce04e92ba94833fcc5208c4b8c8a312c55e5027a2ce220a7f9ca410c8a3ad44678821273202d47f982c105ee088c24c909100fa047408d800380060cb27f9ca410902191475a88d9110a4a8c813404f898e088c24c9049222a3fcc0275129839e412288ec4990faa217c07a878b22393fce1df8ff2a04f42ac26984a909562d4a70ecef90ee61db42784a41a132299a456ca311aae2822449c6612739167e64894cc8ae719b4298857285832654456859f058242644498645090e3ad44678821279e08c40ad922d227922b62cf82c11126191475a88cf104245d2449d099058229422cfc2c117111516322821b0cda176405f85312252115c2cf85448aef0dcca3542c1a1320b045338645189615dc4498eb5119e208481a8eb102b648b455648938c8a312c75a88cf10424b8c55845778c8a312c54a44f19936546a160c2c10c8a3ad446c8885119e208481a85770c063ac40ad922d171a3f142788ba88aef0b043228eb5119e208446c8885172e4b8c9588fc5234218243228eb511b222147e288cf10424b8c95891a1037e2334454866d0cfe424407b8baf0f1e424c2bb85ea8343224c0d042c1a3c2180c2c591df0cda19fc1119099212213c407b91350942197431d852f22be38748138505058215cc45687eb110a234c7e28eb50c8229028afd0910cfe162c111863b016213c4263904919a607244e0915f00f944d6341909923c2180c278858b23be19b48f687d5212203dc89a80f50aee38728f6c8ad0fd622144698fc500f629228f0d1df2132297431f8eb511b222147e292a31769477e84c8a3aa3ab475c858922ca3434a8c4ed45778e8a14142bb519f94ce45ee3228c4aa2eb4b8c5e0516f8c8a18fc52d516791463ad2529c6430c8a294a8adc6450c7e292a8abc0e720053efe25086290b221ec47df87b2a29319143208a56a27b2eec05f8a50a273176c8244035806a3fb289ad2a308920ca471f43ab919e236444283aa93532a3c55089a906ae2aa2898c4fb0a5944b6112917aa007400c06b8012a23b31bc82f911985f60cca03ec2f700f9444e4cc898d12e20d5c492510f8f0e3ed41cc8fb92999440e199833100723f927dac69d0d421a7c1cc8fb4a1ff19bc9bf50fd8d061602860c72f228e4eba85cccff0ff1427638d80b10a75421e7d2909d0653421c1948ba2a15f17e45b650a5954e19bc34588cd1d924292856cc6f0f8942ae1b98b72a14b355c5ae50878652421a850c7d5213b3e942248e3ea1331a0c84acebf0b01423e341908b8faa3e92843c9dd08522dfa842cb5316ee50d44e6507b976e108c4fc50758b62105a834cb8917a61d8c5e050678c52443a82ac971187a263237ec98d13321d8c4b843fda55a0ff437e46eb8d3a1bac281852ca08f)) (q (ReplayFast.packedGroup 6 0x300a19ac85f0f0e1e2c07a84c7044612840678e77209a1ebc116865d0e3a451c7dc83bf06691c5e87e86410cda1a2c46788210b3a28a438b8a31180a2c4238bca2913ea1904336868b11b222144678821179e12aca4a859d197a197438b92b3172d1c5e2c5822328421a8c38b853b0e961cfc0888ca3256e176c2db4a298c8219b434588cd11521fa446c8885119e20842ce8bcf13ea34ec69183291452120462692e1168d28a65158fc51451348e320866d0d16233c41086831a4628c48a08b6c9a772f3c2ce866d0c821a2c46c8885119a22a43f489f5119e208434184ab292a32f4691832914762dfc696c48125c1348e32e8d2d1ced32f65338c63a2822faa361c2230d061b0c0274b81919e20849ca40cf81b6033c89447e98cfe424c8a8874519791b5e24e87730f5d16ce0b48b808a7319fc2c5853918c6045409f85b28d8741240e4867f098e0944951849f0faa1b0a29cc65f0cfe1fa406c94b084a319fc36b853901b2033434b81cf04a114e633f86d7031e1abc0e786970a7132f607b854a831f126c0c7823699632d6c1b68b28995b2eec0608b2a99233e5c23f896098af0d041f84c318682152a38dc37906e62c422eec66d143d14e6768846f1fd252c2180c5390601143e33f850f0bba178c31d8ca30e361d2a387d23d0e1d216600c88588ab719f4849878f0ab511c623894208e0f07443c78706854f01bc1538476984f263c5a948579212215a15fc93d021a25a215cc2bf05a20ae260ac5f918612d4e491897727ca24ea56ec19b1b7127267148e190576351247ece191c520af4158874d22e6381a42bd1ef1ac11f9e7fb8f308e6f0e543a5401d803a23f2087c10f13291b8e377904c81d333dc07487e68b23488433285908d871f0c88787c48b23087c826454b8cda476a23ac4931962137a1cac2fb1a45043e0879305009d0d967d08b528503080c0ff803f1e7508b66378364821f013c116810f21fa0a0460482f709260e54a4080611fce1b2c2cf91ea872b08b4027810f21fa0a041ad9233181212dc17b84930cfa1edc96584751ee2035c79d83950c6e11c421c841288eb013c1168349021d0e5630485e885033f1c7fa84b709260a0421c829f18ae0e541c9915720550a0624984b71fea3f1c1fd86f505ee0a043988591231a3cdc0e1839687f70bdc98c83fa85033fd47e39233096e0bdc2498f21065e039c06b8f3b07f6463479b8281001e0e5c31b8fb487f70bdc785829519364c4480143978cfa1edc2f7432d9f8e0a7ca7c403585ee124c01a410f809e08b425b82f70f92124c33e87cf21fa043c3c790bb1d863afc21b8f3d065a18dc23a862d044a01bc64e8857195a451439080e7182a0cbc964819705aa43ec2e08ece865b013c116810f21fa19f484987491d8612dc24990bb086e3cf475f92a305ee1f247c285a707f6326c39886cb25923f9c8eb91371a7a3efc56e410fa1fa19f4027822d096e0bdc24990bb0d860cb41138637044a327442b92b901ce1edc0099137182a04c4629810f00be17ba196c493096e42ec36182f7072e32c41e18cdb0e6e3a1c1964397892601f425b90bb0d8619f417b847108963c2c98c859f23d6326c1cb86e30a9617bc28b85e88dc73f1c91890028d870bdc1118f572632039c66e844a8ab70d6c209454b80be3d7a1fac06f10ae0a9e3908c26845b013c1168c09024a18243e484930d0619f425d87cf0b023afc26e82a714be3ad446688cf1d9220841fa854b0a3642922a5c20f02b61b8a1fac1c30372080c80180e702590a9e304858b245a062c0bd81ff1e1e400a116c22d009e124c1538125263e4614111867f09723bf463c8f7719ba1372153c04f09260a9c25a84dd22c61a0c2c0822d0f9219f43e790930f1e45a44e4854b18260fd41ff86f50bde468c3a5454ba34240b40e9913d01ce04b4294934b1f790a9e02791630d06160475f822d0f92124c33e84bb0f9e0a9c26e844b139246843618d3b192247aca6687870f161cdc13a8fbd0a960cc428c855b01ce44b465e94db0332471269dc7b722d240b2361c67d0b023afc69d812d1a7a33243a6870f04ea1b0c8eb8fab2389468e31b8fb8a343149c2928d3ca2eb1e3c9d343e9838a0fa2897c77928ed152e2c08e710a960cc288cc37116e5435625890fea14b022404a85e70b26400a7dfc9b90bf22bea443c6c1110d3d7631486270bcd223682f888c9d771ce4a898ef89a3319f48494c7989723024951844b09b92b764dc8a1928de2ba24e4d4d115ba1fbc53a422d809e124c116924c915b4ea4778488da2321d2a371ca5f115a08bc890845119822b022acc2691d751366288806a87c30f842ea404d83960132116c22d0c0608b402786830a4e13642c08559024a04b4664867d0d0614f4292843d0dc61f3c3be90eb0b3e09b463c46e38b8a1edc00083ad0dc51566249867f22c6445412981c91dfa46147f28fbf0ab20cca3c0cd971c6204c46a5422da132013c26c843d08861a0c116858b0b02485c4468125230a19fc3c08252911b1a0c0278443045a162c2c09217086e458c446808b0a363d74a14488d8b16485c32d84f5025a152c073888d284108b61168125045a013c26c843d086e124c34182230cfe16046698efd05f202c423883330ab218ea116d099009e10f4221868322c61604116808b012e14a428d82e52006) (q (ReplayFast.packedGroup 6 0x3e840d2882f09be21b420c843d07e20a1c58045718cde2ed45858b968a1f19bc4594505892a0374a3f9361280510c63329516872f1c8436b401d803a2f7a128c8cf0cda1a2200ecd3b04a20e5c00e80c116ee0aa6320861e803b0e5c128801d021e34ec02782a912d50e5e128801d021e2c42128c04f1a760074128839724a62ff21cbc10f16810d964e285f9166d0946087825113320aa690f8a1f122219a433788a30c2a411c49e85a101210946087896084833ff411b40cf818227f2048c961006326648d48930803b013c0678d3b0062007424a8a8b097219fc12991630222073c06c940300724a8c68f809104a231e41768f0d0e820c4458841fd9c52351470c8e59027e07f46b740cf809e34ec018801d151212e433f825322c604440e780912546088c09586831a3e2734067866706ca42bc12040cf8c06033c5bb4241802a458c07b85c50c2a38a46a28e19119a3f2c4548572839310c4560401d9a76013c154801d092a090425c867f22c60444129825117fe212407b81cf0346072463c84190122036468f823d280618a48a18f6d05da149428c8f0d0bca1d043c193b70cda07a446688a910d2152c1a083f1176900760188d3b009e007455e89f50be217e45fe8beb019f12e433f825322c604440e7864109f6033c8b38910819f487c25c867f04a6072488a8b4114ce124c0678c1b1db61c843af91030b7d00761548031025634ec02785c50d0619f425d8abd0446458c0888d1f04a6073c00a8091003a199c28783651c5238646a28fcb1c990d962ed85d31e9247aa00ec091025616642c5860309f638a472f8e191a8a390c78787b7003a179428c8e5485534a8c120c0311579074e5a592b1145d00c64d786410cde1a2c4668ec9006227341b285f10c8219bc34588cd0cfa34643c7874511523b2410e85310ae214142f285eb0b06068c430845f048d00c64d78031039719041208eaf139500c602789af1a321d143c7867d0c8219bc34588cd11520874298854b0ae203dc28283970346074c0e5926708be43842c185e500623af4293814480631e3c68c804f1e1600c415443979f4a1e3c68c94770bd60e5c78586030c52164c24a823d1ede3a2475e49af8cde1904583868a86cb19bc1b24737935e10c690f8a8081e703cc65142a9897610c48ba91250dea0aa214dc777032a482a079c7450a9500c621e849109761cdc0e99175071a0a6c3a5871d218e089c0798030935f26bc54b946f14153cc669f8dad03c63772787ce291c320d0472c4f0b939628c4a378b4a84ef4844826833306620bec7f282770d513b3e55e8f9f16e53b1e33681e89d5f2a249f28b509d0f4e2472f4d619f46152a69dcf3f009d34b60f290c281d3127c07443cf9fca0f3a44dc4b111350dfe24e837e810b191404241e98c821a2a0d6c1e9035932c638d8cb0874b121c1d244b58be6533a1dec4b507790b8e25f82e29a470b045fc4cdd821e2fca131c05704c5218e17b8862862b12f418a43f582560fd265ed0bb05ee12dc23b849319b900963588024868b106c1a2455f88fe157a22dc47f08b530662568c189207123c48149878952261a63bc48b1e6926c60f089b098af19cca2b4c318c8a1a1a5d2c4a326a92d5625584ad15112d1e25494e69663190c2419450962f02cc0094b138c8a1204a28491b884634b21a7c49d254e1ec2027cb731236013c5e78b130f9627e456087c91f4a19f43e58be3176e41ec3378fa1105e21b441887eb034a04340d0834f0a961e0c62b4b138f922af44fa8b131f5a19bc7d2867d17be2ed45cb8b0b0f060682589cabd13ea3e9433e8faf162617e45eb8baf1f3e04340d08423034a20c4417834f0f061fac4368c3107e12c4e337944a960f52ec4664a8f89023ac40f292da94573e945da491b97be2dcc48d8a2b0c8204349c04a2b809e2af2514c2f905f614ea4f4cba5243e2c824e7c2751d81246e48d8b5c93771edc89594cc92372eec02786410cda246c345499b93fe3134547491b919a3b247cf8aa68e6f10cc1348f8305361cda3f4c4b31b29187e50f921f0e4e187c8d346c389560efc63b4335980a313458b404f979e013c3e5833517f9013e3f48b650fd20cd45e7804f0cda2f8c321848309563e5c1b58b30809f1fa419a8bcf009e27a4361866d14b2033c255868b119e236448488850e2e52545f08483267213443908419171a41fc7638a128fd328a45e783351236266c320866d0d16233446c88a9110a1fa44dd8a1f160d26ee5898b5508fe428a4cdc9bb0bba273a48dca29179e0cd44cd891b0c8219b465e868b090611fc81288cd11b20944454888512c61fa41b98eaf164d246e320866d0d16233446c88a9110a1fa41df89bf138e3f1464c89bd04a2246a514cbcf066a28a24cdca29168e266c320866d0d16233446788d91152208444287e9145630145898b07a86a2c1a4cdc9bb133646a44e74b47a7222d1c65ec4ab0c8219b43458f97119a23641b588a9110a1fa463bc4d108462c925a3c4ab272219043368f9714670dac4e24a298c8219b434588cd11521fa446c888514524212515ca33286a28aa514c6410cda1a2c46688a90fd22364442804f019e1a0c25589f5292a44745cd943516fd1c5e1b78c76877f12ac1b59178866b2f7c2ce8bcf0e2e1f2487e833516e63e9425589f52812299c5da8b410846) (ReplayFast.packedGroup 6 0x17dc34488cf1042172c5c440f38982124c848904909ba03dc20180f287ef26441fb87f1949a2e0c9b6946e87ef1a0411184c1260e124c3e790912092189426e8111038e0fdc1ff8403086e07349088fb919461d2c34e874d1a0200bc69e8afc8a170a6428587d98c8219ac2fb8689119e20843ebca09189a2a52285c6410cd617dc34488d1103a3b042858eda8ecf1d7c44e450b969a059c5a442999d8e233c41089f314c50a2e17e850482fb037424f9101046e18940be8fe5190d07967eb8d1310c5020e06e843304d23bc49d482f91daa020c14c920e80ab19ac2fb8689119e2424a2a879311b2221445188cd09563cbc26881ef03ca1d9c47c87d90fe21f5c231850b05160cf402a4f35986a3102787c42d29393c36239846907a925564aa8bb127ca2ad2734cfad15c5230e4618bd2970317dc5c086888b5334540ce453f835239a222bc5a908ae14fa785c77506f925ce49894471e0e25ca76dc5f726012e7e551947d173d12e625c80dd186e500c3138849222a1ea41294bd184d23354a3483d696532e1c59484991ea23c1c5e84e1fa38232ca334cbb11f423b243344a9197ea387c5304a05940a31345484b9182324724a7049cb919e24245fb921f167915c646789cb0ae1292651286e714d528765248a1f14392d265188a631d822822459c6411722532c4678821180a22cc9ca8b4916892e465c88bf69d8312cca7148ed90f623b48bc4c59895a3162696c07306ee40f2042c4810c8a19bc25680850d12514469692829d5f34540cb4e6980e610940fc401d97be007487e48df8cba4adc46f4d3b883e39a263cc4fd012e1c342964b698cda287c5fe42cba13a2da429d401d859619fca0f801c972b233c7634a778e8a3462165c2cb13e90fc61bc847f29c90b2e55e8b950f920fc4087801d0d0619f426293490f861d1c3a482cb1a462e9453b4c23887a4b3a5cacabd172a1904337868b119a22a430f8d190e8a03fc2a54b9587e226524ddc3791501141625e8fdc87e3007434183f10a0a26ec3e4867d098a4d243e18d230e8e1d245d249bb93762af25b4c2ff06bd2d2e0898b1f822e004a4ddc66f03d226ec337861e951f19bc4668ec91f422e8a4ddca8f13752b9e1ba8ae6951f00742828a8f119a3b2434781a3097a08841f8908f09462c7c1c684790f1e34641a98416963f2a3c25688d9110a52545cb4a8f87e22f3a39dc49f05ee03745b4947f1df61b2c8fb873b0e2a4c4a19bc4bd0442127c17b80dd066e3e1436594ee83db2c7c5cd408589022a3c04292db103e07b4a624b1590422aa44ff8fcd13352a3e7588481010a07cc96d450587e2007434185050f92348c4908a77957a19bc3e48fa514ee299c4e6cc0516812486262867d24c21d1ca8c87c30f0e1d2417b84a11422413401093028a0b0fc449089cd157a19bc28281e8939b2af400e84bd12420fc4341866f1f4a1e3c68c87d50e8e1d240f488cd119e0cd47648821071a127495393950d1e068c20b835308f218b490c4335919e23644108885066a4e54256949514710cd646c8885119e20844668ec90c820cd4547868e92430fc400e8921139a2af24fec44d153a38fa4e6c6830cde27343ea8a1113fa07a2508c4a1098a0bdc7bd8a110c5a01bc23b872101b63b043da87f904ea1db464d4a11898a0bdc8af910b1d82036c13a90b893fb19bc4668ec91f4223644428329174612b496d9495090228d24e6c4c50cfa0bdc182812b197238d4843926109323dec67f86cb04ea48441978e11008244dc3648d4f1c960b1c6114921803a0fc434184bd05ee3e9468c87d50e9212847a88117290601f47c2839304ed172e9588a508a0b19bc46685cb1d9229444908a4688632844215901887e30fc421883f1059600742829383096e20540a787c91399141661a8504939b29fc3738abe8a732a4c55f8357155d053e8f2814e85970b2c1f8843117f90b2e00e83f1096e20543e485390595141625b88490442162c32f93f113fa50840669231022e3d241b042cb8cde187c0f4414f892a088417b80dd139a01f4a3f8505142a500c0a7826b022e0b2a29cc4b7102a1f247618d190a722c545cb4b1fa43e2c6a58ac35717d514e61108538952f3b0c5ca82f70a0927f624a93f11fde3af24e6c0dd1979272e46688cf1d9220847d08c4d180a2c524b5cc4d180a2c7a2b8c82112d50fc655e83f10ae2007230fc9fd1199172e46688cf1d9220847d08c05164915c63e484b70cfa3e943e187830ae21f2491443f1957a299c30f83f113962ff43208a970cfa172c602836527ca2c921f8c9cb139a190454b8c4d28fa2dfc3e783f0952f19bc53bc81f13fb3b247d08bb4939b272c320947d176d272e9e88bfc937719bc0f4496b989a301453b48e1919e2084459cc4d0daf301458e46698c82238230fc01d096e187c3e491bf09222af433e8fa50f861e0c2b8461f803a187c3368a1f1681187e24986410cda1a2c2e9c8cf1e0e299a29cc58b0cbe4fc48a99420803b00745b94475915630c200ed0fd1a7600721f8c67d09761f0c3c587872a2e18b47c689bb209a0bec23a401d803a2f7a027c1a327c1007600e87c9009e27d433e84bb0f863e343c583f1157a4c1c7d4905f0bb62d045fe87271cae17e462e8beb0a72299a1f8c04f003a19f43e484bb0f861e0c7d289f50ae2124433787c9176a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x260424c801d01ba072c82490912946241411b41cb803a037465089e1039619043358689151e2a9a0bec0f300f2053c320801d02fa2fcc4ba85f727ca24dc11184c70d02412488a8ccd1966334a0bec241098e088c00e817d054f0bdc08c8e1f0b6d05f600e936d04821a0426384990c82347c1968bc70cd61a24468881d02fa09a42839049054e10640fc81f700da056c22a874d0a120e5495384b92389142626386810e9a328c7ba923919ae3f7c1ec450783522e820bec6410cd61a24468881d089a2e8c0d48af3084a07e40fb806d02b605f225cd04f07b10cb6120801d0d061f5442f8e4901e90a9e84d82e884831264320801d0d06076415382f7098a3dec0e585f70c2a233c196824104d23bc463580db0e421cd43fc806f19fd09062fb8ba303524f94120432d8faa518c58a42a78c82072c2fb832d054d09065378425089a377a0a7c683029e16020fed239194505f6876874d0e1d053e25d84990c8200740a7866b0bee1a24468881d02fa088c34094651a3e3b1482484dd222a068c20c8c4303f23ee403681fd1a7a2c020fec6810e9a439c6cc417d829e00740ec81fd24e219042fb866b0d12234440e8bb503524f940be41fd829e19042fb866b0d1223347648ece82fb106421e81f914e6378c6ee82d50a4a37920a7c01d02fa51940a7417d8976126400e817d1d8a13748668ec7083241240d18d1f119a2344454881d03f201b484880f70a961d146518afd21ce34f20bec01d029f05f455b407981e6190400e8079029e127c120866b0bee1a24468881d03fa25d44b681a927ca34ec49b897d098e1a045ff41fd8c8217dc0fe8ba1065b4f9455242a7969e3b0454c4241829e26440e581fd81ba127c8249369294609020e5c641173d053e44e87f080f303cc03c81cb03fa053c153832d0d02172a196c5f70c822d4a153c22105ee124c25d87cf1876112c603859083fb072c47c94650c8217dc3ec93e51769072e00e899128ca19b40a78641054e23344678ec9104229147d08a0480f303cc00e8079065a265432085f70cd61a24468881d092612ec42484b901ba106411b815b1db62af203cc01d01e60cb447c8f3f003a0cb432085f70cd61a24468881d119e208424984bb0d06072c3ec82231a3e1a048489049222a137422581a31886106415781f703f211e400c8a291a1e199c03c8b99256229a203cc6410bee19ac34488cf12123fac392859900da03dc32085f70cd61a2446688a90a6215cc2ba85070a121d1403c913f03fa1fd429285af1e72418472241cb8c8217dc76081ca865b19044c882a3097230dc32f8954854f1904866868885472e544108b7a82fb19bc33440f38d0603cc0be835919720a9c1ac88bb2906045c7a887d482fb03cc320801d065a0a8c397866b0bee1a2446788d1103a26044578221071a1264260864101ba05f46508a970a7235740ad927b0ebe4ebca5c83d30832340229cc64102fa03746508a970bee14e42c2866b003a1a0c30987d51a3a14c4a75472f8c8226445ac80dd02fa328455189e114990a8e19680f3071a1264320801d178e19ac2fb8689119a233c41088af054624b44b284571d8225f449b8c8712e6412417c8a15039a260c0ca9064854719042fb866b0d12233c4578821119a126451682a3190e25cc17c872f1782115c5284337871a130421983368e5f0e343ba89a907b10a8e51686410bee19ac34488d1103a233c4578821119a1264260801d0e76115c54b877525661cd4397932121ba1aa451b920d1f0644941519004946f1dd41c68499083210cc51b8f1707b128de1e38a36952f2a847608b56946f4acc1bf8477297128b61c6849909821a0c79782231f7224043ea8cca942b24244108cf493e73b04552497384d225ca4d4c1950302073434b85b692e7126464382f909820e341118fb904ea09cc64b81cd194641d42db473b945a3b044ff453996be3b045544337a17e3122196cec301e7190400e80f30a720cb44b9866b0bee1a244668ec91302479419b873b01ee046462789a892e700744c88b8323ca2f2439d835717790cb654b832d132203dc33585f70d1223347648c4f127a1a0456b85cb8b42444a29cc0f30c82007429c87f10cd617dc34488cf104227cc32085f70cd61a244678821119a3b242e580f70232313c4cd45cb90420c142e58b29146d16d64108b948a7303cc00e82990a72519447c45398c8217dc3358689119e124c29c8f3f12e514e679f86410bee19ac34488cd1d920bdc24984c1157a313c07b835d142a0a7c285d21129060e4c03e40f38c82007407985390a1616d42fb868317e2320c4c045b5898216d2285c50b178d14e6079853917ce2272781c1cd20912f9e20c84c11e0514e600e829881e70074079853917ce26042fb86831e5e320e2ce936920d2184c6414f2f8c822fc278bc15b1a033b6c5534bf1954e3b045ae4be793222d645c189af154616749b48bc913c23c5c5de4a4d821a4de229cc01d0a16265432085f70cd61a24468881d01ba47949f8940302b63b6c0fb81a3209214e2285c683132203748f293f117e2184c3be8e5b07ef2f9c5fa40f3803a142c07983f693e724b4626896c91f3190433585f70d12233c410896f256224c2079c50b0bee19043358689119a22a4079889c88af086c2c28e7325d605a422b47dd8fba01e244ec6410cd6) (ReplayFast.packedGroup 6 0x19ac5339447172d0a66765814f88fe12aca8040bb81762f3a082c81f116a224205dc01d00aa053c08280ba82bb22d477741058f924c1c082414f8176015430e801d029e057433585f70c822d041ca8a6682bb2fd45308b3b0e4e31720a7c299017503ce366847327e902ee05d80f3029e2a9c00e80bb01e6053c5e285f70cde01543e492210e4219043438f13119e02d4a29414f80aa1f2487e84bb09c2053a079c0bb00aa1a0c6918abd003a01545f981a70bee190493384b30f9250645b940bb82ba02ec55380550f9200745278bc5034e17dc337821d0c821a1ca239267119a2e1c22f8fad01e502ee02a87c9003a0a9c05d8ab4854f01548f983f7034e17dc337821d092e1f24320868724ce233430f845108be0ec4511853110c2161497e8a5b187651c450b865d083228e412d82a68763190434388cf10421f241d88e73180a3eb459b43f7803a47cc337864114c22cec8668395a7d2301205dca070bee19ac3208687288e23344678a93104222bc7d680ba82bb01541608395003a01540ae8bf28763190434388cf1042511c36b415d96822af40d385f70cd61f24320868724ce233c2588821180a291ca38815c872b521c02a437f916e174219ac16719e50cb60d481a715310a9e3b3868724ce233c22c83b0854741649ca429980aa1f249834283839a0e020e9c373132d01e633594d680ab015403c859d03a507b6658880080f3190400e807917e619ac2fb8689119e242490f8bfc80f30a0c02a8079003a1a0c9e682990d022cf40f68b0f283e16020f6c6410cd61a2446c888503da2d1424186c283db1904335868911b2221425594950e2e233c4848b45159e07b464c94550866126c1c689610ebe483496087fa8533190459e866b0d12233476493c115010a0e02a80790992007434181c90bee1f542c0936915c5074e0e4829900f105969c3861302bf1f5472f405594ce015400e815f2996233c41089cc82bf057c59e40bb940e115c5574055803a01e402a8bf3050619042fb866b0d12236444288cf115e208446682a30176299c1118481206a115c6b490a302b6074c0b2835912ed074e2508b6b16a21dd41c6897307b102ee32085f70cd61a24467882103a6299c46c8885119e20842409035189a428c4b780bb16f90a8e5f982998c8217dc3358689119a3b249e08abc850719042fb866b0d12236444284ab292a2e5c53384ab0c8217dc335868911b222144678821090235a426890a302b6318c20c8f0b176905962638223054d02ee08c8f5080ab007403c8bf30c8219ac2fb8689119a3b249e080551582132434187d501ea1d1446688a91ac1015626486830faa2fcc320866b0bee1a244668ec92782236444288cf104250d455e8223098e03d442f86f100aa02ec17b8d510c8219ac2fb8689119e05764108a67189a2e5a05dcc6f03a62d4417d8499190d0156320866b0bee1a24467890926721c84a2a875f0906236444284ab0e2e5254268841900aa28eca1b8a1880ab190433585f70d122364442848309565254467890926721c8ca2a86b5286a1e4c4578821119a086c22b8eb1273214c40b2815d017643842c48054848331bc3a586f5274d07f634084c71db907de0288cd283d312bc1f7405185f20144666407980f21a0c0958580839300745f941939d924bfa0bec4510bb1057e2da8c0480f301e45e740f38cd619045df85850a622182048c38d03263284693843306fd01e60798079003a05f408281c90bee00743418091186a1d043098cab1cae329c0af4091803a02443408223092212eca329091209244540888ec329462b0c661914b03f9072634084bb003a1a0c4c894651d8a424488a810502222a4461a8ed5270e184ca0180d915fa3c0c68f88fc82fb03cc03c801d02fa072434185f70f9e39a20e5c4bb187e4b3a0e4cb69168105f6079807902fa1f3c7d6801d03231a0c34d417d8c8200740be8c35156e4e1c33789cb0d1105f633681e9119e20844848b3d180a487c532410b82b606440bf81f703460e02079c07901e62f3c00e868302161a0456b85a10e821df49c386131956395c6538e5b07ee057e320866b0a6243842c293ed17d9042e3418581092a053c085815f1fc61064320866b0bee1a24468881d119e24240e4821d29c63b6c298845f02b643847b794030b0a197c05a8bed05522cd20afc14f0c8219ac2fb8689119e24240e48ec116ea287c587414f892a12ec11087cf2442496478991cd18760a0c82f832328e611e41fc922a8217007433689cb03d103ce03c801d01e6042c3f886410cd62e02085c641003a0414151866b0bee1a2446788211212053c53341058d02131c88a90492122088c24b94851876452ca3a40f380f2190400e80f3178a19ac2fb8689119e208419a899a81e701e400e80f3053219042fb866b0d1205f44678821187610640e5844b055e1f5c2fb866b0d12234440e88cd1d92069c9f28c4f1db607e451a810b020a00640af87dc83970a6433586410bee1a2424b87cf02fa072c61d88d1103a233c41088cd1d924bf491287d7083217dc34181a7189e3b6c0fc80f711ee1d1c3a4935f0c2639844d882c71cf9072e3208b4882fb19042fb866b11c21a220a7c96b189a52ac60d40f3803a0a642fb866b01e622cc52440f38c821a242b888cf12121cdc9f28a1c80f303cc03c814f02fa)) (q (ReplayFast.packedGroup 6 0x118416e89e684af095c0e785ef0b261a5a472d46707a50cfe5b9833f172d237e33f84a304464a247bf932311c922c6321864514790cfe19f899490a74f6418f8f9508fe24aa19fc853093a0cfc66e88b10f9223847d688e924ba3ebc3358bdf17d6299c81a85f327d122c619f8cdd06e6214c25588b124ba237c3358373095645bc478cf970902299a46fc7751df247643ba8cdd0cd645247cb868b09022364523888511c6135450c8419286522c619f810f044622c219fc853093a1a0c19f88e10b010cfe42988df24ba23c41b984ab274645240538f971b1e0cfa478c85311be497482580a691bf214c46f88f10f9245b2478c85311be23c45a083bf1106228c75a863f17d523c69598ca10e4202d48388b4091bf237c474c05513e9237e24e88df014e23863e49180814f4e8c8b780a691bf127411184c70d0241240fe909119a6321c0588f7f1999214e4298994916f18140df8ff2915b19ac24193d91f2d214e4298f1509921a0c6918373095622b466e88ff0cd60dcc2558a6b116719149df48ad86e612ac9c884d310fa220c41088a300f621565a2929f14d5214e2648683115a348c4298cdd0cd6043c1b984ab17fa190c24190cd1f29214e1b984ab11661f243e580f5168a27e43a282f50cda040442a900f15921864429841920f6228c3708c3526d61a1a459c373095622dc5f988ff116522de00e8c35116d22ce1b984ab186a22ca45bc743287522ce5a28bef08fe19b431f8f96915b0dcc2558223115a237c45988b691bf1f2c53548b7a722134c44188a3116e2fcc03d889913f122de111801d0cfe131c8488cd301623dfc52f8eb4915b088c45688b3821e22c6263868103ef07dc82448ad915a1f2ca828b44915b120432280a786e612ac053489d914612d2438c2f518ed21ae42b88ce890b43bc8cc9234867f19ac5f9433b88fe271a18fc6452635090e10e81a50676090c19f833d10d50c2610e84b10f26320441688210ffa0c243fb41d58446131c07a885f2122075482442338ca21e4c24280c7063e487c483891110e21fb41194897a1b60d7a2b5c65b0ad50c7e39380c7063e487a43ac49526b5216e82f869d1e210a1e1c38287190206c48f3484b88ce3e620acc46702b1200e005800703bd1e16252847883ab452c0ea474f9b6a36a40f58d348db31b643a78785100518b6895826909421ecc3d7885b11d2189c316876d1f721f143e186f10d5118ce316863329aa305a3c2c8750f0920f604d820c9067083404c92749003044c95547f5905a0e7c99a417b872605ec8ff47f186ea0dac56c47e38136183c10b47dd8f6e4ec464d476b98164242278c6050b160c5c278876b23ad1f66330831508661d2c30d93ba8faf45f496a81d68ebb3ecc3ae47a38f064f52186c4a908fe1334186887c87670ecc458872d0e661dac64d94fa8f431f24361430d84360c323b8c6612776224c3b98749195d0c360b3838706191d9e24e8f910f6623c47c147658cc210d41c6861b277634243a583148c37127426287730ec90ece64488b1107e1dc43a494fa875f0ebc396873309e253343b68896875f19849dd8c8911261dcc3a4951a8637056c7a043178ee24052186c865104208bc11583af0766186c18b830d06351d963b6876519363e0c89382a1254d1d963308839224e325a3a5c72d0e66325a39dc73311251cde17a83bf18224b12310c87b0c422b52397c46d0e4711cc1c894ee8d6b08342ed821685330a647cf423785ee08dc8fd46af886a1ad2333c2f70e450f3e06e86970d5e06ec1e74237893e37e406e82370cce05dc5a542dd8c9e0b7213ac4a105ee0cbc77d84c51ef609d43fc87490e8e33fc316939c8e4b4a847c34723a9c24a742618119036a06ec5c892110ccd1a6e14992f110c610ec34d470f8faa1b0a36bd23526564ed48b080cd0102004a361c681098e4bb235ac8c7071a3b8c0c2849b0ef2408a34dc117022653d40094277898a0bdc2508f51022e520c2838f8504ee0a843a482b48cd31d947cf466781320512312c1790312004a30fc6651dc64874910916b1839187632e848709424f3c118815b016a16f43d18efa8b9718142c588de8b6b10ec97945af84d211044564559894211042ac455f84e6004a230ca3313c50e2624e923a86ff0dfc2108f7286ff26cc21389d084cb118443d84ab06de099218ed4eb06fd099621084cc829f09a47788cd521624ea2084c46905fa3392062c793043a1624393836b05ea120c255882d1d9220cc42589090ffa21ec2af831d258a1e841c4814f0212040c06286bd0fc6108441e82648b433fd495c92cb1ee11626255841b070e52a40a745599d5a51a42ac45738836226a2b8c4a10e6a008229cc44f0a0a1132284c7a319264132283c2f7097a3ec2270c99f13be05b44e944b98e8a5302051c1490145115e110849f00f91156383867117e51146a7b8826886f52346f14335834e0cd21fcc42b06690fde20f8335866a31320c7d0490c4a42440e38ebd031e1a5a0f2c22100fa0e4c0f243d38c864ce20e5c4370395015602a8bde87634acc3ba871907a652e47b342a78cba1dd4684415d82ba207a05dc2fd0025015634180550f9202ec26482a7076245b469143b1803a02ec5f9864118ae2af2153c055017619040e482a70bee19ac3e484c90d06348c5338fad17d64fa48a042a78bee) (q (ReplayFast.packedGroup 6 0x54e321863f17d90106321863f156500165b98051000a2fcc3418d230f923eb433e8fa5157a12cc0208bcf17d62ed40a98a6702de00745ef84810d06348c3e48fad17d618fc7cf810d0cd206844168b410f0620842ac8265160105be3418d23093a1f2433086391e9e1cb45a09409069e12e4a2141538cde127492e801d13ea50fc2fc81a50846056c8b8414f8cde25fc6dd8a4e8083043c5a082f503da2af4337821d0f923e945da8bcf132a11fc69480fd075215340928c5a800b2dcc2178051000a01040a98bcf14ce120432284b31f3e20b4764882110f64e6496e84d3016a10645fe9409029e0b720a9c42f00a22dcc0028041179e299c0428645090212cc4fa8f9f13d620b47648b41104221ec2ac82dd09a5029e0f081b30fb62062021c3bf15010106021804102a6259c0534043957a010c5f940a780aa27c2021c66f014e05bc0219109030a231c91a90ef0fe62f6406c80cd1d7a17c479d80810d12083446c8419110a105447c84d4808705bc259866f003a51047cf8ec910f6233402183bf08c23a1459a416f82de155e30487f282df029c259801d28822f0c9bd8103821a1ca2053d25d0e022f3c053836b06ca2cd4086863f2509029e38084b30cde52ec021c87b119a45e41b2938f166901064b381530039009e552836b14fd00160288b7300862fcc08781ed0d0600146868d8f004e043c3848994804f043c49e80a7154d00160288b7300862fcc08781ed0d0610bc00280270e821f5474f870912bd009e0c2810f03da363c6ae80b5096635c44c28d94800b061424d822917e644243318f65047e03544208f3b0de6158434187d51bea373402081e1029202d42598d71131e155c87f8e970206009c002816e8e1319bc6948ec910f62f3ca878b408de7363c24d81850cc608fc05a84b30cde043c6b8897f192218fc4c6442f80a22af2021cbf3021e07b434181c91a1a19f421786f3157a010c52d898b22f62efa021cabd17e6043c0f6863f00851bce64e8683256639c47bf442f97e6043c0f686831a1a3c4c05a842f15791b8e23f8dae885f2654259907c808707243f79047008638a2027d4390136056c02782148717126443585fc86170e3424d8185246a1b4441941ab895a120c337821d0c861e4c2f984b5203a2cc494188cd119e0dd40d881ab121210bca2a83d310de1d84185838a8d730924051c04b014608ba316c625042d173620c94508ab3110404c855917a2483c2e6862d0eda1b8a28bc47f0c7e407219bc643292509863cc8269055e0c1429e85690e72184c72b8e070d72098441d88ef0e561c443898893066e396437981d90f6e4c3472640438a7a04946c685270a2e149428f8d3f1c4e38ac71280430db61c22438c49325f901460288b728f7b28c494f8b108ed322ac94f403d807a38723adc681098e196c0fb8d0e8eab3bd482481b5098e1a0488a9091044607f48c284790fce37da38ec75b073101460288b968e073afc02a408d8a2642dc651405180a2131c77f808d179d0ef646784b480a30ef402846e18d02131c87386e1194518ae2bd801c877b27d42bd8054845b1a04263822301ea217c1168e4883ef18d4315405180a21a042638223077a043c0fb462b8cb613d42e043bd8c561a042638223212241240fe8cd3077a02c4666801d1efe433c381904712461f249ec89611262122c3368689119e2084739898c8483090438e83bc8e072d04a828a668dc31d34839462b89221a04263822321220c6c824911503fa4c7c1de81da8b5f265c4978b331315167e4d09295138501460468681098e088c3419091209244540fe8cd3263e014405881ed0b3e348c686459f893a431c0ed801d1efe19849bd876880a3043c0284541a20e0aca265c5f314b90f3e4f48b9c867f1274470431b803a198c7b7870304790be64848821091e1fdc890879f016a056c390927e84e70db443842578a0213fc3aa418f8f7a30dc6fc81770c560f3a046cb97011a2dca079c36f136d0236255833f098e1a04079859d031e3bd48489049222a347c08881b50c4a3edc04686c30cda1f2412b92110b5e09cc16e939309f2452447842578cda12ac37093a314ce19147cb418f91d203cc0c7859d093a12ac26480e111c23be439c877520fe45bc12b93870cda0b7418f89a314c6286403c8f930e2d0b761b78b0084af3be4070873920fe0b743b9849d23021a0426385b10b3e113412b8ca285bb038475d425781c21ce424e8c7504e6474c44682f90de6095a0c7c8e901e616749d1849d11c2063c53384ab0c8a1324a0490cd26e22fca0c7c0f3093a23842ce8681044616c4533818f11ee27d20c7c4ab0cc213245f594090eea4acc2c593f309960c6a079c4c90d061c3c474818f0932131c26482230d061f5469180f510be1bc4079885f01ea1bc40708ebf0d02131c26482230b621e1c1168d1f0e6241fc226854105ba291c50c842318711506264844d13ba26e42108c3885bb12ac5f585411769063e26486830faa03d442f892d003a0b740c78e48925b13243418d2302a62ff42558643272219b4a048f96845b3dfc29a822c85bb0b7402a89058f9627da16ec05505ba268247ec36b144523e61b58b4291ef12ac0b48ef327e6108c1b58b228dc30dac1b79345159d16c626391511a321b843c781d1082e10cc2d842dd845212ac264805527d6) (ReplayFast.packedGroup 6 0x1f64340849d03921714261822300ce528c6669091023a344c7698cb31a062b0c0aa83d5057a0d541a88613270e310481f874d1cb238647268e571caa014c35688d687071a0c02386810faa12740e485c504460e6c00890910706113429c82ff06aa1dc43998cae8707412408e811b093a130c1118cb3114a0ec4a5181db27560e0a1d8c661071a186c68443839a064b0a126c4730722326c1af4047a0920e6c0089091023244141cd801121220474452824d092207242e284c30446137476187a91886528c87281db20ae011c0aa83b70eb601f43bb83c9242a402c6ff8311064734f456741558cb61dd40fb8154808f07242e28ec329460e6c008811d0236124426484c304461a0c3099387188235145618cb306aa0d448058e591c3227246b7804702660e0a18dc7b70ede326a15ec4c30446415c95383d484af0a5c38582f0839f1fdc9e4896283930e6c00894650392073c5f942418b16088c32d94210a6a095a0e7c3c10482124418d8cdd0736004420080f70236047415e81cf068626545a08b0106ee512453342bd8c0648b41918410839f0e6c008910509220c6c3e4839b00220e2c2d8867f09860b6c1db81cf24e2094c1d882bc839f073c82443b786b6414467342db87161854467882113720b6c57c8a19253e2ccc56841cf8a3e149408d84910986088c0e785db19460d5466d847909ba326c1dc83bb076e1b4c2ae903888c331cc4fa42db92a6252c16d8928886f124494644118302004a200d16304810f9614b8ecc8783170c12043b18a52049c4e4438ba08e0d94949906686871244611433b85ee12641f2406780ce0232130c2fd1e0909064fa839b00222fcc341801d04821f5469182608647162c94043038a4a147c2938e631c96353c40290450e09098633f84c304a6372c42f87471d0e176c2ef95190bf244d45f54241873600441d7801c802300444fa41a18c8619144d240f38cd61a2c32189f8802303cc3e480110922438c0028b7300a200440798241157a069c2fb8491034230d42598a670c8a499a0d0c4bb00aa17140ec81a7096617dc341861317d6068491183c08483014400285c503b203cc55e81a70f9217dc3418436834304940868d8a81e700145b980510bee1cac55e4091940e31ec49d40838976124433087cf0c664914120874b28e50046002866b0b8a2dcc02880110122068419189e30956020c4d089f7219a0e2a041c9e309560c8c61a89ab13ee054c4f680a10be6248c19b928301e606c40418bb483431a0c69181a10e060984760808529e1098625584b900f2281c3798abe83431c0c52989f2812327d400880050b8a2dcc02886830bee1c0c02a85690c723be413087c90ebe02448b78ec0812306cc03c88cf11b22084457888501221c5c4fd914114e102464ff9133154100460028b7300a200440d0809108c20c8c4f184ab2722134c43d8ec91f3e26aa048c1a10d06348c04886430c8a12e45298a2711f212cc9d293c081233b0404841a186060684191c90513c5068623081a10966278c1918c3513d903160628c80864719ac31f85f31f2a0cdc19d430383421a0c61a8d230966231476488cd10f63b0425a864317860efc59c41a1935606840488c3500810246013807911b222144a38aa480230144048800516e60c0c1d884b3002211844628ec9119a0c8c7d687c929960d0a191c4b30d060ec40088461118a3b2446680550cc217dc260849d0b8a184c1918ca9218e10043e487b30e961cb43eb87c088033b04a6588fd22b50ec62e281d906463eb43e487611d82069c3228ddd068723f452843238b8a1a0c9c386131882378c0d38460860701440028b73004e0c8c008c4c1071a12742e286831882327432e92b3218e1c6466183031b1a003400881d7082220e43a5834308020ec2208cddd071a000420884170b9e10cc6098e2686472dcc0288027000a17140ec89ad02523772048c49d000a2dcc02882210cca1ca404887c9183a48843b9876d0a2e130486383230e323574a7d83cb0ecd145e2e286830f923eb4309938703b2145c6f14617a506145e0d88bb48123014400285c50e262dcc39486830a2e024430b805508c2310230bc49d0b8a02449c384c1287e185c3e5863f13d91f2e2e293871499185e0ad84b30cd6171476081a70c2e45c447584190f0644947be8f828a2f0144002851716e51d86230932d13b9145e2e281d90d0630d49c386130e5611846f981b113b2276c28b89be8e5712cc94588c48e2707b438947298b8a009c389c6831e6900160028bf285af19145264005800a40bc16b462ba212061491a80cd01b23af479d808104190b5e217862b05ad0f0633783c114ce32dc5da43c18f9229ac5db81690cde06947a5917085af00145b9805105ad0e8e1b6900e85af007433e82d7097612440878125021a314c7bf8cef245a0f048eb42d787461ca400e867d05ae1c4c1d1c10f096619bc3e48995168248dc69480fd05ea0db41d147298c861fa2389c4b30cde04341248ec9119a2fb474289f88e2324fc541929314151c263e584810cde12ac1df88ed10fa240c76488210d721a3a380c41904191bce24c8483119e2364647885687172c4c20c838a8ac318fc60a4559831a181464f454d98be263a25cc6430c8a282a132c883114618520d9c6450c7e280a0d0caa50f962afa0b7cc850d1d)))) (q (q (ReplayFast.packedGroup 6 0x48a471a8fad17e6397c61a8599003e0ce45368015011e01140488de9034e06bc29285271cc6353c35881c8812329b487b83ff1116353c710800105761b94a528af10e3e285a022ce35003e38fc0988d9b1f922c248ac8fe703ae353c6bb8de905a2011409982ac811f2fcc0ec80911bd101861cd80110d0601840ca90cc80c31a0c0a387d500524acc3968721093a4c8c3ba839b0022131400f806f00c21d2c86393970fba0bf435482a1082e3bdc1b04061805207d40a3801f03b230d40308e2903f6378a030c5270a4a027c01481f50d0613d41cd8011028e1f5424e93230eea4acc3ee8bf300c21c84037872d0cd630d432d801f048a0bb404783c70b8218542c1862f119a178445a87830ba204bc48b42458cb60a5c35493970a921ee43ab408f8cd600a432d801f073600441b082ed01ee0f1c2e085830c5e178430a8783119a3b2445a8c4f011e174204fc1f50d060e6c00881470faa127401493230eea4acc5f98061003e07647ec872100de1cb426283db0a4e14941788257052a1aa400982fd19b501863ba92b307360044262801f089a0a9c391824d01ee0184376809f259609fc81089b70c2a23347648c4f14e9051e01494790736004488281f517e630d400f8ec303b2051c6f18091848a03cc0d380908537335c39e4147803e07d476181d907360044938802928f244145f98c35048a03cc04881a71bba051c1e38dd905920b1c1588de51a7243646ed4147803e00a461a81f517e651e476180f3073600449389105098a149c0a340f381e6233476489ab19020cfa0a3cbf3048a076479881470536441c04881a71a720b1c6ec40918cd612e404886888537185404881a71a720b546f2409191a220744678821157e2a6c048853f1269051e5f9824509ea196c00392cb231a0bfc29286831a7a418c15586f50d3a43ac39e86310c2a159446788d311a202d4405881d028e100414d41f5873600443418195875e1f541cd8011005249c4094d1d7079648b205bc1291bd100562cc839b002a386c0ca84ed1bd236f44478149034e1f82014c39b002202dc26281911c6a372c33e8fa50e8e1d243e19519283a00a42398e5e805313dc72581910b8a14f400f85d70bb6394c6f481f50e1a09c47318e110db600a418141f59c6a113471f81311b364b2c67391591c420ae41f040b7873600442628683016e4e1c1d787d5092213748828fbf208e0d941bb8c9d003e4e0c1c5866318da0b4c07f83c5078e36347c48e0100ae07d205bc01f0736004434180b7220a1f541d787d90c262fcc0ec8de3176a06c40d489aa83f72fcc21b812f065a069c4dd412f8cd6167a05bc01f0d0602dc3318f6518da0b4c09787d51d8607ec28b8c2706ee2ed459a8a7f138612c42b041fb89360e6c00884c509ba0f1c11083c51d86007c3418c411c02145c2888e2703f645647c481f483f73b0c28b849b0736004426284dd04420f146c6853906a615bc717412f8936198c11e801f073600443418f3f075e184c620812f076215746ad412f94da2fcc0ec8de3034e06c44d9831b13b102de1cd8011098a007c341852b083202dc24e8f3f075e11343098bf318820e3465482bd14da11e44668ec9280204bc07b92cb22b23e2462789c9136d04be6c99415025e460c6b740b78c2a0b6c46788d11042207405b89f508c201cc0fd81a302b616bc71485271e6116be1bb8b408a734684714452b803e0e6c008868324e21f541d783b10c262fcc0ec8c410cd6378c53681a70b3e245a28fc15321aa2ed221bc93d034e245a122c66b29a21a244668ec9086e2af46408245034e26ca28bc01f0c2a23347648abd0cde10dc07f824909622ed2122c66f01fe0912169c6630e863442098c13105a20b4c6a7852b1cc504c64a88131297911ce823937b06f20d9221bc919128a3e84499441186a60a545624401a54a03fc53f43c98ed230c21e0d2d9119d0eee49189c3252626821dccf6b21190e0e16882d51c710d0e17b80e8867f247c4ce9293137d027e04f934b21950c6e1bd9400853717dc696853f1645072616a9082817702ec8c641758986088c23984050499008e2458645045d007e1cd80110d06424408c85810736004400f817506860a6c848811d02320abc0e485c50a7a03d404681550e8e1d241ad849b093206447298e2109ea166410c8e4b1112092c2768e11004633ac6bb429b8d0627d4691833f00a9022e14a808b00d50a3e2e290cc82ab130c111815501e905d600f81c90b8a0e6c00884c304461a0c0ba80f510be1d1c3a490910232046c1aa86cd209212746918e3503220a3c64b81cd08060a6a147c44d21ca528c71f8d4f1da60b446de81ef136d073e0ca801b07b105d600f839b086e00420aac85f06aa1d24366414790424f640e7892e816f16bc4fa40539936163418d4047a12204642c0401f803e0e6c0089091023243f200fc683008e1f540e485c5073600441c187d902aa424408e801f0eea41243d4875a803f0e6c0088683008e07242e2909102aa1f541c187d9055e12743e48613270e41241cd80110b8a047404681190986088c19c81a31886528c0ed8cb30f5211e44528e4d1b6a051c1aa835120160af46518e591c3235bc46687830dbe014c147801f116a22444218eeb102605d405b80b912b90af625a88f314b50556824839b00221a0c02387d50706) (ReplayFast.packedGroup 6 0x2c4c523866b03624e8c60c40198eea06342cc8799087e10d40f0839b14da38c47148dad1a7e35ac00c8ddd029205cc3f288fb0d3103ce3358b01017603cc8ad8689119a3b246408ba281e719ac2568199032a13545898883113a290a05dca6d03661a2446c888509aa06ba043c01f00ea10fc21a841900a62fcc05d8087186a53cc0e780f303eb2e8c6f08980839f282449e8aa719c22a020d7ca7926fa24da0ccc4ad0cd632040d88ec92506306443d863f08fe52744ae419586f60dd44ab40e986f603a20bcc0ff21fd03ae00f843f086a10640758129825219bc34488cd1d92051c4c091a51745051e337868911b222142569451293a4dba075c01f086a10fc029866d01d503ce33593fd12f24dbc052c1b11831021e5f98683010e17cc9d0937721d22fbc07980a4810f19ac075808702532f0ca4c898e810f19ac0758689119a2364764888519022e8c04384ad166204a2075ca6d00821a2446c8885010e2a9a05dd4d112a229d49fe8af2811f099426a407580ea014c00f84c5042a085c0bc8189030a023c24e817501d6051c33e81c30d8a02ec7b0835b0bc103ae0298683032a077c075805f025a25420bac38d222e0554312408fa4e2023a0a3c1df028e01942a0408f803e01d410b81850d061f546a78e3f1c6a0b4450b866d12a24a445674075803e014c03a808f093a05d40cc86830a4a40840e78d06833313141068199035e19f40e185e10d8a1d2415541af898a200c0a39013247a1bb41264199898a083435a8f611006335c126901282eb023c00f925d0be2066430a408f803e48cc0474075803e0e3488b8175093a0554312837d0eda0e3400f911702aa18948b290df097a01d42828ced05421e348594175803e12f477f808f8d061f546a78e3f011e38d20aac2270515021e04384d4828f4084876806503be0aac005910c82633ac44984087953a108419b8bb680a7519400f8155198e1a04261934d2122046c0298625093a06bc04e849d0236331c26183b724ea340c126802f0ee60f5a029c01f02aa331c34084c3269a046c3128053037e04c40a3405382aa331c00f811b0c4a1a0c029887902ea1a04261934d03ea40dc0498cd71f6e344c04385951e3a1e44786905a83eb014c0aa8cc7003e046c312868310f21a04261934d040a335c29983d727521d440fa42059dea007a0e4c855133105d6102904882ab014c00f868302ea497424d925521221f540aa4175a122092c3418175032b0ebc2c04175803e06540e4824b048a11041db849d0986088c341817519460d5423c824d039f00a42c04175803e06541258245023a02340e48441076e127466b90e702ea09447ed8775039e344a128cbf30a5a30947de8199096a2bea125d091003e092c220868300a621e467484c304461f54480835507862c046aa80f32801092e00f8195048b42440fdc11b023a18b20e4c38d037a10d488b85b7042e046c31241958d02014c261801f0d064244806819524ba126c11d92551dae12149c68878832b007c77a868300a6065443c86810986007c80681c903f64f7482e87510f221d341f241fb916e051c82e8f1d29b631fa0e4c68300a6065443c801f2122047408d86250d02130c80681c907ae4ea43a8860903eb416c3c841c98d06014c0ca88790d02130c0e48cd71bfe07245f9866b003e42441db81950d02130c80685f121da534434481998332233a0e4c01f21220edc3418053032a21e426181470f0e1e2c13c8c9b112d065600f9091023a046c31286810986403424e8609032a0f441eb83910ee6326c0ba8ca2832b007c34084c3201a12740d7819504de4f720d7c38d10b9065600f860917e61274848811d0236189434084c3201a17c41db81950eea1dcc15e8dff119e43b40ccc82103222b3a0cac4c304463c341ea8ac304f209320c8ca19253e25420a3d10914a9021e7ed8fb70026021c95d41318c12025410940f386ee0dec59540e986ea2582029c4c31dfe007e4fa801580a6007c00a80550f920b7a029c0f3003f00541cd801100aa011466e85f7021e1a0c00f8359117632e465487d50ad2184a022c4c51ef61264070804508ee01f200fc39b00221a0c09880530faa00542628f7b00aa14f424c8305003e32e403e804519ba043c0ec819109ea37a42cc8e4b034e13cc4fe82691c21011624c82f701c2018419d83330d9601140094053802a0e6c00884c51ef6015417b801f0d0649c48f4843d01d232f407080e701ae1fe466e810f00261edc3a485f703b244dc0a3939700a61cc44e741478332184c9ba4131802a0e6c0088055025f0bdc39c8eed04e904a64bd8b2706ee2bb2079c7c9073648a400840d188fe2d1205bc64514a1027e0d1949681232084128401591d200543e4801f073600443418091245227d46918abd093a3eb47a7866100521cb41a783af0e92184ca7d81d91bc6069c0d28bb081231f2434180911a4627d424884b709be17dc2fc8beb02522fca048c7c91f5a0ebc9c3408f85a22c02030c2fd022614dc06880b2808b045c39140158af60052014c69d0d3e1cea00ac39b002200a42628061002a17c41478bf31b96162c3a391352a310056030802909ea392c29e8e5f0c060e6c0088fad098a30d42cc801f002a0abc1258e1104e20114149831508664c546a3878d112d01165f981d9016e03ca00ac39b0022)) (q (ReplayFast.packedGroup 6 0x31f20ccca530cde065634588cd1d922e846408bc4826311040c6877525662cbc1ed90891e1a11b41c8838f04e2326ca778801163d027e00f80190132110401788c7031a18146c7809f0426068c09884ad0d1e3b245a08bfd027323b45334131803e48cc01788c71b1e04c43378a530d1504c633788cd1d921a3c12384b11741006600f8019127200ba075c645144900be0178148818712b464081b11d924a0c43d950f12b1029e765950e806312b430b402f803e00c40c28683098a00bc2f880c30992029c3ea813901d648d47718e750fe61abc06c86270f86335c78e85030dae36c471a844106ea2be2075c01f006200bc06180a70272132434187d5003204c407541638be62faa098c01f088213140c2849b221213ac33e934902621f0c3a38f650cc6533411f8271247a0354420841105dd04e62f880bb01721fcc9fe896082633ebc2f88129013a084c0d18ccf12f104a623f837929ca2f7a061c02f0be200c400f80c324661fcc9bb40c3803244145e7402f8cde007c0188185018612b4017847f02523b8c31e928328a2026c0d187008253030c0538163005f030c264802f0cde00c400f8683014e02e43ea8689119a3b243578052818719bc00f8031030a04a405380c3246639d44618bb88187029c00f8031030a126c00c813108820e343bc8314805f19bc018801f027212b4017847f0186058c771862b0c7a17320b1c4ad0a9a11fc80e8379132900be09c84c90cfa007c262866f00621a0c05380b90faa1a249a487c3119e1d1c48494cd02c61d7c0ca8557005d0656220827124ed058e84b8b448273007c2758031014e155c098c019220a260407f851e81a310d418540c3a4ba007a05cc6430c7e2ce2053c01f24ba00c60188b4080a72c8c6408b3c8063014c0188abc813f12f404f403194ce2fac098864501a219bc01885f317e60ebc025cbdf251e3012018d17b095a122c322866f003e1a2480e928528a24a0c46688cf06ea012c20c8ec9116a20849e493bd180a030c05c8163132a00c46408bf3075e2f7a018c0a70af62f6c5d3803115e9029e2e280a681a32d040298abd17fa034452f8a67091a19bc34488cf104224243cf9467203a04c2068c14914ce0344075cbeb0be62fca068c4c5003e1a0c275867d24661f549a487c30e8e53345fe8bb50cde007c5e78beb1206261c6328b00813f0a4c88d4031871a0c5404f8b188033007c00c8139093a00c40c68fad25661dd49cd83d707b2082c2df86c920961f743518cf08063265400f813924ba007c00c8139093a00c40a4916f01d603420b9c4cb14c5057e94f881f1d922fcc0a9cc81176902ee05d8b3c8293014c55e4147a2de1a22018c38d086a00c209cc02f026302dc5e74129816e2caa079c6430c8a289a075c179252612c452340d19bc22c9205dc5f3166d02de919801e806305d493a402f805e30d40298031127a4dbc4b08951131e01d61ba93fe806300bc61a803102a64ff2018c4c900a600bc00f90ef01d500be00c801f005e01d425680b7221212b433793d9272224c44b08031296e26244a8837509a621ec43e8ec9104209249cc80f7016a098205bcbf312a2266407488ac80eb02ec017d391005e12b48bd80751a61021e803887a805f00bc2648053003e12e405b84c9010e073a05bc5f1003e4e840c68ac1016e282454084191ea6033e3af8d2e805f4e4401793d9017619bc80e8689119e208448480e912a624a447289408177014c49e402fa93213240298a6d005e2fcc00f808f010f13ac54e402f8cd65264017407586f60de4506402f899200640298a6d09721a2446788d91212221426a8419153a1c441e994550e421d7c00f838d222e01b4029880d027202d407b807504c218941eb802f184a004c7f093c680eb033c5008a7a8033007c03a843f01a2260405d801f00ea10fc21a8019010e363c0688ba3096249748ad817881a302ec337801f010e497403a8419095a03442f880f312c211fc2688c1910fa068c410820f02b604c2079c01f0032021c6c7925d22de4ff405d40d1895a19bc58994991256214c1ba89288177007c00c80871b1e497403a843f0832014c0d981ce810f007c03a8435087e106402980870be202ec0c28ee321de083c31e81a301d603446678ba281a319bc60c848301a103ae5568ac1154e2a04465893c8177021c2f8801f00ea10d421f8419017619bc075818d041e068c079898114a604a46f09293147d04a66f08b2081e74e4460c40eb8176021c00f8075086a10fc20c8a5f03ea297c33785f127222aac60c887d03462084107815b1d624ff449840bb803e01d421f841900a602da043c01f00ea10fc20c808701763b8c61a863d01e603ac57940f38cde1a2446c8885028e135420a93b88177006400f8075087e1a0c05d860502bd02ee043866f003e01d421a843f0832297c34488d9110a2aac0948af2810f006400f8075087e10640298a6d0176021c91a90ef016a023c5548a7905522a7a05dc01f0c0a38a2043c01f00ea10fc02984190cda02ea00cc01f00ea10d421f841900a62fcc043849d24ba00642f880b701e6063495987750cba083c2df85bd184a1b242c783d903be11b4808872281e717cc265937711362eba05bca090c8a073a00cc01f24ba10fc5f9866b086a1064079801902924e2c25881b1016e4a0a0a4c66b095a) (q (ReplayFast.packedGroup 6 0x2ee9498b2a8147027c31f80a3018a0142051c09f00a6020c848863f014602ec062c25f25c502ee07b80bb06f2512205dc0191639028e0df80c525c6208443e8fc5017613544bc80e90146254205dc4190ab625e204fc0531812027c52840a38f1e02ea04fc09f00a2020c498863f1d6a11f446788d910422214068409f810624c404f83791449027e041863f00a642440df8931013e028c81384d4814710642ad80a2813f006450d837908fe19b475a8f9711b212a44428a3509aa10642ad40538032033c0298bf30cd617cc25a9295119e20849718b1c80a7027c528876b02e6014a04fc0cf00322fcc33585f3096a233c410809f25c64a5458e409f97e612d446c8885119e2084067809f00a211f4068c5770f79027e5f984b511b2221446789090b0a033c31f809f187a28947e2882101062fcc33594a12936117422f88110a5e1a041118a470392064429881bd25e2295c05d86611bcd033e0418991096a233c410801912624b8c4b840c5803225c205dc43b24d5020e05d80c5019e132492a94650af6020a067c0bb24aa2f9406280bb179e5194028904924aa019c0d18ef516d612ac335821b175a2cd420d836b0b122c4c43f85c71949031652e80bba8ca014492a8a6725c6208446784b50af63b1c5ee40a38836291a04fc0191475020e0288bd704363bd45df876b17de020c05d8b6d175e0bd4257823281071b9c59b40718be614c434288cd115222d42ba90331121014e5f9866b003228ec0388a6a808723f4517402f8312025410b4019805e0e6c00c842e805f010c01794f300a500be01788c7003d014e00c804f8fd22dca021c39b00322dcc259802f000a007c3ba92b323b21c8402188c71682013c1df836b0e6e21ec12c8ec92112320420c8a471802412c5d4404f803e47645d1904b05463202021d479005f0e6c00c80050cd617140288b73009e00bc9d080410d122364442805300862a9a029d02f003d00be027802f0736006400285c516e6007c04f80530106028c0b980bb0be64ddc0c28e7501a22fbc5eb80c5175d028e029809f073600645b984b3009e00bc002866b003e07843449283119e23640d88909110a028c52e8a6b144a06ac52840a3830a39d406883cf077e2c9204fc02f0736006400285c5003e10fc029809f0be205cc0c29438813f014c1cd801f009e020c00c8b73096600bc0029283034606c404f818522aa291a029c39b003e013c041802f003200145b98053019d020e7dd8a5e80a717140b980bb12b217cc8778c6717ad013e1cd801900a2013c017801f24ba2822027c02f00322dcc00f80eb24ba013c31f915b13d62882027c39b003200142e2802f003e49740b980a2805f0e6c00c8051157a00bc322839b0032001433585c516e6007c0f084b301e6014c04185f10be62fbc3849377087e013a079c39b00322dcc00285c500a6020c07589eb26ed03ae963801e819f0064051ca4d16e5027e21f883c80a70e6c00c80050b8a02ec02940838032014e16b8b72805f0e6c00c80050cd61714028802f010619141cd8019000a17145b9801f0966014c1c68435013e028c4ac88f32506233c46c81a3104222149de83bf02b62604248912e81473674645409f8c8a03aa041c22907360064002866b0b8a01445b980a3019e4e8447988cf11b22084442809f252a0efc49b8083124d033e00c8b7301e6033c0f6945f0452053a067c01f019e028a079c39b00322dcc322800501d7171405d93c312c1033e21a8c3a81470e6c00c80050cd617140288b7300a600be9d0802f013f0e6c00c80511501014e32285c50966014c04f815f12f1027e32285c50d0606c4941815f21d1014e25985c501764f0c94181b112ad006600c8148805f4a5449e4019805e007c4638a67005e0e6c00f88c7013e065400c91d9086a028c9c8866f0b32078432280530d1217c45fe80cf0271014e9c888cf1042014a051ca2501e64e44256866f0736007c0c6859903c2028c34485f11a5e1d7c5a2879d019e04c448340a381e64e44256866f119a233c76488210d1e09240518b44803306542568113013e0e6c00f802f118e16640f0801927222d04075887b10fa3b244108053176a3204530405382722ff200cc195095a044c04f801f005e0064463866f031a197424e8775256606642f8805301d6220c4518689035f191453340eba93e45e2029c66f00a603ac3444199898a16fc2de8c250d9218bc31b858d270a0f6464d87c72472101439f82c300c2230408b8d0280a723347648052832b007c01788c7246619bc0ca91d914a61a2c017801f2466231c04f819523b210d45958a53119e24245e993cb0ebe487c52782f917710656089801f005e231c919866f14a219140ca4113813e0e6c00f802f118e16640f086051b1e1564089939116822ff40678a670273190c256866f11da04c609894c4819f007c0c68821105221f44898aab28aa106406741138736007c01788c72466363c529858b0c0a19bc0c6859903c22cac5e9848d0226241c4888ec90fda2e8452784b1048e04c676486b882274f2c90f875f21022ee204fc01f005e006446392330cde06342208099013e04c40898199095a2d040d78bfd0bfa17c410981a30d1e3b2409c41af895a233c46c8821121222148bc8bfd0c864ce4a338a66822711041c6829325e2445c9a280130226) (ReplayFast.packedGroup 6 0x17c4942901d01ee0dac2da8b7680eb068c0e28c1908362eda030cb050c8211fc03a40438cde287c5cd402b804e014c01585dd1581009e0218031004e4964789830f01024abc0668f3b02ee48741a386091e8a3c9c288852d2222211417084d880a7009c5ef4031804e010c0158031030e018402980c320a602d405c866f01be2fda05ccab914fa02e490f40c380a601840188043018619ac0c38bfd01bf12b490f80df122217c445185fc825312ac54640c38056018402980430062061c82980b505522b02030c02717ba014c013802b155a12b40308be313120de447f4061808600c40c39053003200ac0138053155a19ac23f86830e821f5473394ab014a2e9c05786d11d7a0204307820e80a7010c90e803197e6009c0298bd9014611fc0f08061025219bc01885f3143e2fba018d28501ee00c2030cbd900c22f5a029cbf300a6190423f80a3018604a60b1814e8187014c32080a30086009c0a480c3176a0564094895882b3190423f84ad0cde4a1480e928328a203dc1bc9401034610649794149a4b24abc0bb8b4b0063058c320847f095a4074941803106ea068c2da8b0080a7028c0138bdd004e12b4337847f0292014c0ac84d31f2a21eca5d8b6082b3009c1b58b6280a705247d784ad08fe4a1480e928301ee0dd40d181b100a62bd20a4c5f317ad0186256866f08fe17cc0309285203a4a0ca2880f706ea0dac0d181b108322bdc5b392f31755051625493d681bf487c393890718c23b2420c816e8173243c45092a8804f2f3c5a080a3014e009c4ca406183560106a1784b4804f2f3c02186ff08d239d40bb823924b6037c4a68027095a010405c814901ee43fa020c6ff08d239d40bb823901be12b4337814901ee2d2c1248ec910f60efc5b940278056010c4a6925b008239d40bb823901be01840138abf00322abc549876316aa3b92030c061169605120a4cf05028b004c040814482632f4c7848bc08087010c5e740f38c821fba062c215041a183c0cf404394ce010c05180f70c8a4e02057c1b702f5018e1d58ec68087010c03180c514a2018e0218063015e45ec4ca40af805604c4949893c80c7018c511892f014f029c7fd4043979e2d04051804313d62dca021c0a3008603cc2bd8a67168217c40a480af02b22ed48208bf282b312b420d8c0117bd02be00c8b8b015e3b1a0a4c019172e12b45ef8149180a032c40f8b011d9250b42da41498ae62ed2075c3ab0d15010e0758149095a05643228043145e256c511415981d60524068847d029f502480e414981d600ac0138a0716aa19b418f40eb814606bc256866f0d124a0c46c81a3110a034423e8fc528a2106421380ea826300ac54040f381e62f3a052c41b014903ce5a080a314ce03445f58481095a4b8c0b6881f10424fcc764887d06ea1a3c96d8fc503461064a0480eb96024bcc5da40d180322e5a057c4810c8a12b400c88cd119e23647648821110a1a3c11792db22f2068c0ad841911b62b9c58d40a380562af2013c0271511018e0158a0880a716d45da40479e32303a015c05321fa018c82481b50d02131c88a90911dea1dac604804700a602bc111801900ce053c068863500564f74805932710b6328c759829a805716340c585010b7e4b4c36a802b1fc1018e02380530d02131c05780190146018c84840afa4de01dc77e40a3829e02bc051805317e6011c341887903da144c3ea822d1d323a6c0de85c91be902be00c80a3008e1a0c05788790a261294263868101d502be00c80a317e619ac02386830be2424408d811d10f23d5430a80f31199028e051804700a600640ac860f09ea02bc2db931f230a402c098874b1fc23c8c18b8535192d04c62638223045a04c43d28148815f06f4203923919ae02ba0acd049029e028c28980470cb6131c3408223037a06ec0da923919ae034431a87570e9a13d42969091023652da0a7c60f008d05267e187a71fc104e67f08f4c826348e47fb914c8247196c2de85bf0b1e044e280838081e722d482487830cb6068c0de8fb70ba2335c280858320121702075d049044606ec0da840701a2415c23c863505fa3d547db85010b7e211c90a9327005700ac29640e9837a4b7a057c65b098e1a041118d2119a61d5c37880af01e9028e02380530032028a068c65b0c7614dc2b540a390be328c263868120923bd40da80a319a645a41cc80ae8147328c9ee87490e8e062c7ce8cba80c7028c06886050b1619fc0df85e700c6048c8eb853701521b5499340a38c0a162c33f81bf0bce130c7d380630236028a068c6050b1619fc0df85e720761bdc1118f7f0a6a3e748eb40cf86ce1a2a057c53704463b4477e80af0bda4c9a051cf55242d014e02380a300a62fca051cef5176a519402386b30af61b0c02880a3019e299c5a0821b095e0bd4796823317bd033e5a08bcf095e19ac533836b1165028ea328b72813f50f47e240838a6249e2029d29b022a04447aa81bf0c0a0fca023c053008e1a0c0418580808f011c3418053209206d42638681222a42442ce86971d7a060ca01870e808f1a0c0298047010741240da84c70d02445492a859d04460c8433180771a42210431d8f29245e21e203bc23900ee06d46388fb680ef130c323825302ee01dc317815880a7014c041898d013e4a4c59b409f94ba014e0418053013e028c60480c59302))))) (q (q (q (ReplayFast.packedGroup 6 0x313c23492f48037121c011839b0f9246dc9a091e9239a2c0400d8bb516822af412d83871c020c245fe40cb81021914011804f28ca0e6c08a81630196066c0828c3b08322af419a89f4820b1714341861302c60e6c4fa877d17d6059c6e9876317f9032e3e49341176a041455e4081822a299a027c023022a013c3e486831a4623a431c89f514ce2d040408bb5076605d2027c02328ca2af43418d230f9204543358a67009e2ed413b8b4102ea0ecc5ef8c05103e3b245e7868f095a032c0d18249160203dc2da41758f921a0c69184c50cd6058c0988bdf0cc22fac2d5875f0f5a1ec4399874b102e1f0c64d862f040104c63228394809f045453384870c8a1a0c6918023098a1f245e78c812686041441687830cba20849ea87c3009e08c43a387490c5e2d04063935f107e2f7c3998201193504169b38bea804704140c78023002204543e489f514ce2dcc5cb86451ed24f7c55e4105804600445cb8023022a03164fa8bb514ce020632281308047063c3e484bb24822e5c0c787c902ea463c24b8b730d862af425990d3168246dc580811514ce119c21c84bb248219ac12d80232326380c5fe818b03460a94007800701020312011d0d30f92463c5a0811514ce119c21c866b081e10343c181a3020a091c5f5882d1042008c0ad87e282eb1f240c786c316e61f2425d9241236e2e5c5808abd02ea2ed20c7c18f058204545e78a670323191400887c913ea23a45b98b970c7212aca048554826317dc098418f831e2ed43d08abd022a299c5b982c10f923e7c76488cd03222fac32e857b17be19a42878b410e8a128440b93210f650646322866b0be61a1a0c7cbcf022a299c5b987a1157a3204417886d10621fac0d884ab05821f24086818f17d63eb45cb810708360e1ca0483eb0c720d042a58bde831f06c432285f324cd041608292e282eb10740ba418b89661e4c10d82470fea4f820bac4b3050d052627081490b6505b600f89d70d06184c9c3819b13de05b46da414982ce05ac525413183520fda08ac11524b623a408a91e524b61f2430f41158f9246cc1604111885212ac59840b980c6014404fd2e914cd01c65048ec11461018e01e89f480c323a401ec07100c219bc0ba8027007a0bdc3228063092642ec91983490af637ec34588cf10423c1c5cd8e3d25c602d45f7860f1c25018e2bd807100c219bc0ba8027007a191434588cf00c612647838bfc80c7018404f819500e205d45e78063172d027e01e80270d36062c5e7817500c21914337868b119e20844668ec900e212b405c868f1d6210640d1815b172e2c041f1809e80c702e420d8ba900c62eda04fc131095a109c05c40719e7e009c01e82f723a601843378175013619140388195098a01bc34590ff119a233c46c80f71d92208443b88852426091c3a387490346027c0888b8916fe02e47588c810832056c7b18b9282234b8c5d78fc51781027e25082f70c1e19749af8f9d0f6a1c8439a850929de13a42c6861d0a862e32038c02704ee00f2030c027032200f2027c277098a128417b81490f661ec403e821f0e6a4cc490382b4807b00f40278174807b009c030803d157901860138061004e063c0ba8645013e2a9c848904924aa3bd433680f7022204540d18fb700ce2f1c2bd813f03562eec0388bc0813f2af40ba86451dea19b404f8bb481b7121c467930b11b100f624984bb09ba3d1c79f90d301364244824925502221b847db8067040e14b406d84f9007906ae7aa809b0c1e13ec3f19131007e0b9c22341998f6e17a20cac4b1095a2e8a0c8c6671579013e322804e80c30e6c0308abc831f018454a418b886a435a0c4c47d06de3f020bdc06d241105d653380271d7e3d6c8f2823712ce05d40bd8189135e2dd45b5942f1d8d06265b18be117aa20ac61e417b96e626bc5c5417594ce009c0c78abc829f190c3c984ad0cde087423e938127fe1a2c19e88cf11b21ff44848885212e0e8496d406f898a053c7bd827516961c8439a872f00de3ba20b9c43502e905be243935c819712b4065415f893e07920acc6490589026624f8098828b11f40a24157876e48fa0a7c0db06750526235863282730894283401583c20052008c39b002100161cd800481bf055c38e405583c2015206ac4c51e79030e1ad83fa81731204a7f40a38cbe0ff204cc2210b2101d637b86ea80c3199c0284053a51e448a025c60f09ea4f3c71e815b016a012c65d86c70271009e0138b408097183c65d9217008716343bd402ba5262662013c02b004e4a4c4ca402b8146009c2bd866f0c8a012a013c027005630a4533401b84f646ac307801a805700ac5a04031890e010a015cbeb0c7e009c00c8031092a028c337802b143e2f7c5cb866304723cac02084d701aa2fcc0ad81771e4e106421c82c5176900ae0158bfc806300ac01880d08057009c01580530d060182029c0532526299a030cf130f9e3324910405380562652021c63f02da010a018ca671e122ff2015c05300620064013877d097600ac911946d0e8221d40688bdf17d62c04393825b0ec639fa015c01900a600ac5cb405380622ff2021c66f07821a22018cf3f004d00ae5338f0917d5009e5e78b410146014c01383f11329009e02980310032009c015866f0086287c320847f0cde018403a8099287a4b6a04cc09908fe106420d8215176e) (ReplayFast.packedGroup 6 0x190c002803d0fd224ea062cb73000a00f45348abf132e19143f74081800a00a601389f480470eb415f40058102001401480cb00461f2434180c51a462e5c55e8a67093a014407a88e10c8a12043a3874917be176495380bf0b4a2092002c005010300a406587c90d06348c8b68abc800b00a40658023000a1f2434180c51a462e5c55e8a67093a3eb402880f523021d1c3a48bdf254e02fc3d7872118ba0204082810f26ed013e240906a805300a400290fc8053032c0628023172e007c3418d230f9218e401484ad16820de40278a67030a3574037c0b520f9013e065806e80531a0c0658d2300462e5c24e87c90cc21ec43b68f4f0e4200a431c8fad018a007c337810501f6299c0c28d5d016a542c5b983af0eca326c5f9937727aa1e0c0278ba2820b032c59540fb879209cc5ae83af26ed032e25d80cb0f92490400f40f9919a3b240a940cb80462e5a04cc47525c5020632092a928b235ea00dc41b0035017632f9356809f12c40d8946124cd008e01180050d06020469187c922da013c84880f7018a299c66e8b41253e02f4412880b026e0de45e7404f809e19ac04086831a461f24011916d14ce121c06280f50e8a131c42f86810736017431c84a105ee2f7c9b180f71c29017604080c50f921a0c691802322da299c3228b41179e0de47d188dc809f19ac04086831a461f24011916d14ce1914062804f0c7239dc5ef865d2312058c9f4404f81021a0c69187c9004645b453380f50e8a031400281ed16824a7c40f884f16e62f3c17a84ab25f1008e02e84c501f2020455e80c50d06348c3e48bcf095a3fec764887b00462c040278b4105ee301c04c404f8102031455e8bcf095a1a0c69180f906f2013a02ec7c901022af406280cb17e63e945e78b73176a11f402e40cb81f2020455e80c50d06348c3e480cb0c722f7c4748641179e2dcca838a41016a1eac0b140cb810200140f686831a4603e41148abd018a1f245e7810701962ed207cc08114ce00143418abd1a461f2403786390b0101be32280c5179e2d0407f806e818b00144ca40819e7e1f2404080c5260e2d02062c005132a1f2407c8105176a0e1c04080f50e8e4ccc533885f253e208c4108867119e03145f98c09299a27d400e841f074a1d7c3228bfd24a235ec5f585f10b164052062c005132a1f24082839b01024ccc533885f0d0212ec2e2866b018a335c1e493dd201217c42f9911500122fac7aa8d0a81f31f24040933314ce00144ca80f50e8a2dcc0828bb501f24c145a040f9895e0e1c243821b253e02f417a836d103e20948dd884f109a188c3ca879707460d3418c80f701f203ec14485b704ba068c0a541058f9202049998a671dea3e944fa8bf30bee19aca2340cb96822dcc53382f518ce0db460e922117be33f4363872d1cd5020679f8abd0102032c4fa8005132a33742fb80550cde1f24a238a6719ee056c9fc8bb506962c046178b7306864f4a065c0810976001455e8cdd0f9204149e98439102a2ed453380cb190104160028995157a1a0c5b98d570196425453340cb905a20840028995073619148c492e317d6012c5ef4081800a265455e866f09761f245a080cb13ea0204533810d17e6069c2fb810516020d2c5da84b11616540c933878310621864a3987eb01fe5132086c66f0f923e9433e8bb51d021f0a082c005132a01cc21581a70bee07e40c9881a810300144ca866f0f924a7c40f8ec91f422ed47d2808117e5032e25d87c90196205453340cb96822af43e480cb236e2c02065c005132a19141bb80ff11b902062fb83c880df0de446e405d88360ea2027d33d20f9008e23e842706f6133200dc47d24d100163e4801b009e00145cb804f00461f2425d8815236e01bc02e89f514ce19f45da92b10f860e1c20f881f0f0621a48548abd292241245b981a303d1001691480048047008c927804e80470e6c011844b00bb1f247d2806e8047008c79f804e8047013c21c841907361f245808bb509760e1c982881509c62d04533847b04b61914037867d0f86008c0b7815b17d6162c30288f500ba418c7de8521108e16fa037c01b17e5013e00d86831a462fcc027806f01962e5a037cbcf0f921a0c691804f0c722d0423f801b17e63e945da84a90cfa0e6c1c3841b022a299c10d864500de27d42248191061a4ac498e84c50fda0c4c18387c308c6020467d406f979e0454533801b17e6013c92a8abd0f923e945da841b0d06348c31c8b410cc219f414c8b73098a13c43e18beb010222e2027c01b17e619f43418d230f922f7c474806f14ce013c5cb800514224d24262874716821f0ca66839718b9013e5e787c90d06348c474806f14ce120400d8bf324aa2af45ef8fa5176a12a433e83870836013c5b99349098a24843a387c31682533462e8c030b960c4c0b78bea81970ebc00240818e661cb4a66406fa3ca187a027c4ab1f3e14c4287810d105e3b24253886d10f61e0c266834107d9008e96b93ce8037006c0278023003e2e5a011c01b004648cc5cb404f80361f243418d23172e007c7d68beb02c6008c3418d2300362e5c0378b41093a045453387c90cd6519455e813117be00a433087650f622ed43b684b10362326c3d18e828037008c0279465098a171404080cb003643343228023022a1f244fa80c5157a069c95883f9103e2c0476492fd0526)) (q (ReplayFast.packedGroup 6 0x12241ab807908521a04110858b1efe14dc301804480f3190c002805500562f0403d88cf12121e743af91d680a701c4340800500622ff41ab84890c86010402a81e100561a0c0298bf30cd617dc03c88cd119e234446c88b512122074442879f0f3a1c843af804b0852044426a80b710f21e0c5f586630442042c0fb863b0b06163c2e881a30702048c0728d04816f42ac4b4407180622ff402584290cda02dc00288d9110a01c2040c4ad0251014e01580050d0615b40b24045844619f47bf824127de3d340ad875f0ffd0106022803103c200ac3418bfd008210a4002839b21410116018800502e90106002835700aa00ac5288bc125d247545e3403193ea02040188005007a043c5f98041008a014c87e4071882a2af2029d51117d5012e0158bce808b00c4002803d0102043c5f9866b008a26545338643000a014c5ef4045808a0014018864300e2012c03d93fd11b228244428fc51dea291a025c071008a0014018803d0102043c5f9804117d6012c0188005005612243218683018a21e406588cf01b6208448484a9279e08c43cf879d02b602d4390875f191249f427f8c971769032e002807a818b00146254071808a012c0028031007a02040878bf3008212243218931131a01c449e8681018a233c06d8821121212a49e782310f3e1e744bc815b016a1c843af81bd015e044c93e40c58cd602de321810c80e30014335864301d501160028031005600f4040810f17e60104335864307362f044c08a5100a601145dd404b800a00f4040839b018a1a042638071016e00c4002803d0102043c5f9866b0c86012c06580d11462014c5b240cb806200144c4893112d212ac06d8ec6809702dc0028031007a02040878bf301960344518800500822db4321804a81a312ac1b988fe819700143358643126225a425580db0d15031605b8005006200f4040810f17e601040628f5b16da26340508ab0818b02dc0188005007a03140658005151645ec51840cb81422af2062c005127a053c4b440b7800a00c4015803d0102043c5f98041178202dc7ad8a50816f001401e80310102043c0158005007a2fcc0208bc1130219ac32180531776012e1cd8045818a01ea018c08113f2001401e810f17e60e6c0188045133202dc5bb8e5129e629ac75a88cf10424b8c8c4804b17dd02de23e80050aee220c45184b517de3d6c002847d0aee21f4410839b29e629ac204804b80962f8a038ced7093e032a022c031000a00f44cc8ac122f629ac02286410c7e2f8ca888bee808b00149fe403197a600ae0028071005601840188045172e02dc015800500c2488c533803100e200ac002806101c20bdc24983330e423f3c3228487256233e45fe40319e7e00c4002802b00c2488c01e89f517fa03e409840b7800a018c015c071016e3cfc015909901a100ae038802b01a2043c5f9866b000a22c434588cf01aa124c7838a3a81ab00ac5cd40d1805600c600280d080573cfc018800501aa0154082807103c21a04111839b097600ac2498cdd05ee01f497485f70c2a233c48480f30c8612241ab879d0f3e29743af87211e42039c06b811501be3abc2a7411587260a0a079c00500aa03cc082d0910cc61f7c824402b81aa015407c8bf3022a0014535802b168903e6002809e81ab1a0c040909501023374018807109260414335807109260e6c00294f30d16233c48480d509123c1c3cf89a30e423c8407393dc81ab0bdc82d84930d0227e477a8f012092424485d8ce7160a080c06a8d3c8063054c0b78031132a03e45f98abd0cfa088400280550cde2ff432183570d162fac46680ff02f23dfc45484b10a5e15d453b8bb481f300142fb8615157a069c2fb866b092a01c446688d101f23b2440e81cb1cca2c020baca6725d22fca0b7c03100aa05bc5f9811517f905be002809f006343f40188ebf010100c601881538f9e125c8df8070806300c44fa8071000a009c249810594b233740a588cf000a26540828a66829719ac086c0050d1504164108f0723122f82018c071000a00c40d081050926337433589a30d16233c78389f8820b00c400283ba80632af4018807081f74c4c1498d4681d30bdc2d04031800a009c66e839b0062058ca798a6704be012a018c005004e337433584930062190c2e9868880630e6c0028a690c8a00c44798bed018b233c410804a8173001400c8027137a27544d38c67123901c679f80c503c200445cb8071018a0154074922314cd01c60628bfd00e201540028f09021a2fca038c0e900e200140628055244602e2038c0c501f60154074922300e103ee06280e9000a015491180f281d3031402a84bb01d21a0402886dd01f60414098cbf3022b299c0028357021b47545f54105800a031407480510976015434086dd013d03ee25d80c500aa03a434086dd00a229ac002864504be4ac2079d2e914d503a65fe8643000a26545b987ef157901c6321800525d201c2062c9f5018a01441cd8081092612ec002803d1dea032e82481b50d024454848822303fa461423c87e70d4e03a2062c9f5010203145b98c291d7e2f6425d8005007a043c5f980cb01e600140b193c3157903ce6148ebf17b2001401e810f17e619ac4ac8689119e242477f800520a9032e75f80cb000a2afc0798be08197001401e8998818b2dcc06280cb157a190c00287ee8197) (q (ReplayFast.packedGroup 6 0x12e7648ba301fe336201ec01f002a26540288bcf00a6061c3068f5b223e012c01e8b4116022f7c213802a80a72f3c0288995003e473c0298abd17d62d0425687630c920de477240538cf2005425e91cf0cb21714110849f05ee283c4138ebf1f0a003c2cb863b22a64ae201ec23b08d249bc05784bd047200f43db87f880a3007c0138bfc809710ec3464041800a2bfa015c3790e4e030422d921e802b005400f925f169a007c8da801f0b8a010400f80150096014400f925f002a00ac54a4051a4be2e22025c01f24be00544b8404588ca338a00ac5c5002a007c020d049036a131c84886590cf6088477e8cd324de02c431d922f0d4e165a014cc3d121a219c3b19509122622140c48489076a09644a78c5512ed005655e8995006212b43398029002a122402081870c1a3d6c937911f0e3602d43e484d310f62204764880b048e05ec09d4041932a00543cc839b0efa2dcc5f580fd0ec63972014c0051576001400a8031150e132424487990f260e6c10e8041030e00640928b7101fe0dcc0148c8b08322ecc41688310982202c0228b3f05ea4cd414283a1073a0e7c3c48d870d9e3622022c49f00ba02d489d4041800a1e641cd82f30efa00640028b7101fa0dcc6d3403da4de08ec0c380af10820704107805b109500c600f91b5179d00a61b984ab19a2322a00ac01500522dda00ac029158200c400a847d0052007c0e980810ce636bc64581070f9220c442880fd176e19e426087c50e8a0e8c8c594c3168900c64cc80298052007a015c0fd1f0100a61cd80278f9a009a00cc0051325005600c849523e2005200ccbd3003200142c38bcc804f3c4c90e8c1d24421b1c33282210cf24a848a3877f174a3ecc056948e803f00145fc4019803e006400ad1b5002900668f98018803f2f4c00e8611186500760028bca80331f3c30f4015800a2fea008c46504a5000e17b8499000642f2002c02b000a1a0c00884c5003a00647bd801f09320bdc01e810f002a009c01480050056004400e8019098a3dec00f803d19ba009c00a8bb500622f3c0228ebf132a010403d8abe808300148cf40318932233446780411d9224241348f8b18d632043908ee0804f004400e8005003213147bd801f002a00ac01e8cdd05ee126401882231ca204bc66d804b004e233446788d9104221dc4428bb500a226544718b0080a325fc5278bb90c8a02fc2a29077298e2efa018c005003a006400f8011098a3dec00a802b007a33740188bb50082011475f856902c60af2022c0450295012e8a4814a8083236444288cd1d923204552893b11c629ca014c22319b600a2018c2f7093213141348ef1004e31ac95c827d19b500a63ea887926a603d2013c49904d2301c8268c6a802b126421a815502e60e3486f91170abd00460028015007a004400ec01d172d005600e8051004e005454a8027002a012c00e8b7300a619bc0138015000a0154025801d16e600a40188daf08fe2c72018c027003a00544b74027803a10bc00e8b7300960014013803100823afc4ca917b014229a2029c97101422e6a020cb73004e33740208943029501065b9802719ba23347648c8b132900c600e8b730096009c0148040804f19bc0028019004e26f4371891c805300745b980530c8a00a475f8a388053191466e866f000a00a42b493d9099600c40a3405399ba00745b9804b095600145cb856902c6040a020c041008b19045ef4041803a01445b980b919ba2c1c0a540319eb2355a014c0051d7e006200ec005003a00c4014804b0082299c322808525d2382c55e80b717e501060148005003a45bc5338beb256217e40484029806200140144031800a00740158031008210a4022899514ce2d043228ce0808b00c4002801d013e3372020c00514a226049748cdd017500c6002801d00aa00c4025842900823afc5a0899506f2135444188a3008a2af446f889917e501164398994808300740258429000a00c45f589950bf201045a08379011d01062fc816b0852015477c866d0ebe011200ec00500c60072014c06124b600c200ec0050052012c23e8031003a014c00284a10e72265453386451d6a233c46c8821110a38f42bb91c6803b014c038806f000a00745f9866b0082009c4e289252522268a020c02b013211f400e8bf3229200c432e839b000a052c46788d9104222147e289950aee010426a90ab00f22ed2020c39b0832109c0209035175201e45b24099803a2fcc3359149000a29444c080cf177501c6037839b00560014029916f00e202640648027138a24944d18ce1209203140e88328819300c466e8ef90ebe2fac53381630b5502660298098818b05b44d14099803a2fcc3358beb14ce058c04c40419462291c0208a1880e300144f28a511782009c9718cdd10420ef2029c05300df01bc025800514ce312c4ca406f8062001402580c51d7e009c03889ad124a3c4c256806e818b012c0028bdf132a2af432093fc816f1c1c5a3407985ee416c25084c70446424409c8f85023a41343da8835259101c649183791385014e2ce8030808b18fc23e80051d0a5144467845910ca4cea020c57101f50076002801d021e009a018c005006201540208bfd06ae01c4022856d17d50116018804117fa1224002835700e2014c03c864300561a0c087908b008a263459b8baf06f20322022c00500aa) (ReplayFast.packedGroup 6 0x6e0d2801b0c420d12047c13b1d7208aa045ce3b1a9207bc6db4089985a007a040c1f30101021633d865902a202b44854083985a01d2002c0050fe1020600285fe80f700145864079800a2e12038c00515c9014e0028aca809b0014577403388460694256837301fa357a012c60b0b7d008618283dd055e0a4c4319313004201dc03c803300f630844fa804d06620bac1768b6f112a1b1c29385230a360504012840301063f2400081d70b8a014c6d880710102311c2ea8e1680e3383436c8e0880a7396c7038e43053a36d2012c8950d563644363871508ce0ce41ee805317e601c4042828d0db602246e18e6f004a3a2a044c5c90bea37b46238dea810b0a347468dc103ce37ba038c085011201c47534089843220dc444808b0b9202246d5408b9d5205c473d40898b9231146fe40859b8a37c40f38e8e8103393c720829d1b65013603d8c210066218c9898293004201e403b849308ce11dc17b832704da351c172804d10961e2464d404da13a12f42018083010201345a585810cee0214348875d193502160268b4b15a61602040c05f0772075c7e4857f1a461f54040408382360732040c05f03ae3f240958e631b7a353c71a8e6710b2394a03dd3130526008403d4033a6260a4c010803300f7221c035833105ce351a019c8632626008403b829300f201ec24f849305ee3bc419c8c21032e3f240a0857f0066348c3ea83271cc6353c7108e670d5a3f4203dc11902360b8c2c0407984d6025c01940719ba23aac14e8e78806701e41984021806612f424f82f704423e1406e931310c6326c0af8fe704da00843608b6e8067218c09f829300f60c94431808105d210ec24c849300661f246918051268e41247074033860a218c989807b0926126419583250526020417682e90066106423d80b514ce2ff432893c5095a26545ef93130e8a218c07b8b97157a3c245f584551c2900ce528801f1fda00cc01b843b010211ac84e82930e1a0f7433c87471936325c0388653257d01c60a490690efa01c46e38dd51a6e36fc6eb86b70dca0a42040c0a9027a4c2203dd31310c60a4c17b807b022e142a03dc0a901da4c3c7f69309106a09ac03cc8950d820bb203bc2f7264a3bea03ac6591dc6004a038c19b20d21df46e7406f8a1a4122035c6c11129018e0318a0d0182284a031c0bd017e2b1a028c4c522ed011632c8c6c804f00545f9929b008a4a62009c01517e649540098027003e00545f986070cee196434a800d03c2025404e85290af2146c291807921ea1d043be86d307d2111c7998f2700a217ac016899500aa018c5cb83a71c0101463db83012999004e0098027003e00545f986070cee196434a87c9001a15e403c8ce308f6265402a807b1b420142029c4c51a321e3c2774013803e15e4009402b8cea1efa009c027003e00545f986070cee196434a87c9001a01e403880750832004c0d181ff1216135c05a847b005626540288675183101465608aad0c9a2a02009c00d003e1964084801517e6181c33b8695098a0184107818300a2004c029806f00d60d8a029c1830cb2042400a8bf30c0e088402982350b4d01d6006801f0cb2009c00a8bf30c0e19dc03c80710212131410a8217038a01dc03a407b995a00aa03ac12d132901c60f6807100e901be00a8bf30cee181c006820f0306088411a806e80f3061c2c58c51014614542f240778cb200545f9800d0442060c11a8f4308e101ae03586350165014e3c78053250e2c5a03ac77d0e821bf44af8e9c80ab01545e74071875a3632037d3b301de02ac7ff4063800a3a4c74a8e911b923f542d185fa801b00a46ba801517e6302424f800d05ee12dc924924723d235647b880d31e76018c074806b8cfa0662031c01517e60176303801e801b00a46ba801517e6302400f8607141e070c8fa801517e6070c007800d1e8a14440448f27024a0172030c1770372083a02ed0a700d5016e8bf8456805300a417b801f002a2fcc33b8607141e127c00a8bf30386003c11084c500a63ffa028c1c3001e00347a285111e4e1e3c04584468053127c00f823b00a200545f98a0f0386003c0068df903c21d540148053024a14440448f2709b2111c17082d900b642ac1d68d331b3e368c1f38da480b71df48348a851b2d014e3c78f448053007c00a8bf30cee1964303869500a2127c26b815b0f92283c007800d1bf208ec7a28f270f1e1064029896f12d22634014899880a725b44c1897d02b225d2028c01517e6007c507849f0cb237e475f823b104e19dc30385632182003400a8bf3044214ec7a28511011201d4296880f0ead005600a804ba4be007a00ac015172d009e013801e807b19ec60f402b97a62cac5dd90690105005600a87c9003e184488f4015803e46d401e802b047611ec00a8bcf157a19cc0528bb4802b007c9378f5b0c1a061c01380150b8a01dca74825527ba40c40468037226216fc4738c8c8057007c33c8027007a196400a8bfd009601440298baf131a2ac420d8e5100ee2cdc0158bd680a730f44898885132a2af4728807700a6051402ac3791681014e592864d17510146244867300a202945d740518ce608742448793044216143248c3d120e244c43088850a5e18ec06f8457132a543c0528b248097007c01e802717fa00544c08bc1187a241c0258aa71ca201dc595864d1775)))) (q (q (ReplayFast.packedGroup 6 0x22400c802d020e127c66f80b926e6010a083c019005a02241b484530e82257c6a44059820e016441380ab1e2627d4044874112be113c0628e3a820f016441380ab005a3c4c4fa8089000603ae3a08d3f1c5a01cc0644059811227d402680ab0032000c76f405781120312016c05700b200b4879890a80af19ec78f825300ae119487c401d8112007205dc653003d02a6349801e813700dc4ca4093889e35b2046cb8f02d228f2041c64f180a46b404d406780ce22fc046407b8caa505a038c2f7097a0d642d4405188ca22f2021c01b00862bac20f8ae08087406c038403f803e00fc02191191601010e00f8043233501267e4819e8087007c8e5801f007a014402184430056007c25b92431dfe1df4024803d000204ac6a58781026640447f38d728087110c0158043003e12dc9218eff025601ec041877d1a961e0409992ef1ae5020e00f803d00a101ee00f84b7007a0124028c6530149012600f92431dfe039a021c01f096e490c77f812b185212548de919503062124006877d249200ac073812b0f0215e47fc403d8c22007a001cb0106f62f3a000c001000600de8558bce804b04ac56d8108800700040818b7306da2d02000c01f09864a6401282f701fa00f4001826b01260abca74811b0cf6094c12a91cf044618442bc8c790152301c59680010266010c3be80e71c9e35cc02494b5006e36e405d8e4718d2396a021c6110ca63d5427d85bb008616fa000cbf31a8635142e380012472402429d8d4b0eae194c07340258006009401fc7d1236d009601e80030126002c261929929d209548e7867b0106088c0468025268a18442bc8c79186601ec25281d50d2218ec075835505fe328c3ab922f0e1644c2012c4c3253200f4a7491cf04460a5c1ad835101ea328c7ba879120ba1d6423c87cd0949000e01e800b29d2046c261929904aa473c33d822302ae15e403d80030e9a37fc7c386a109fa335c02886910c76165c7aa8024800700fc8e784c325321844a74811b007a002ca5b8255011a14b401b803b042e111c001805481d316bc567837915e100fe261803d001653a408d867b04a64a648e78083025618442bc94b7239603c401f80e9077211a48e1403f9dfe465c290803f03fe466a074c12b01e2490c3a0852d184a00ec18881072386136c0748322813b027401540c184ce030475085cf1d4903062e480c0822b350471b81eb1bbd005632c801523ba2fca087c999131224c44c691b912c1042e3e68638818f0acc8d790208137031c39385468057080c00f802b08724fec21f809b172e2fcc55e8b01176a48143c194c88137007c015820b0406029428d8629285500ae015820320922af2043c227044a52da03ac679003d00ae04d8995003e01d40158bf3010e15e4036811517bd021e339806d149e12b450b837b01fe2352015c075003e080c10584190216043c3e4808714a200ac1bd8a16810f15e403680871776045605f80ff026a201c4048ec91042044e0be8cc0810f043c3e4808725b9043e33b90170a3640a2085c09b132901d600f80750412050c485410995e204244ca406b821601aa07ecf6b01f902a622080a8818b0784218409982ee0262041c12b0105030e095807481630e2400f4091898a030a03dc0b10595014e21680338852108c56f401b86fe03144da4005800a01ec1b78052802f2f3c211811516e6044c5e7801b17fa043c3e4811516e600cc533879301222e5c0f08017022e208408c401796e6007c33c8bcf07ba005c22682dd1a2e2c0208cc82d1f3d045e5fe8651003e4e6405a80b31de1045600d8bfd0066299c3288bcf0f26043c3e48091172e007c2418423034a12c426280510f0619d47d0882d105e3b24410886d10f64e641f784cd016a0e1408a84771dd1045600f8b4100aa30142be899480672f3c00d8bfd021e1f2400f848308460694258803316e601443c186751f4220bc764886d10f60fbc266838508ae028602a80ac8067108c00f8033132a47f40894091814202445b9410f890619d462c401b803612745e7801f0f9a043c056411385322d0200dcbcf172e04440488b73003642ac0564091803e01443c1809082231f3400f410f803e154c0198b72821b138c25b812482171ba483c84a1209a1d4c3d8410986f60dc45ad4107842e07744fa41059866007a03cc20f00f1040e8e5801e81fb427c846835c81f701cc02040a1870e12b4214847d014103e60ae8e7281e716142988671063903be05f816081732fa42228d4080f302e44fa4071884a2de2026c04d085a10ac03c404d809a10a4038404f895a013a075c0df0f0900a68fe925f005103a603291871ec24f5491340e7972e03965fe876317d50386303820e80bf412402f909081b73c6c1d240d581aa2c1206bc657003d035657d876315d10346a64801e819f1394065c7d1003d03265ef8acd0e4e2c0a057c167015d03161bf901b13a503061668ea2817702ec70686bb1c0902ee35f86bd1c8d02e63a780b903c607c46f140b99a8a079c69c40b789023252059c67908de0bdc17d90ad22ed02be0b58a5a815b2654055c57f003d02a601e94e9012607ea052c67907bd028e2c5859303390286121801a813f19dc303859a808b126c8c88045212252d48244099a9ba19ec32c830f03061a5ca5840979f1e410ca6440958ca6139a048c6751615) (ReplayFast.packedGroup 6 0x2be473694fc805319446268825114203bc5ef402794ba00963b1816b07361df40038adc80471c845ef8a671682301441288a101dd0036240800c8037001c4fa401580ea522a008c0a92271003e2fa8bea801b123c5e94009871a115a003c03d004e00240088015001a01d404c902f019600b402980d1014a040c272900119ae02ec00780ab181a03c42218057000e461c06e803f056e038200ac0cb0012004429684e5087212ec02d809708d203f2008c0d10012003466b80cb236e41ba006c439019d0026012809f00ba002405d801b0b161464290800d29121d4403b4009815600b40128529019e10fc2218439002a002400e806f0e4a027c026801101aa008c02984bb00b637fc0288d1a8047040c7f680c9005100460128529019e10fc2218439002a00247738725003a027c6048023099e03dc0818fed0dfa011c008803f1a550056377812705564d940664009804a033c221843f0012040c8cb80cb003a017400a80c101e2148414040238046014402d402980c63612012c025004f033c221802a804b00a402e8027185201840128072804f00bc0558027087e03a404f89710196040c032810e805f009c21f8443005243ec01f8e0103c234fc71583e70a2a389a014c043007600bc0668027013e01742968439088610fc01491d101563cdc081919d099e2542021c0ab005e009c21c802d0076033404f8443087e00a48e88c0900921e0201dc0270872110c21f8029013e03540138439088601742968f371a7900be02e802e804f40bc013805d042a085c016814d033e00ec017c52d0bc60342013c05d01760292012c03b019600b4a02401b8086063449c8025003610fc76c802f0a4602bc063807921a6009a03cc43f0922516c013d14f1c65006e055801a804b01e404e8210803726540218939031a006c21a8ed9010e148c2948081004a0d6401340819c5236b47118e2b0102389200dc043009624e400e8003017601d400d87c901c72ed45e784a901c500ce00280ab01520054824913910be011446493470065041e0838931020228c2083ca25126229445648a3081f710a451d40eb89524572031c063129101269658048815f02ec0c0950c80df43246c892a100dd0236057808c81d3003c02e80a481c72f3c4ca8bdf20da299a053c0a71681038606480631b05008e01181ac81bf03bc44f88a71d9220a408940c78b16031a06ec10f12e1030606085191eb900a603280cb088d007e014801e81b3534c00f40d3a18a007a066c0e1003d005600a801e818f42d400f40a5814a007a03dc07b003d0316085801e818753b400f4085810a007a04fc09f003d02ce059801e812b025400f40c1a3ba007a04bc097003d0116022801e8173030c00f40b5965a007a058c567003d028e48a801e8133166c00f4093879a007a048d417003d022e88f801e80fb509c00f4077a6b2007a039d1bd003d01c69fd801e80df4f8c00f406995a6007a032d1b1003d016e8e1801e80b3242c00f40579fe2007a029cf8f003d013633b801e8087183400f40418c16007a01cc7d3003d00762bc801e80371a5400f400f8caa007a006d2d30b71002e00f8659093e135c00f800b093e0bdc00684bd1a2a1142006c0390016007415586a500b5002e00f91fd001a0104744802d0072007414f801b088a0194034800b093e08843058bf3009a0302005c01f093e196426b801f003a47f4006800b000e01a40328e8901461804a15400b803e114400f8039003a47f4006849f0442002c007859302fe053402180710555010e00f86770df21bec2f74039803e127c32c84d7003e00e4110849f00fa131433c8553003a0a5414982f71a2a48aca7b80770bc100e600f8221093e01f433c801d0526024467b922b0bc1007600f91fd001a27d400f91fd001a00e4016844906520074021849f0ace088433c807d022a037c0ec8407197e3d7a026d22b00f9007600f849f0cb208f406991fd001a135c17b85670c163a240908d7e8037007400d4043803e127c8fe82f70ace196411e91e31afd010600f849f240500e601c801f093e154a01cc01f093e196426b8039003e0104071882680833afc00f91fd001a00b4227801f093e196411e80d304420bdc25e91fd001a0d7c1ae8ed3213a104c03887b70f7616b434a40399d7e0082019c2e905e200e4931402da36a007a014c06f2121009e07489948033131c0584011802238046b28d53059e4b946c0401185aa0aec1638d791ac64b946be400da4be0032002c01f0af20224002801f005219ec32c80270132242c26b80d9019a3edc0084005803e01144fa8089000a000c00c8445018a388a00cc9f5000a0064095802d0112000c25f8cdf21e203aa00ec05300850066044800500b227d40268019088a01040398d4104c6424200cc9f501120134002812b00b2006400e80fb1a810076131929721e50066044844e800b00144fa8089089e015c711400580b20074002801912a202d404482c705a200cc071809280670b441638915088a0e0c7738e02800b007403680590112037406c901f000a196448a84450066036448a9465018e033432c867b01ba27d423284a3046a349468785510192022a019c7fb09ad0016a328004803b01644fa80b901ba51940198005800a0072019c0dd203e0364a328089122a050c2228d41018e00cc02140b993ea)) (q (ReplayFast.packedGroup 5 0x35c0178a51134628ec07d851d00d6291c3a38043004620fa003c00700170014533400780021f2407a885f007e11ec02580a10f06035c017800313ea2d045f586710c9603e4792800a800b001c00280010f9201f404480132092011442f801f2122017c9a38011038e102c00b80590146210481892fa802f007c044852700650046003805f00021f2407a904900fa004c00185c503b650340424007957a01bc009802d179e27d400b84ad176a000c00087c900d21e0c615804117d5000e02a8bf30006001c00087c913ea00b40088abd009a019489c8b9700f60092008c0010f9200b4018874517fa299c24780530011000e5f980010f923e945da800314ce004c008803713e9000e02a80010f922fcc7d28bb5001a2f3c5fe8651003a00e45ef8abd0a6200d402e925501062084390879b13ea2d0443e80db016601cc5cb8d4d0005015679f805517e501ce24080ea80ab041400087c922720152008c01100f9015655e801d00732f3c02a882d104200043e48bdf0072299c00989f5002e28aa037c0010f92022a02ec035235a0172012c0250159008e01180ac80d702ac083406381be02b2030d07d0159000e00180ac80bb03bc056405b811e02b202bd2ff015901567fd80ac80a73314056404f9c2a02b201ed06b015900e681a80ac806b1764056403180ea3e32015c0bd015900a607f80ac804f04dc056402181563ada005c8dd0159000600080ab015a008455e80ff00162f3c01c8497021a366a005c0ad004e0084000800b157a2f7c06280a6804f02b401880210002128c264802b13ea2af400b80931769008605680010042044401e80551c69008606180018002002600e8bde800302b4055853d001227d4003802b00423bd400080e280432f3c005c0ad14ce013c55e4009804200d45fe802d0052009c0058009176a00de00b8abc804f02b40138037015900a60568021005a2ff401a80b1005200de4658b40806b2ff405680ab16e619345a0802d003e2f3c04d811f15790086056802117fa19345338b73168202fc0808cb5020600da010cbfd015a02ac533853d1fa6448c8d4872110422d0443e82f700422f3c24990bb1e4200d41fa832f01da3fd47e385a705b2461a010c0ad12363c3c5da80211601014603a80cb0129013606590d08097131c05a404981762702023c62900d5010e08883b2807f035c7c8403d81ae39da01dc0d7289d00be01e80908057001c05c40138156012c0038012805302c4013c64d165500961cd8025011a1df4003819b01ce36e2012c39b0efa001c0cd8025004e19440b3802927da03947bc87c917be02fc6b3802b01b621c45d6402b8156) (q (ReplayFast.packedGroup 3 0x1fac00391db0011001e06c8001800a00043e48a6700162af400e8bdf000e014c01e8745002a0652003c005000e0034533400b803a00043e4800701ea1d14263800514ce000c5ef800d0ce23e6c0274007800e2af400580010f92004431c803b0e42018c5ef40118142002c5e78b41095a00ac030400781ae00043e4802f003227d45cb801102ce001c00087c901ea217c01f847b0096028400c84c700061714033800501ae00bc020801d00422f3c05b822b00b610a422c8825104601b44058867004e4cec07b875f049e034c024807f008e1b242964011800e012c05080010f92217c3c180f50de21d1400c8003000a) (ReplayFast.packedGroup 1 0x23cfc00e8001000e01c40d18bdf0006006c00280d10f0601445fe8a6717d6003c10d80f2800f2af40018001003619cc01480571062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34179 : (runProg 6 (evenMask 217) (s34179,get4 s34179 0) p34179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  intro h16 h56 h60 h80 h88 h100 h103 h104 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u17 := (R (R (R (R Z4709 u56 56) u60 60) u120 120) u124 124)
  have u81 := (R (R (R (R Z4710 u56 56) u60 60) u120 120) u124 124)
  have u33 := (R (R (R (R Z4711 u56 56) u60 60) u120 120) u124 124)
  have u97 := (R (R (R (R Z4712 u56 56) u60 60) u120 120) u124 124)
  have u39 := (R (R (R (R (R Z5832 u56 56) u60 60) u103 103) u120 120) u124 124)
  have good : Claims4 f s34179 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z595,Z5064,Z595,Z595⟩,⟨Z1395,Z5879,Z1395,Z1395⟩,⟨Z2269,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2269,Z2269⟩⟩,⟨⟨Z172,Z3617,Z172,Z172⟩,⟨(R Z933 u81 81),(R (R Z5219 u60 60) u124 124),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u29 Z1503 29),Z6218,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z7567 u88 88),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u39 Z310 39),Z3861,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1088 93),(R (R (R (R Z5412 u56 56) u60 60) u120 120) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1756,Z6542,Z1756,Z1756⟩,(R (R Z2650 u56 56) u60 60)⟩,⟨⟨Z495,(R (R Z4856 u60 60) u124 124),Z495,Z495⟩,⟨(R Z1225 u56 56),Z5601,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),(R Z6976 u88 88),(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,(R Z2998 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z5095,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1418,Z6002,Z1418,Z1418⟩,⟨(R u45 Z2304 45),(R (R Z7422 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z194,Z3672,Z194,Z194⟩,⟨Z980,Z5261,Z980,Z980⟩,⟨(R u93 Z1535 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),Z7698,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4745,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1128,Z5443,Z1128,Z1128⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6662,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,Z2734⟩,⟨⟨Z511,(R (R Z4917 u56 56) u120 120),Z511,Z511⟩,⟨Z1311,(R (R Z5659 u56 56) u120 120),Z1311,Z1311⟩,⟨Z2150,(R Z7095 u88 88),Z2150,Z2150⟩,Z3183⟩⟩,⟨⟨⟨Z88,Z3498,Z88,Z88⟩,⟨Z724,Z5129,Z724,Z724⟩,⟨Z1453,Z6074,Z1453,Z1453⟩,⟨(R u45 Z2331 45),(R (R Z7444 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z263,Z3733,Z263,Z263⟩,⟨Z998,(R (R Z5310 u60 60) u124 124),Z998,Z998⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6362,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2549 113)⟩,⟨⟨(R u104 Z386 104),Z4784,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1155,(R (R (R (R Z5503 u56 56) u60 60) u120 120) u124 124),Z1155,Z1155⟩,⟨Z1943,(R (R Z6782 u16 16) u80 80),Z1943,Z1943⟩,(R Z2784 u120 120)⟩,⟨⟨Z546,Z4957,Z546,Z546⟩,⟨Z1343,(R (R Z5735 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2187,Z7218,Z2187,Z2187⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3553,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z905 u17 17),(R (R Z5179 u56 56) u120 120),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u29 Z1477 29),Z6134,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2363 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z289,Z3794,Z289,Z289⟩,⟨Z1024,Z5341,Z1024,Z1024⟩,⟨(R Z1655 u80 80),Z6442,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2588 49)⟩,⟨⟨Z465,(R (R Z4810 u60 60) u124 124),Z465,Z465⟩,⟨(R Z1197 u88 88),Z5552,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1968,(R (R Z6886 u16 16) u80 80),Z1968,Z1968⟩,Z2952⟩,⟨⟨Z565,Z5006,Z565,Z565⟩,⟨Z1368,(R (R Z5812 u56 56) u120 120),Z1368,Z1368⟩,⟨Z2233,(R (R Z7298 u16 16) u80 80),Z2233,Z2233⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3393,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z605,(R (R Z5070 u60 60) u124 124),Z605,Z605⟩,⟨Z1404,Z5939,Z1404,Z1404⟩,⟨(R u100 Z2277 100),(R (R Z7405 u16 16) u80 80),(R u100 Z2277 100),(R u100 Z2277 100)⟩⟩,⟨⟨(R u100 Z176 100),Z3632,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z954,(R (R Z5231 u56 56) u120 120),Z954,Z954⟩,⟨(R u29 Z1507 29),Z6238,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2458 u16 16),Z7587,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z317,Z3874,Z317,Z317⟩,⟨Z1098,Z5420,Z1098,Z1098⟩,⟨(R u39 Z1783 39),Z6562,(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R (R (R Z2654 u36 36) u56 56) u60 60)⟩,⟨⟨Z499,(R (R Z4873 u60 60) u124 124),Z499,Z499⟩,⟨(R u29 Z1266 29),(R (R Z5605 u60 60) u124 124),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2095 45),Z7050,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u127 Z3038 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3458,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z671,Z5102,Z671,Z671⟩,⟨Z1425,Z6022,Z1425,Z1425⟩,⟨(R u109 Z2314 109),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3680,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z985 u81 81),Z5266,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u29 Z1554 29),(R (R Z6322 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7748,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4752,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1140,(R (R Z5460 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z6716 u16 16) u80 80),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,(R Z2757 u56 56)⟩,⟨⟨Z522,Z4926,Z522,Z522⟩,⟨Z1322,(R (R Z5677 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2158,(R (R Z7173 u16 16) u80 80),Z2158,Z2158⟩,Z3201⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3527,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z748 u16 16),Z5136,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1462 u124 124),Z6090,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2335 45),(R (R Z7451 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z268,Z3741,Z268,Z268⟩,⟨Z1002,Z5321,Z1002,Z1002⟩,⟨Z1606,Z6382,Z1606,Z1606⟩,(R u113 Z2554 113)⟩,⟨⟨(R u1 Z408 1),Z4790,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1167,Z5514,Z1167,Z1167⟩,⟨(R u104 Z1953 104),(R (R Z6788 u16 16) u80 80),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u127 Z2831 127)⟩,⟨⟨Z551,Z4966,Z551,Z551⟩,⟨Z1348,Z5741,Z1348,Z1348⟩,⟨Z2198,(R Z7227 u88 88),Z2198,Z2198⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z920,(R (R Z5188 u56 56) u120 120),Z920,Z920⟩,⟨(R u93 Z1486 93),Z6158,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,(R (R Z7484 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z293,Z3800,Z293,Z293⟩,⟨(R Z1036 u88 88),(R (R Z5349 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1712,(R Z6458 u88 88),Z1712,Z1712⟩,(R u113 Z2602 113)⟩,⟨⟨Z472,(R (R Z4823 u60 60) u124 124),Z472,Z472⟩,⟨Z1202,Z5566,Z1202,Z1202⟩,⟨(R u39 Z1990 39),(R (R Z6932 u16 16) u80 80),(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R Z2972 u60 60)⟩,⟨⟨Z573,(R (R Z5026 u60 60) u124 124),Z573,Z573⟩,⟨Z1380,(R (R Z5844 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2238,(R (R Z7306 u16 16) u80 80),Z2238,Z2238⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3410,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z614 u80 80),Z5075,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1409,Z5962,Z1409,Z1409⟩,⟨(R u100 Z2286 100),(R (R Z7410 u16 16) u80 80),(R u100 Z2286 100),(R u100 Z2286 100)⟩⟩,⟨⟨(R u100 Z180 100),Z3639,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z960 u17 17),Z5241,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u93 Z1527 93),Z6258,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u104 Z2475 104),(R Z7633 u88 88),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z328,Z3878,Z328,Z328⟩,⟨Z1107,(R (R Z5428 u60 60) u124 124),Z1107,Z1107⟩,⟨(R u100 Z1800 100),Z6590,(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z2681⟩,⟨⟨Z503,(R (R Z4891 u60 60) u124 124),Z503,Z503⟩,⟨(R u93 Z1287 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3464,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z695 u16 16),(R (R Z5112 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1440,Z6038,Z1440,Z1440⟩,⟨(R u109 Z2319 109),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3710,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z990,(R (R Z5295 u60 60) u124 124),Z990,Z990⟩,⟨(R u29 Z1565 29),(R (R Z6334 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2525 49)⟩,⟨⟨Z359,(R (R Z4765 u60 60) u124 124),Z359,Z359⟩,⟨(R Z1144 u88 88),(R (R Z5478 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6735,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2770⟩,⟨⟨Z531,Z4939,Z531,Z531⟩,⟨Z1329,(R (R Z5694 u56 56) u120 120),Z1329,Z1329⟩,⟨Z2175,(R (R Z7192 u16 16) u80 80),Z2175,Z2175⟩,(R Z3207 u125 125)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3540,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z772 u80 80),(R (R Z5145 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1468 29),Z6106,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2339 45),(R (R Z7459 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z277,Z3760,Z277,Z277⟩,⟨Z1006,Z5325,Z1006,Z1006⟩,⟨(R Z1629 u16 16),(R Z6402 u88 88),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u113 Z2558 113)⟩,⟨⟨(R u65 Z441 65),(R (R Z4796 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1186,(R (R Z5528 u56 56) u120 120),Z1186,Z1186⟩,⟨Z1960,(R Z6794 u88 88),Z1960,Z1960⟩,(R u113 Z2921 113)⟩,⟨⟨Z557,Z4979,Z557,Z557⟩,⟨Z1354,(R (R Z5748 u56 56) u120 120),Z1354,Z1354⟩,⟨Z2212,Z7259,Z2212,Z2212⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨Z147,Z3589,Z147,Z147⟩,⟨Z924,Z5201,Z924,Z924⟩,⟨(R u93 Z1491 93),Z6178,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7498,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z297,Z3816,Z297,Z297⟩,⟨(R Z1040 u88 88),(R (R Z5369 u56 56) u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z1736 u33 33) u36 36),(R Z6482 u88 88),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,(R u113 Z2612 113)⟩,⟨⟨Z481,(R (R Z4835 u60 60) u124 124),Z481,Z481⟩,⟨Z1207,(R (R Z5578 u60 60) u124 124),Z1207,Z1207⟩,⟨(R (R u39 Z1998 39) u40 40),(R (R Z6941 u16 16) u80 80),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,Z2989⟩,⟨⟨Z580,(R (R Z5043 u56 56) u120 120),Z580,Z580⟩,⟨Z1384,(R (R Z5854 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2242,Z7326,Z2242,Z2242⟩,Z3340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3424,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z618,(R (R Z5085 u60 60) u124 124),Z618,Z618⟩,⟨Z1413,Z5978,Z1413,Z1413⟩,⟨(R u45 Z2299 45),(R (R Z7416 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z184,Z3647,Z184,Z184⟩,⟨Z970,Z5247,Z970,Z970⟩,⟨(R u93 Z1531 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2492 49),(R Z7659 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z334,Z4735,Z334,Z334⟩,⟨Z1116,Z5434,Z1116,Z1116⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6642,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,(R u113 Z2714 113)⟩,⟨⟨Z507,(R (R Z4901 u60 60) u124 124),Z507,Z507⟩,⟨(R Z1304 u81 81),(R (R Z5648 u56 56) u120 120),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2136,(R (R Z7080 u16 16) u80 80),Z2136,Z2136⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z719 u80 80),(R (R Z5123 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1445,(R Z6054 u88 88),Z1445,Z1445⟩,⟨(R u109 Z2326 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z255,Z3719,Z255,Z255⟩,⟨Z994,Z5301,Z994,Z994⟩,⟨(R u93 Z1582 93),(R (R Z6346 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2529 49)⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4775,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1148,Z5492,Z1148,Z1148⟩,⟨(R u109 Z1917 109),(R (R Z6764 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2780⟩,⟨⟨Z542,(R (R Z4949 u60 60) u124 124),Z542,Z542⟩,⟨Z1336,(R (R Z5721 u56 56) u120 120),Z1336,Z1336⟩,⟨Z2183,(R (R Z7199 u16 16) u80 80),Z2183,Z2183⟩,(R u127 Z3243 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3546,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z883,Z5163,Z883,Z883⟩,⟨(R u29 Z1473 29),(R Z6122 u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),(R (R Z7470 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z284,Z3764,Z284,Z284⟩,⟨Z1017,Z5335,Z1017,Z1017⟩,⟨Z1639,Z6422,Z1639,Z1639⟩,(R u49 Z2577 49)⟩,⟨⟨Z455,Z4802,Z455,Z455⟩,⟨Z1192,Z5536,Z1192,Z1192⟩,⟨(R u104 Z1964 104),Z6817,(R u104 Z1964 104),(R u104 Z1964 104)⟩,(R u113 Z2934 113)⟩,⟨⟨Z561,Z4991,Z561,Z561⟩,⟨Z1358,Z5800,Z1358,Z1358⟩,⟨Z2224,(R (R Z7293 u16 16) u80 80),Z2224,Z2224⟩,Z3318⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3613,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z929,Z5211,Z929,Z929⟩,⟨(R (R u93 Z1499 93) u125 125),Z6194,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7533,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z303,Z3842,Z303,Z303⟩,⟨(R u93 Z1076 93),(R (R Z5399 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1751 100),Z6510,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u113 Z2616 113)⟩,⟨⟨Z488,(R (R Z4846 u60 60) u124 124),Z488,Z488⟩,⟨Z1215,Z5587,Z1215,Z1215⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6946,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z590 u16 16),(R (R Z5054 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1390,(R (R (R (R Z5863 u56 56) u60 60) u120 120) u124 124),Z1390,Z1390⟩,⟨Z2255,Z7346,Z2255,Z2255⟩,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3378,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z599,Z5066,Z599,Z599⟩,⟨Z1396,Z5883,Z1396,Z1396⟩,⟨(R u100 Z2270 100),(R (R Z7400 u16 16) u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩⟩,⟨⟨Z173,Z3618,Z173,Z173⟩,⟨(R Z934 u81 81),Z5220,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1504 29),Z6222,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,(R Z7572 u88 88),Z2435,Z2435⟩⟩,⟨⟨Z314,Z3866,Z314,Z314⟩,⟨(R Z1091 u81 81),(R (R Z5413 u56 56) u120 120),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1763 u97 97),Z6546,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R (R Z2651 u36 36) u56 56)⟩,⟨⟨Z496,Z4857,Z496,Z496⟩,⟨(R Z1226 u56 56),Z5602,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2083,(R Z6977 u88 88),Z2083,Z2083⟩,Z2999⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z5098 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1419,Z6006,Z1419,Z1419⟩,⟨(R u45 Z2307 45),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3675,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z982,Z5262,Z982,Z982⟩,⟨(R u93 Z1536 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2511 113),Z7703,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4747 u56 56) u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1131,(R (R Z5450 u56 56) u120 120),Z1131,Z1131⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6666,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,Z2742⟩,⟨⟨Z512,(R (R Z4918 u60 60) u124 124),Z512,Z512⟩,⟨Z1315,(R (R Z5660 u60 60) u124 124),Z1315,Z1315⟩,⟨Z2151,(R Z7109 u88 88),Z2151,Z2151⟩,Z3195⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3500,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z745 u16 16),Z5131,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1456,Z6078,Z1456,Z1456⟩,⟨(R u45 Z2332 45),(R (R Z7446 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z264,Z3735,Z264,Z264⟩,⟨Z999,Z5313,Z999,Z999⟩,⟨(R u93 Z1593 93),Z6366,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2550 113)⟩,⟨⟨(R u104 Z392 104),Z4785,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1158,(R (R Z5504 u56 56) u120 120),Z1158,Z1158⟩,⟨(R Z1945 u40 40),(R (R Z6784 u16 16) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R Z2786 u120 120)⟩,⟨⟨Z547,(R (R Z4962 u56 56) u120 120),Z547,Z547⟩,⟨Z1344,Z5736,Z1344,Z1344⟩,⟨Z2188,Z7220,Z2188,Z2188⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3555,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z906 u17 17),(R (R Z5180 u60 60) u124 124),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u29 Z1483 29),Z6142,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2364 109),(R (R Z7478 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z290,Z3795,Z290,Z290⟩,⟨Z1025,Z5345,Z1025,Z1025⟩,⟨(R (R Z1656 u80 80) u88 88),Z6446,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u49 Z2589 49)⟩,⟨⟨Z466,Z4811,Z466,Z466⟩,⟨(R Z1198 u88 88),(R (R Z5555 u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1969,Z6887,Z1969,Z1969⟩,Z2965⟩,⟨⟨Z567,(R (R Z5008 u56 56) u120 120),Z567,Z567⟩,⟨Z1369,(R (R Z5814 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2235,(R (R Z7300 u16 16) u80 80),Z2235,Z2235⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z611,Z5071,Z611,Z611⟩,⟨Z1406,Z5947,Z1406,Z1406⟩,⟨(R u100 Z2279 100),(R (R Z7406 u16 16) u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩⟩,⟨⟨(R u100 Z177 100),Z3633,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z955,(R (R Z5232 u60 60) u124 124),Z955,Z955⟩,⟨(R u29 Z1508 29),Z6242,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2459 u16 16) u40 40),Z7590,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨(R u39 Z318 39),Z3875,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1099,Z5422,Z1099,Z1099⟩,⟨Z1785,Z6574,Z1785,Z1785⟩,(R u100 Z2664 100)⟩,⟨⟨Z500,(R (R Z4885 u56 56) u120 120),Z500,Z500⟩,⟨(R Z1278 u17 17),(R (R Z5621 u56 56) u120 120),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u109 Z2110 109),Z7061,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u127 Z3042 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z692 u16 16),Z5103,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1427,Z6026,Z1427,Z1427⟩,⟨(R u109 Z2315 109),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3684,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z986 u81 81),Z5279,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u29 Z1555 29),(R (R Z6323 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2522,Z7784,Z2522,Z2522⟩⟩,⟨⟨Z353,Z4753,Z353,Z353⟩,⟨Z1141,(R (R Z5461 u60 60) u124 124),Z1141,Z1141⟩,⟨(R u100 Z1864 100),(R Z6719 u88 88),(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2759⟩,⟨⟨Z525,(R (R Z4933 u56 56) u120 120),Z525,Z525⟩,⟨Z1323,Z5678,Z1323,Z1323⟩,⟨Z2159,Z7182,Z2159,Z2159⟩,Z3202⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3528,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z767,Z5141,Z767,Z767⟩,⟨(R Z1463 u124 124),Z6094,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2336 45),(R (R Z7452 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z270,Z3756,Z270,Z270⟩,⟨Z1003,Z5322,Z1003,Z1003⟩,⟨Z1624,Z6386,Z1624,Z1624⟩,(R u113 Z2555 113)⟩,⟨⟨Z429,Z4792,Z429,Z429⟩,⟨Z1169,(R (R Z5517 u56 56) u120 120),Z1169,Z1169⟩,⟨(R u104 Z1954 104),(R (R Z6790 u16 16) u80 80),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z554,(R (R Z4975 u56 56) u120 120),Z554,Z554⟩,⟨Z1349,(R (R Z5743 u56 56) u120 120),Z1349,Z1349⟩,⟨Z2199,(R Z7235 u88 88),Z2199,Z2199⟩,Z3280⟩⟩,⟨⟨⟨Z139,Z3574,Z139,Z139⟩,⟨Z921,(R (R Z5190 u60 60) u124 124),Z921,Z921⟩,⟨(R u93 Z1487 93),Z6162,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),(R (R Z7486 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z294,Z3810,Z294,Z294⟩,⟨(R Z1037 u88 88),Z5352,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1729,(R Z6466 u88 88),Z1729,Z1729⟩,(R u113 Z2603 113)⟩,⟨⟨Z475,Z4824,Z475,Z475⟩,⟨Z1203,(R (R Z5568 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u39 Z1994 39),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u39 Z1994 39),(R u39 Z1994 39)⟩,Z2978⟩,⟨⟨Z574,Z5036,Z574,Z574⟩,⟨Z1381,(R (R (R (R Z5847 u56 56) u60 60) u120 120) u124 124),Z1381,Z1381⟩,⟨Z2239,Z7307,Z2239,Z2239⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3413,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z615,Z5079,Z615,Z615⟩,⟨Z1410,Z5966,Z1410,Z1410⟩,⟨(R Z2291 u124 124),(R (R (R Z7411 u16 16) u80 80) u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z181,Z3641,Z181,Z181⟩,⟨Z967,(R (R Z5243 u56 56) u120 120),Z967,Z967⟩,⟨(R u93 Z1528 93),Z6270,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u104 Z2478 104),(R Z7636 u88 88),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z329,Z3879,Z329,Z329⟩,⟨Z1108,Z5429,Z1108,Z1108⟩,⟨(R (R Z1817 u97 97) u103 103),Z6594,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u49 Z2682 49)⟩,⟨⟨Z504,(R (R Z4895 u60 60) u124 124),Z504,Z504⟩,⟨(R u93 Z1292 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z696,Z5113,Z696,Z696⟩,⟨Z1441,(R (R Z6042 u16 16) u80 80),Z1441,Z1441⟩,⟨(R u109 Z2321 109),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z244,Z3715,Z244,Z244⟩,⟨Z991,Z5296,Z991,Z991⟩,⟨(R u29 Z1567 29),(R (R Z6341 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2526 49)⟩,⟨⟨Z365,Z4768,Z365,Z365⟩,⟨(R Z1145 u88 88),Z5479,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z6736 u88 88),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,Z2777⟩,⟨⟨Z536,Z4940,Z536,Z536⟩,⟨Z1330,(R (R Z5699 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2177,(R (R Z7193 u16 16) u80 80),Z2177,Z2177⟩,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3542,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z773 u80 80),Z5146,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1469 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2356 109),(R (R Z7460 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z281,Z3761,Z281,Z281⟩,⟨Z1007,Z5327,Z1007,Z1007⟩,⟨(R Z1630 u16 16),Z6406,(R Z1630 u16 16),(R Z1630 u16 16)⟩,Z2574⟩,⟨⟨(R u65 Z446 65),Z4797,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1187,(R (R Z5529 u60 60) u124 124),Z1187,Z1187⟩,⟨(R u104 Z1961 104),Z6803,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u113 Z2927 113)⟩,⟨⟨Z558,Z4980,Z558,Z558⟩,⟨Z1355,(R (R Z5750 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2219,Z7275,Z2219,Z2219⟩,Z3306⟩⟩,⟨⟨⟨Z158,Z3591,Z158,Z158⟩,⟨Z926,(R (R Z5204 u56 56) u120 120),Z926,Z926⟩,⟨(R u93 Z1493 93),Z6182,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),(R Z7506 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z298,Z3817,Z298,Z298⟩,⟨(R Z1041 u88 88),(R (R Z5370 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1737 u33 33),(R Z6486 u88 88),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u113 Z2613 113)⟩,⟨⟨Z483,Z4836,Z483,Z483⟩,⟨Z1209,(R (R (R (R Z5581 u56 56) u60 60) u120 120) u124 124),Z1209,Z1209⟩,⟨(R (R u39 Z1999 39) u40 40),(R (R Z6943 u16 16) u80 80),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,Z2990⟩,⟨⟨Z581,(R (R Z5044 u60 60) u124 124),Z581,Z581⟩,⟨Z1385,(R (R (R (R Z5857 u56 56) u60 60) u120 120) u124 124),Z1385,Z1385⟩,⟨Z2243,(R Z7336 u88 88),Z2243,Z2243⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3432,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z5089,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1414,Z5986,Z1414,Z1414⟩,⟨(R u45 Z2300 45),(R (R Z7417 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u100 Z185 100),Z3649,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z971,(R (R Z5254 u56 56) u120 120),Z971,Z971⟩,⟨(R u93 Z1532 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7672 u88 88),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z340,Z4736,Z340,Z340⟩,⟨Z1117,(R (R Z5439 u56 56) u120 120),Z1117,Z1117⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6646,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R u113 Z2719 113)⟩,⟨⟨Z508,Z4907,Z508,Z508⟩,⟨Z1307,(R (R Z5650 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2138,(R (R Z7081 u16 16) u80 80),Z2138,Z2138⟩,Z3169⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z720 u80 80),(R (R Z5124 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1447,Z6058,Z1447,Z1447⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7439 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z256,Z3725,Z256,Z256⟩,⟨Z995,(R (R Z5304 u60 60) u124 124),Z995,Z995⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6350,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u49 Z2530 49)⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z4780 u56 56) u120 120),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1149,(R (R Z5495 u56 56) u120 120),Z1149,Z1149⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z6779 u16 16) u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R Z2781 u120 120)⟩,⟨⟨Z543,Z4952,Z543,Z543⟩,⟨Z1337,(R (R Z5722 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2184,(R (R Z7200 u16 16) u80 80),Z2184,Z2184⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3547,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z894,(R (R Z5174 u56 56) u120 120),Z894,Z894⟩,⟨(R u29 Z1474 29),(R Z6123 u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2360 109),(R (R Z7471 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z285,Z3765,Z285,Z285⟩,⟨Z1018,(R (R Z5336 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1645,Z6426,Z1645,Z1645⟩,(R u49 Z2578 49)⟩,⟨⟨Z459,Z4804,Z459,Z459⟩,⟨Z1193,(R (R Z5538 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u104 Z1965 104),(R Z6823 u88 88),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u113 Z2939 113)⟩,⟨⟨Z562,Z4995,Z562,Z562⟩,⟨Z1359,(R (R Z5803 u56 56) u120 120),Z1359,Z1359⟩,⟨Z2225,(R (R Z7294 u16 16) u80 80),Z2225,Z2225⟩,Z3319⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3614,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z930 u81 81),Z5213,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1500,Z6198,Z1500,Z1500⟩,⟨(R u109 Z2412 109),Z7546,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z306,Z3848,Z306,Z306⟩,⟨(R u93 Z1077 93),(R (R Z5400 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1753 100),Z6515,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u113 Z2617 113)⟩,⟨⟨Z489,Z4847,Z489,Z489⟩,⟨Z1218,Z5592,Z1218,Z1218⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z6947 u88 88),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z591 u16 16),Z5057,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1391,(R (R Z5866 u60 60) u124 124),Z1391,Z1391⟩,⟨(R Z2264 u36 36),Z7351,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3382,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z600,Z5067,Z600,Z600⟩,⟨Z1401,(R Z5907 u88 88),Z1401,Z1401⟩,⟨Z2272,(R (R Z7401 u16 16) u80 80),Z2272,Z2272⟩⟩,⟨⟨(R u100 Z174 100),Z3619,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z936,Z5224,Z936,Z936⟩,⟨(R u29 Z1505 29),Z6226,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2456 u40 40),(R Z7575 u88 88),(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨(R u39 Z315 39),Z3868,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1095,(R (R Z5415 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1765,Z6554,Z1765,Z1765⟩,(R (R Z2652 u36 36) u60 60)⟩,⟨⟨Z497,Z4869,Z497,Z497⟩,⟨Z1254,Z5603,Z1254,Z1254⟩,⟨(R u45 Z2084 45),Z7028,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3455,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z5099 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1421,Z6014,Z1421,Z1421⟩,⟨(R u45 Z2312 45),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3677,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z983 u81 81),(R (R Z5264 u56 56) u120 120),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1552,(R (R Z6315 u16 16) u80 80),Z1552,Z1552⟩,⟨(R u113 Z2512 113),Z7716,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4748 u60 60) u124 124),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1138,(R (R Z5451 u60 60) u124 124),Z1138,Z1138⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6690,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,Z2751⟩,⟨⟨Z518,Z4919,Z518,Z518⟩,⟨Z1316,Z5661,Z1316,Z1316⟩,⟨Z2152,(R Z7112 u88 88),Z2152,Z2152⟩,Z3197⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3505,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z746 u16 16),Z5132,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1460,Z6082,Z1460,Z1460⟩,⟨(R u45 Z2333 45),(R (R Z7447 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z266,Z3737,Z266,Z266⟩,⟨Z1000,Z5316,Z1000,Z1000⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6374,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2552 113)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4787,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1160,(R (R Z5506 u60 60) u124 124),Z1160,Z1160⟩,⟨(R Z1946 u40 40),(R (R Z6786 u16 16) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2787⟩,⟨⟨Z548,(R (R Z4963 u60 60) u124 124),Z548,Z548⟩,⟨Z1345,(R (R Z5739 u56 56) u120 120),Z1345,Z1345⟩,⟨Z2189,Z7221,Z2189,Z2189⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3564,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z907 u17 17),Z5181,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1484 93),Z6146,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2365 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z291,Z3797,Z291,Z291⟩,⟨Z1029,Z5347,Z1029,Z1029⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6450 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u49 Z2590 49)⟩,⟨⟨Z470,Z4815,Z470,Z470⟩,⟨(R Z1199 u88 88),(R (R Z5556 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1975,(R Z6889 u88 88),Z1975,Z1975⟩,(R Z2969 u60 60)⟩,⟨⟨Z568,(R (R Z5009 u60 60) u124 124),Z568,Z568⟩,⟨Z1374,(R (R Z5839 u56 56) u120 120),Z1374,Z1374⟩,⟨Z2236,(R (R Z7301 u16 16) u80 80),Z2236,Z2236⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3399,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z612 u80 80),Z5073,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1407,Z5954,Z1407,Z1407⟩,⟨Z2281,(R (R Z7408 u16 16) u80 80),Z2281,Z2281⟩⟩,⟨⟨Z178,Z3635,Z178,Z178⟩,⟨(R Z958 u17 17),Z5233,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u29 Z1509 29),(R Z6246 u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2460 u16 16) u40 40),Z7598,(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩⟩,⟨⟨(R u39 Z320 39),Z3876,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1101,Z5426,Z1101,Z1101⟩,⟨(R (R Z1789 u33 33) u36 36),Z6578,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R u100 Z2670 100)⟩,⟨⟨Z501,(R (R Z4886 u60 60) u124 124),Z501,Z501⟩,⟨(R u93 Z1281 93),(R (R Z5622 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u127 Z3043 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3462,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z693 u16 16),Z5104,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1430,Z6030,Z1430,Z1430⟩,⟨(R u109 Z2317 109),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3688,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z988 u81 81),(R (R Z5282 u60 60) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u29 Z1556 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2523 49)⟩,⟨⟨Z354,Z4757,Z354,Z354⟩,⟨(R Z1142 u88 88),Z5474,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u100 Z1868 100),(R (R Z6733 u16 16) u80 80),(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z2768⟩,⟨⟨Z528,(R (R Z4934 u60 60) u124 124),Z528,Z528⟩,⟨Z1327,(R (R Z5689 u56 56) u120 120),Z1327,Z1327⟩,⟨Z2166,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2166,Z2166⟩,(R Z3205 u125 125)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3531,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z768,Z5142,Z768,Z768⟩,⟨(R Z1464 u124 124),Z6098,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2337 45),(R (R Z7454 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z275,Z3758,Z275,Z275⟩,⟨Z1004,(R (R Z5323 u56 56) u120 120),Z1004,Z1004⟩,⟨(R Z1627 u16 16),Z6390,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u113 Z2556 113)⟩,⟨⟨(R u65 Z434 65),Z4793,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1170,(R (R Z5518 u60 60) u124 124),Z1170,Z1170⟩,⟨Z1956,(R (R Z6791 u16 16) u80 80),Z1956,Z1956⟩,Z2893⟩,⟨⟨Z555,(R (R Z4976 u60 60) u124 124),Z555,Z555⟩,⟨Z1350,(R (R Z5744 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2204,(R Z7237 u88 88),Z2204,Z2204⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨Z141,Z3575,Z141,Z141⟩,⟨Z922,Z5193,Z922,Z922⟩,⟨(R u93 Z1489 93),Z6170,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7489 u88 88),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z295,Z3811,Z295,Z295⟩,⟨(R Z1038 u88 88),Z5361,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1734 u33 33) u36 36),(R Z6470 u88 88),(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,(R u113 Z2604 113)⟩,⟨⟨Z478,Z4827,Z478,Z478⟩,⟨Z1204,(R (R Z5569 u60 60) u124 124),Z1204,Z1204⟩,⟨(R u39 Z1995 39),(R (R Z6935 u16 16) u80 80),(R u39 Z1995 39),(R u39 Z1995 39)⟩,Z2979⟩,⟨⟨Z575,(R (R Z5038 u56 56) u120 120),Z575,Z575⟩,⟨Z1382,(R (R Z5848 u56 56) u120 120),Z1382,Z1382⟩,⟨Z2240,Z7322,Z2240,Z2240⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨Z35,Z3417,Z35,Z35⟩,⟨(R Z616 u80 80),Z5081,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1411,(R (R Z5970 u16 16) u80 80),Z1411,Z1411⟩,⟨(R u45 Z2297 45),(R (R Z7412 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u100 Z182 100),Z3642,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z968,(R (R Z5244 u60 60) u124 124),Z968,Z968⟩,⟨(R u93 Z1529 93),Z6278,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2484 u80 80),(R Z7637 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z331,Z3881,Z331,Z331⟩,⟨Z1111,Z5431,Z1111,Z1111⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6630,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R u113 Z2708 113)⟩,⟨⟨Z505,(R (R (R (R Z4898 u56 56) u60 60) u120 120) u124 124),Z505,Z505⟩,⟨(R u93 Z1293 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),(R (R Z7076 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3467,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z714,Z5115,Z714,Z714⟩,⟨Z1442,Z6046,Z1442,Z1442⟩,⟨(R u109 Z2322 109),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z247,Z3716,Z247,Z247⟩,⟨Z992,(R (R Z5299 u56 56) u120 120),Z992,Z992⟩,⟨(R u93 Z1580 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2527 49)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4769,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1146,(R (R Z5490 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u109 Z1905 109),(R (R Z6749 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2778⟩,⟨⟨Z539,Z4941,Z539,Z539⟩,⟨Z1333,(R (R (R (R Z5702 u56 56) u60 60) u120 120) u124 124),Z1333,Z1333⟩,⟨Z2178,(R (R Z7195 u16 16) u80 80),Z2178,Z2178⟩,(R Z3209 u125 125)⟩⟩,⟨⟨⟨Z113,Z3543,Z113,Z113⟩,⟨(R Z774 u80 80),Z5158,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1470 29),Z6114,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2357 109),(R (R Z7468 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z282,Z3762,Z282,Z282⟩,⟨Z1008,Z5329,Z1008,Z1008⟩,⟨(R Z1631 u16 16),Z6410,(R Z1631 u16 16),(R Z1631 u16 16)⟩,Z2575⟩,⟨⟨(R u65 Z447 65),Z4799,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1190,Z5530,Z1190,Z1190⟩,⟨(R u104 Z1962 104),(R Z6806 u88 88),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u113 Z2928 113)⟩,⟨⟨Z559,Z4982,Z559,Z559⟩,⟨Z1356,(R (R Z5798 u56 56) u120 120),Z1356,Z1356⟩,⟨Z2222,Z7284,Z2222,Z2222⟩,(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨⟨Z162,Z3594,Z162,Z162⟩,⟨Z927,(R (R Z5205 u60 60) u124 124),Z927,Z927⟩,⟨(R u93 Z1494 93),(R Z6186 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7509 u88 88),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z299,Z3823,Z299,Z299⟩,⟨(R u29 Z1044 29),(R (R Z5386 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1749 100),Z6494,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u113 Z2614 113)⟩,⟨⟨Z484,Z4838,Z484,Z484⟩,⟨Z1212,(R (R Z5582 u56 56) u120 120),Z1212,Z1212⟩,⟨(R (R u39 Z2001 39) u40 40),(R (R Z6944 u16 16) u80 80),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,Z2991⟩,⟨⟨Z585,(R (R (R (R Z5051 u56 56) u60 60) u120 120) u124 124),Z585,Z585⟩,⟨Z1388,(R (R Z5858 u56 56) u120 120),Z1388,Z1388⟩,⟨Z2246,(R Z7342 u88 88),Z2246,Z2246⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3434,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z5090,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1415,Z5990,Z1415,Z1415⟩,⟨(R u45 Z2302 45),(R (R Z7419 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u100 Z187 100),Z3651,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z972,(R (R Z5255 u60 60) u124 124),Z972,Z972⟩,⟨(R u93 Z1533 93),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),(R Z7679 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z343,Z4738,Z343,Z343⟩,⟨Z1119,(R (R Z5440 u60 60) u124 124),Z1119,Z1119⟩,⟨(R u100 Z1852 100),Z6649,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u113 Z2720 113)⟩,⟨⟨Z509,Z4909,Z509,Z509⟩,⟨Z1309,Z5654,Z1309,Z1309⟩,⟨Z2144,Z7082,Z2144,Z2144⟩,Z3181⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z721 u80 80),Z5125,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1450,Z6062,Z1450,Z1450⟩,⟨Z2329,(R (R Z7442 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z261,Z3726,Z261,Z261⟩,⟨Z996,(R (R (R (R Z5307 u56 56) u60 60) u120 120) u124 124),Z996,Z996⟩,⟨(R u93 Z1590 93),(R Z6354 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2531 49)⟩,⟨⟨Z380,(R (R Z4781 u60 60) u124 124),Z380,Z380⟩,⟨Z1151,(R (R Z5496 u60 60) u124 124),Z1151,Z1151⟩,⟨Z1924,(R (R Z6780 u16 16) u80 80),Z1924,Z1924⟩,(R Z2782 u120 120)⟩,⟨⟨Z544,Z4953,Z544,Z544⟩,⟨Z1341,Z5732,Z1341,Z1341⟩,⟨Z2185,(R (R Z7201 u16 16) u80 80),Z2185,Z2185⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3550,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z900,(R (R Z5175 u60 60) u124 124),Z900,Z900⟩,⟨(R u29 Z1475 29),Z6126,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2361 109),(R (R Z7472 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z287,Z3773,Z287,Z287⟩,⟨Z1019,(R (R Z5337 u60 60) u124 124),Z1019,Z1019⟩,⟨(R (R Z1653 u80 80) u88 88),Z6434,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2579 49)⟩,⟨⟨Z460,Z4806,Z460,Z460⟩,⟨(R Z1195 u88 88),(R (R Z5539 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 Z1966 104),(R Z6826 u88 88),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R Z2942 u125 125)⟩,⟨⟨Z563,(R (R Z4999 u60 60) u124 124),Z563,Z563⟩,⟨Z1360,(R (R Z5804 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2230,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2230,Z2230⟩,Z3320⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3615,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z931 u81 81),Z5216,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u29 Z1501 29),Z6206,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7551,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z308,Z3854,Z308,Z308⟩,⟨(R u93 Z1082 93),(R (R Z5404 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1754 100),Z6518,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2628⟩,⟨⟨Z491,Z4852,Z491,Z491⟩,⟨Z1222,(R (R Z5594 u56 56) u120 120),Z1222,Z1222⟩,⟨(R u104 Z2071 104),Z6953,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R Z2995 u124 124)⟩,⟨⟨Z593,Z5058,Z593,Z593⟩,⟨Z1393,(R (R (R (R Z5869 u56 56) u60 60) u120 120) u124 124),Z1393,Z1393⟩,⟨(R (R Z2266 u36 36) u60 60),Z7356,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3392,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z601,(R (R Z5069 u56 56) u120 120),Z601,Z601⟩,⟨Z1402,Z5915,Z1402,Z1402⟩,⟨Z2275,(R (R Z7404 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨Z175,Z3620,Z175,Z175⟩,⟨Z941,Z5230,Z941,Z941⟩,⟨(R u29 Z1506 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7577 u88 88),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R u39 Z316 39),Z3873,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1096,Z5419,Z1096,Z1096⟩,⟨(R u39 Z1782 39),Z6558,(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R (R (R Z2653 u36 36) u56 56) u60 60)⟩,⟨⟨Z498,(R (R Z4872 u56 56) u120 120),Z498,Z498⟩,⟨(R u29 Z1255 29),(R (R Z5604 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2090 45),Z7039,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u127 Z3037 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5100,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1424,Z6018,Z1424,Z1424⟩,⟨(R u109 Z2313 109),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z218,Z3679,Z218,Z218⟩,⟨(R Z984 u81 81),(R (R Z5265 u60 60) u124 124),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1553,(R (R Z6321 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u113 Z2515 113),Z7735,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4751,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1139,Z5452,Z1139,Z1139⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6694,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,Z2754⟩,⟨⟨Z519,Z4924,Z519,Z519⟩,⟨Z1321,(R (R Z5676 u56 56) u120 120),Z1321,Z1321⟩,⟨Z2156,(R Z7115 u88 88),Z2156,Z2156⟩,Z3199⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3506,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z747 u16 16),(R (R Z5135 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1461 u124 124),Z6086,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2334 45),(R (R Z7450 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z267,Z3738,Z267,Z267⟩,⟨Z1001,Z5318,Z1001,Z1001⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6378,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2553 113)⟩,⟨⟨Z406,Z4788,Z406,Z406⟩,⟨Z1165,Z5509,Z1165,Z1165⟩,⟨(R Z1948 u40 40),(R (R Z6787 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u127 Z2828 127)⟩,⟨⟨Z550,Z4964,Z550,Z550⟩,⟨Z1347,(R (R Z5740 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2197,Z7224,Z2197,Z2197⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z908 u17 17),(R (R (R (R Z5187 u56 56) u60 60) u120 120) u124 124),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1485 93),Z6154,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2381,(R (R Z7482 u16 16) u80 80),Z2381,Z2381⟩⟩,⟨⟨Z292,Z3799,Z292,Z292⟩,⟨Z1030,(R (R Z5348 u56 56) u120 120),Z1030,Z1030⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6454 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u49 Z2591 49)⟩,⟨⟨Z471,(R (R Z4822 u56 56) u120 120),Z471,Z471⟩,⟨Z1200,Z5557,Z1200,Z1200⟩,⟨(R u39 Z1989 39),Z6914,(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R Z2970 u60 60)⟩,⟨⟨Z569,(R (R Z5025 u56 56) u120 120),Z569,Z569⟩,⟨Z1377,(R (R Z5840 u60 60) u124 124),Z1377,Z1377⟩,⟨Z2237,(R (R Z7305 u16 16) u80 80),Z2237,Z2237⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3401,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z613 u80 80),Z5074,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1408,Z5958,Z1408,Z1408⟩,⟨(R u100 Z2283 100),(R (R Z7409 u16 16) u80 80),(R u100 Z2283 100),(R u100 Z2283 100)⟩⟩,⟨⟨Z179,Z3637,Z179,Z179⟩,⟨(R Z959 u17 17),Z5236,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u29 Z1510 29),Z6254,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2461 u16 16) u40 40),Z7612,(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩⟩,⟨⟨Z321,Z3877,Z321,Z321⟩,⟨Z1106,(R (R Z5427 u56 56) u120 120),Z1106,Z1106⟩,⟨(R u100 Z1799 100),Z6586,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z502,Z4887,Z502,Z502⟩,⟨(R u93 Z1286 93),Z5636,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u127 Z3044 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3463,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z694 u16 16),(R (R Z5111 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1437 u60 60),Z6034,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2318 109),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3708,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z989,(R (R Z5294 u56 56) u120 120),Z989,Z989⟩,⟨(R u29 Z1564 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2524 49)⟩,⟨⟨Z356,(R (R Z4764 u56 56) u120 120),Z356,Z356⟩,⟨(R Z1143 u88 88),Z5475,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1871,Z6734,Z1871,Z1871⟩,Z2769⟩,⟨⟨Z530,Z4935,Z530,Z530⟩,⟨Z1328,(R (R Z5690 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2173,(R (R Z7191 u16 16) u80 80),Z2173,Z2173⟩,(R Z3206 u125 125)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3536,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z771 u80 80),(R (R Z5144 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1465 u124 124),Z6102,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2338 45),(R (R Z7458 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z276,Z3759,Z276,Z276⟩,⟨Z1005,(R (R Z5324 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1628,Z6394,Z1628,Z1628⟩,(R u113 Z2557 113)⟩,⟨⟨(R u65 Z440 65),(R (R Z4795 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1172,Z5521,Z1172,Z1172⟩,⟨Z1957,(R (R Z6792 u16 16) u80 80),Z1957,Z1957⟩,(R u49 Z2895 49)⟩,⟨⟨Z556,Z4977,Z556,Z556⟩,⟨Z1353,(R (R (R (R Z5747 u56 56) u60 60) u120 120) u124 124),Z1353,Z1353⟩,⟨Z2209,Z7254,Z2209,Z2209⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨Z146,Z3582,Z146,Z146⟩,⟨Z923,Z5197,Z923,Z923⟩,⟨(R u93 Z1490 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),Z7494,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z296,Z3813,Z296,Z296⟩,⟨Z1039,Z5368,Z1039,Z1039⟩,⟨(R (R Z1735 u33 33) u36 36),(R Z6478 u88 88),(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,(R u113 Z2605 113)⟩,⟨⟨Z480,(R (R Z4834 u56 56) u120 120),Z480,Z480⟩,⟨Z1206,(R (R Z5577 u56 56) u120 120),Z1206,Z1206⟩,⟨(R u39 Z1996 39),(R (R Z6939 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2982⟩,⟨⟨Z579,(R (R Z5039 u60 60) u124 124),Z579,Z579⟩,⟨Z1383,(R (R Z5850 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2241,Z7323,Z2241,Z2241⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3418,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z617 u80 80),(R (R Z5084 u56 56) u120 120),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1412,Z5974,Z1412,Z1412⟩,⟨(R u45 Z2298 45),(R (R Z7413 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u100 Z183 100),Z3644,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z969,Z5245,Z969,Z969⟩,⟨(R u93 Z1530 93),Z6282,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),(R Z7651 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z332,Z4734,Z332,Z332⟩,⟨Z1114,Z5432,Z1114,Z1114⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6638,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,(R u113 Z2713 113)⟩,⟨⟨Z506,(R (R Z4899 u56 56) u120 120),Z506,Z506⟩,⟨(R u93 Z1299 93),(R (R (R (R Z5647 u56 56) u60 60) u120 120) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2133 u97 97),(R (R Z7079 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z718 u80 80),Z5116,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1444,Z6050,Z1444,Z1444⟩,⟨(R u109 Z2324 109),(R (R Z7437 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z249,Z3718,Z249,Z249⟩,⟨Z993,(R (R Z5300 u60 60) u124 124),Z993,Z993⟩,⟨(R u93 Z1581 93),(R (R Z6343 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2528 49)⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4773,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1147 u88 88),(R (R Z5491 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1906 109),Z6761,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2779⟩,⟨⟨Z541,(R (R Z4948 u56 56) u120 120),Z541,Z541⟩,⟨Z1335,(R (R Z5705 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2182,(R (R Z7197 u16 16) u80 80),Z2182,Z2182⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3545,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z776,(R (R Z5162 u60 60) u124 124),Z776,Z776⟩,⟨(R u29 Z1472 29),Z6118,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2358 109),(R (R Z7469 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z283,Z3763,Z283,Z283⟩,⟨Z1009,Z5333,Z1009,Z1009⟩,⟨(R Z1632 u16 16),Z6414,(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u49 Z2576 49)⟩,⟨⟨(R u65 Z452 65),Z4801,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1191,Z5535,Z1191,Z1191⟩,⟨(R u104 Z1963 104),Z6815,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u113 Z2933 113)⟩,⟨⟨Z560,(R (R Z4988 u60 60) u124 124),Z560,Z560⟩,⟨Z1357,(R (R Z5799 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2223,Z7290,Z2223,Z2223⟩,Z3317⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3595,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z928,Z5209,Z928,Z928⟩,⟨(R u93 Z1496 93),Z6190,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2409 109),(R Z7511 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z300,Z3830,Z300,Z300⟩,⟨(R u93 Z1070 93),Z5388,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1750 100),Z6498,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u113 Z2615 113)⟩,⟨⟨Z486,(R (R Z4845 u56 56) u120 120),Z486,Z486⟩,⟨Z1213,(R (R Z5584 u60 60) u124 124),Z1213,Z1213⟩,⟨(R (R u39 Z2002 39) u40 40),(R (R Z6945 u16 16) u80 80),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,Z2992⟩,⟨⟨(R Z588 u16 16),(R (R Z5052 u56 56) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1389,(R (R Z5860 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2249,Z7344,Z2249,Z2249⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3451,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z5093,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1416,Z5994,Z1416,Z1416⟩,⟨(R u45 Z2303 45),(R (R Z7421 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z188,Z3671,Z188,Z188⟩,⟨Z979,Z5259,Z979,Z979⟩,⟨(R u93 Z1534 93),(R (R Z6306 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),(R Z7681 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z347,Z4739,Z347,Z347⟩,⟨Z1120,Z5441,Z1120,Z1120⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6658,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R Z2731 u125 125)⟩,⟨⟨Z510,Z4910,Z510,Z510⟩,⟨Z1310,Z5657,Z1310,Z1310⟩,⟨Z2145,(R Z7083 u88 88),Z2145,Z2145⟩,Z3182⟩⟩,⟨⟨⟨Z87,Z3496,Z87,Z87⟩,⟨Z722,Z5127,Z722,Z722⟩,⟨Z1451,Z6066,Z1451,Z1451⟩,⟨(R u45 Z2330 45),(R (R Z7443 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z262,Z3729,Z262,Z262⟩,⟨Z997,(R (R Z5308 u56 56) u120 120),Z997,Z997⟩,⟨(R u93 Z1591 93),Z6358,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2532 49)⟩,⟨⟨(R u104 Z383 104),Z4782,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1154,(R (R Z5500 u60 60) u124 124),Z1154,Z1154⟩,⟨Z1931,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1931,Z1931⟩,(R Z2783 u120 120)⟩,⟨⟨Z545,Z4954,Z545,Z545⟩,⟨Z1342,(R (R Z5734 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2186,Z7212,Z2186,Z2186⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3551,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z901,Z5176,Z901,Z901⟩,⟨(R u29 Z1476 29),Z6130,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2362 109),(R (R Z7473 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z288,Z3793,Z288,Z288⟩,⟨Z1023,Z5340,Z1023,Z1023⟩,⟨(R Z1654 u88 88),Z6438,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u49 Z2587 49)⟩,⟨⟨Z462,(R (R Z4809 u56 56) u120 120),Z462,Z462⟩,⟨(R Z1196 u88 88),Z5540,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1967,(R Z6828 u88 88),Z1967,Z1967⟩,Z2946⟩,⟨⟨Z564,Z5005,Z564,Z564⟩,⟨Z1362,(R (R (R (R Z5811 u56 56) u60 60) u120 120) u124 124),Z1362,Z1362⟩,⟨Z2231,(R (R Z7296 u16 16) u80 80),Z2231,Z2231⟩,Z3323⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3616,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z932 u81 81),(R (R Z5218 u56 56) u120 120),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u29 Z1502 29),Z6210,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2421 109),Z7558,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u39 Z309 39),Z3855,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 Z1083 93),(R (R Z5409 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1755,Z6534,Z1755,Z1755⟩,(R (R (R Z2649 u36 36) u56 56) u60 60)⟩,⟨⟨Z492,(R (R Z4855 u56 56) u120 120),Z492,Z492⟩,⟨(R Z1224 u56 56),(R (R Z5595 u60 60) u124 124),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6959 u88 88),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R Z2996 u124 124)⟩,⟨⟨Z594,Z5062,Z594,Z594⟩,⟨Z1394,Z5875,Z1394,Z1394⟩,⟨(R (R Z2268 u36 36) u60 60),(R (R Z7398 u16 16) u80 80),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,Z3373⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34179 ok34179)
