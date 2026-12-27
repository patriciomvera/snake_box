import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s41259 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227907) (lf 57349) (lf 57349)) (node (lf 98967590576260) (lf 117661166649416) (lf 98967590576260) (lf 98967590576260)) (node (lf 47833655336967) (lf 1130531059214909452) (lf 47833655336967) (lf 47833655336967)) (node (lf 1925351) (lf 9076473698983914684424) (lf 1925351) (lf 1925351))) (node (node (lf 1188989885655097348) (lf 3506487) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 96218744414351) (lf 7379472334386467536924) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082885) (lf 1130504671606538262) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 8707908115977032499214) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004465171) (lf 3244397) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772698647) (lf 109963377180726) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 891809493645049904) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 7674593222366639472676) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 31337759301653) (lf 139648446742556) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094074925) (lf 9371864833728054919240) (lf 4094074925) (lf 4094074925)) (node (lf 1810643) (lf 1130533262801600592) (lf 1810643) (lf 1810643)) (node (lf 2023669) (lf 9445624786226239815748) (lf 2023669) (lf 2023669)))) (node (node (node (lf 2483101701) (lf 3178765) (lf 2483101701) (lf 2483101701)) (node (lf 126456052433063) (lf 6715326495137909162008) (lf 126456052433063) (lf 126456052433063)) (node (lf 44535120453641) (lf 1130494775464869902) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443580645) (lf 8560117987306438590472) (lf 16443580645) (lf 16443580645))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124835161333678124) (lf 112160789856286) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8707854107422429315212) (lf 747687708499165220) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823917) (lf 8707691946493453205524) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117110136283283) (lf 3252619) (lf 117110136283283) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 116561923440716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443416725) (lf 882806692436803640) (lf 16443416725) (lf 16443416725)) (node (lf 132506789224625) (lf 7674638259462424887334) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12416393353) (lf 1490998) (lf 12416393353) (lf 12416393353)) (node (lf 4228309039) (lf 698140414741495816) (lf 4228309039) (lf 4228309039)) (node (lf 794717) (lf 1130538761970434152) (lf 794717) (lf 794717)) (node (lf 2105529) (lf 9445669823322025230406) (lf 2105529) (lf 2105529)))) (node (node (node (lf 13221666949) (lf 3440925) (lf 13221666949) (lf 13221666949)) (node (lf 90671650296583557193433100) (lf 6715425574329711493144) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13490512009) (lf 1107970730014720014) (lf 13490512009) (lf 13490512009)) (node (lf 7449927751) (lf 8707754990291166740488) (lf 7449927751) (lf 7449927751))) (node (node (lf 918820095354028164) (lf 3375445) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12282405043) (lf 7822284265248361283614) (lf 12282405043) (lf 12282405043)) (node (lf 999913480043151502) (lf 1071946881670430756) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16175194347) (lf 8707908119275567382548) (lf 16175194347) (lf 16175194347))) (node (node (lf 7822230220957885309060) (lf 3408255) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288719541) (lf 7527172396562072010796) (lf 106115288719541) (lf 106115288719541)) (node (lf 16577650887) (lf 1130512371275055172) (lf 16577650887) (lf 16577650887)) (node (lf 7852679221) (lf 8560226095687728234544) (lf 7852679221) (lf 7852679221))) (node (node (lf 990878240020267148) (lf 131952938975276) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362543153) (lf 1044920334828765192) (lf 4362543153) (lf 4362543153)) (node (lf 8523620447) (lf 1130538762775740532) (lf 8523620447) (lf 8523620447)) (node (lf 14093884494345342271550) (lf 9076870070726705397868) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11208302727) (lf 3309863) (lf 11208302727) (lf 11208302727)) (node (lf 8707709976289488486540) (lf 6346391615862070296604) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772262603) (lf 1130517865612050452) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 9003074032256896827400) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911367) (lf 3473761) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973740197) (lf 100067235512366) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206729) (lf 1044926383417786406) (lf 15101206729) (lf 15101206729)) (node (lf 70926084202601) (lf 8707745990788493377558) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 118208171548823) (lf 117657945423896) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548459) (lf 9371765743541136310324) (lf 1548459) (lf 1548459)) (node (lf 15101239497) (lf 1130517868967493702) (lf 15101239497) (lf 15101239497)) (node (lf 13798732086116386258998) (lf 7674737348549831868472) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 4362330137) (lf 139650057355316) (lf 4362330137) (lf 4362330137)) (node (lf 46734412128261) (lf 1130485979237498892) (lf 46734412128261) (lf 46734412128261)) (node (lf 12987084341976450695248) (lf 7305577260705321746440) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 8657838145)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 1026919682631049348) (lf 131955086458956) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14430052551) (lf 1130534357749841932) (lf 14430052551) (lf 14430052551)) (node (lf 1876069) (lf 9076536749378697986056) (lf 1876069) (lf 1876069))) (node (node (lf 900803497552822404) (lf 3309881) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403384938639) (lf 7084360458003596869660) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 1130512368188047382) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 7674521155976508391444) (lf 1941613) (lf 1941613))) (node (node (lf 46732801155093) (lf 3285391) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633159703) (lf 131953610063926) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544200348022960848916) (lf 1044931880975925296) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507192074449) (lf 8707745998485074772004) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1677893641) (lf 98966650126366) (lf 1677893641) (lf 1677893641)) (node (lf 499757) (lf 9371900864724097204300) (lf 499757) (lf 499757)) (node (lf 1827027) (lf 1130537660848177232) (lf 1827027) (lf 1827027)) (node (lf 17249001657) (lf 9002947964452679057476) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 4630618117) (lf 3162383) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 100065759117336) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 882790748645785614) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 9076626821371245559816) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217805837) (lf 3260743) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751783085) (lf 7527046288075924013086) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027415695) (lf 828752501791981604) (lf 14027415695) (lf 14027415695)) (node (lf 8855504637150434525356) (lf 7305793440084505690132) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516071190661) (lf 3449251) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651826838) (lf 131955757547606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 936849887965347896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8892402629997261095088) (lf 8707908129171172032550) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 253979) (lf 1736788) (lf 253979) (lf 253979)) (node (lf 8523341855) (lf 747682759421771784) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 1099008061853302892) (lf 6241820701) (lf 6241820701)) (node (lf 2056435) (lf 9445777909713082318918) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 1006706695) (lf 1006706695)) (node (lf 97318390292621) (lf 7896017195049270280216) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455598217) (lf 738675560972320788) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 9445624753240890982408) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828892453707908) (lf 3490133) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16308953267) (lf 8855337962174994251806) (lf 16308953267) (lf 16308953267)) (node (lf 1071978770662473870) (lf 1130538757407031332) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114734831) (lf 9445804903823055896596) (lf 17114734831) (lf 17114734831))) (node (node (lf 47830836387863) (lf 3539327) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526455) (lf 8265060173910305767468) (lf 12953526455) (lf 12953526455)) (node (lf 135804116164759) (lf 1130531062973005892) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443547829) (lf 8707908134668730171440) (lf 16443547829) (lf 16443547829))) (node (node (lf 1302559) (lf 105564793733166) (lf 1302559) (lf 1302559)) (node (lf 96718788228421268288241712) (lf 1071941932593037320) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8523603999) (lf 8707493781512778776584) (lf 8523603999) (lf 8523603999)) (lf 9445881521099733975230))) (node (node (node (lf 13355835527) (lf 3457325) (lf 13355835527) (lf 13355835527)) (node (lf 26941189316623) (lf 7895918118056491204636) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 1130533258775068692) (lf 1679437) (lf 1679437)) (node (lf 1621353597059760200) (lf 9445840926023005159432) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 783713206178758790) (lf 3195235) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025317) (lf 131953073193006) (lf 134702591025317) (lf 134702591025317)) (node (lf 132506252353741) (lf 1071947981182058534) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856716849) (lf 7674737329858134196246) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615985488007) (lf 86871887822876) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564843) (lf 7822338320538517733428) (lf 1564843) (lf 1564843)) (node (lf 14295834777) (lf 1062958374113345606) (lf 14295834777) (lf 14295834777)) (node (lf 16577880279) (lf 8560226100085774745656) (lf 16577880279) (lf 16577880279))) (node (node (lf 6509797401) (lf 116560447045686) (lf 6509797401) (lf 6509797401)) (node (lf 11953940565910847266820) (lf 1130494775330652172) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 17248821457) (lf 8781316786604770230280) (lf 17248821457) (lf 17248821457)) (lf 141304358904033)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 1324114369164197927) (lf 131955757547606) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 15503909063) (lf 1130538755796418572) (lf 15503909063) (lf 15503909063)) (node (lf 7047258149) (lf 7305703361494888349704) (lf 7047258149) (lf 7047258149))) (node (node (lf 109961364447364) (lf 3522875) (lf 109961364447364) (lf 109961364447364)) (node (lf 8781505959783715651726) (lf 7527172387765978988572) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323533) (lf 1130531059885998102) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194637) (lf 6493992585651732906004) (lf 7584194637) (lf 7584194637))) (node (node (lf 83418980840616371656237074) (lf 3482023) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 105015777091751) (lf 131954281152576) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443416787) (lf 1071953478740197424) (lf 16443416787) (lf 16443416787)) (node (lf 132507191877809) (lf 8707800041680603316260) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84122774184073) (lf 112160789856286) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559197) (lf 9372026976508780085344) (lf 12953559197) (lf 12953559197)) (node (lf 1728715) (lf 1153059507275825232) (lf 1728715) (lf 1728715)) (node (lf 17248985321) (lf 8781695121958818873412) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 9463472261) (lf 3391763) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 123155503644696) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 936833944174329870) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 8560172030501967134728) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797121271134789636) (lf 3408201) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 105564995961004) (lf 7084360459103108497438) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040730767) (lf 891802896575283236) (lf 16040730767) (lf 16040730767)) (node (lf 1957999) (lf 9076680871163843870740) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670533) (lf 3391869) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772813337) (lf 6641611587432091074604) (lf 31339772813337) (lf 31339772813337)) (node (lf 12618104422856248672326) (lf 1062950677531951160) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986896979) (lf 8560118009296671146032) (lf 7986896979) (lf 7986896979))) (node (node (lf 1269907) (lf 2080894) (lf 1269907) (lf 1269907)) (node (lf 17114341567) (lf 828747552714588168) (lf 17114341567) (lf 17114341567)) (node (lf 15101305045) (lf 1130538762238869612) (lf 15101305045) (lf 15101305045)) (node (lf 1711438234930348092) (lf 8781695128555888640080) (lf 1711438234930348092) (lf 1711438234930348092)))) (node (node (node (lf 1543626759) (lf 3227941) (lf 1543626759) (lf 1543626759)) (node (lf 130304007577765) (lf 7822284261949826400280) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399305) (lf 792718756500865044) (lf 14027399305) (lf 14027399305)) (node (lf 15638257831) (lf 9076734907762302648328) (lf 15638257831) (lf 15638257831))) (node (node (lf 1215988393071165446) (lf 3424599) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 31339638579237) (lf 8265105202209998159902) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192781) (lf 1130500274633703462) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 7231952421693516349462) (lf 17114718439) (lf 17114718439))) (node (node (lf 47832446984211) (lf 94568200896536) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416622745) (lf 7084369475098456277038) (lf 12416622745) (lf 12416622745)) (node (lf 14430150857) (lf 1130534361507938372) (lf 14430150857) (lf 14430150857)) (node (lf 69826975260759) (lf 9076861030542101807152) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 855771350710796430) (lf 131953073193006) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9445602264933595545776) (lf 1107970729612066824) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1827031) (lf 7305550239107557474312) (lf 1827031) (lf 1827031)) (lf 8658083953))) (node (node (node (lf 7305658333200028598407) (lf 3211569) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34637770711055) (lf 109961632350236) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162629) (lf 1130538756333289492) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789404873) (lf 7674638245168773726220) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10134659219) (lf 3342691) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 109963242962996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 1107976778201088038) (lf 5839167571) (lf 5839167571)) (node (lf 70926084186161) (lf 8560226081394077073430) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7895918115861830975622) (lf 98966515908636) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466523) (lf 7527136373262611120182) (lf 1466523) (lf 1466523)) (node (lf 1646745) (lf 1098987171132375110) (lf 1646745) (lf 1646745)) (node (lf 17114783927) (lf 9076861034940148318264) (lf 17114783927) (lf 17114783927))) (node (node (lf 1351717) (lf 109964048269376) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 1130504670935449612) (lf 125908377247941) (lf 125908377247941)) (node (lf 942181) (lf 6789077433839769534472) (lf 942181) (lf 942181)) (lf 17248952513)))) (node (node (node (node (lf 80273610948740) (lf 3227913) (lf 80273610948740) (lf 80273610948740)) (node (lf 100617059360903) (lf 6641530511643681980440) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 698140415144149006) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564549) (lf 9445525674049088651272) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3178821) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688749) (lf 94568603549726) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854109071898132676) (lf 1130534358420930582) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016382146554406048989228) (lf 7231952420594004721684) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516071190675) (lf 3309941) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669463) (lf 117661166649416) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832804037) (lf 1107982275759226928) (lf 14832804037) (lf 14832804037)) (node (lf 141303419347153) (lf 9445669804630327558180) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12416393367) (lf 139648580960286) (lf 12416393367) (lf 12416393367)) (node (lf 864795044384964764) (lf 698136016694919176) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1663131) (lf 1130534363923857512) (lf 1663131) (lf 1663131)) (node (lf 16443580601) (lf 8560226107782356140102) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 10000375941) (lf 3211543) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 7084324427007554584600) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399367) (lf 1062934733740933134) (lf 14027399367) (lf 14027399367)) (node (lf 7986815079) (lf 9076680864566774104072) (lf 7986815079) (lf 7986815079))) (node (node (lf 112710479093893) (lf 3490125) (lf 112710479093893) (lf 112710479093893)) (node (lf 131954281685166) (lf 7527091324072197799966) (lf 131954281685166) (lf 131954281685166)) (node (lf 14966907023) (lf 1044925283906158628) (lf 14966907023) (lf 14966907023)) (node (lf 13503584177088541573222) (lf 9076689878363098628116) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 7822122132367603810436) (lf 3506557) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11511056563710617616408) (lf 7822230229749414133804) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 16577650899) (lf 1130537659237564472) (lf 16577650899) (lf 16577650899)) (node (lf 16577880243) (lf 8560172052492199690288) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127663780156267462668) (lf 105564659515436) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819226783) (lf 891797947497889800) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 1108016360619688046) (lf 14832803997) (lf 14832803997)) (node (lf 70927023792239) (lf 9076861048134287851600) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 4764917767) (lf 3162407) (lf 4764917767) (lf 4764917767)) (node (lf 130303739076749) (lf 8265105198911463276568) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 1130511268542185492) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 9003056017858387312648) (lf 16577781959) (lf 16577781959))) (node (node (lf 9961448981879698046982) (lf 3473755) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 64325255864357) (lf 98967589650476) (lf 64325255864357) (lf 64325255864357)) (node (lf 1513271053890756680) (lf 891803996086911014) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129856946281) (lf 9445561710542689075222) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84023517546408279848181766) (lf 105563317338136) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 516139) (lf 9372026949020989390894) (lf 516139) (lf 516139)) (node (lf 1843415) (lf 1130538759554515012) (lf 1843415) (lf 1843415)) (node (lf 69826975031351) (lf 8560172056890246201400) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8191210140077751713934) (lf 109963242962996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620096901296) (lf 698136016963354636) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1826975) (lf 6051198663690790535176) (lf 1826975) (lf 1826975)) (lf 70927023743041))) (node (node (node (lf 9740205143286557491204) (lf 3424565) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 105015240155303) (lf 131951865233436) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344237589254090412032012) (lf 747682760361295894) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080992019110461640) (lf 7674584203072756809742) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14161207443) (lf 3260777) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 123157382692916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 828759098861748272) (lf 16309215443) (lf 16309215443)) (node (lf 62129454063665) (lf 9445777883324803252246) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7896026205551422750854) (lf 112160655638556) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056347) (lf 9371864829330008408128) (lf 2056347) (lf 2056347)) (node (lf 680011) (lf 1153059506604736582) (lf 680011) (lf 680011)) (node (lf 140204310421687) (lf 8707755023276515573828) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 99517413499013) (lf 131954281152576) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026932878649892996) (lf 1130512367516958732) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1594336947366314084) (lf 8559964864919107715080) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3162371))))) (node (node (node (node (node (lf 90117) (lf 3260675) (lf 90117) (lf 90117)) (node (lf 125356406571173) (lf 131954818023496) (lf 125356406571173) (lf 125356406571173)) (node (lf 1468229558448218118) (lf 1062934733606715404) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1990887) (lf 9445408580458776805384) (lf 1990887) (lf 1990887))) (node (node (lf 110511187370119) (lf 3178809) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403384971431) (lf 7527046286976412385308) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323595) (lf 882790749182656534) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 9076861011850404134926) (lf 15906726091) (lf 15906726091))) (node (node (lf 46731190509587) (lf 3162479) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424767508519) (lf 112162400469046) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135158341) (lf 1130512369932877872) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192107217) (lf 7674638258362913259556) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1677910025) (lf 1294366) (lf 1677910025) (lf 1677910025)) (node (lf 4094074909) (lf 8855401035659521736776) (lf 4094074909) (lf 4094074909)) (node (lf 1810635) (lf 1071971070926241872) (lf 1810635) (lf 1810635)) (node (lf 16577896633) (lf 8560226106682844512324) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4630585349) (lf 3195149) (lf 4630585349) (lf 4630585349)) (node (lf 126455515504774) (lf 7084261376612771282968) (lf 126455515504774) (lf 126455515504774)) (node (lf 57729259986953) (lf 792718756098211854) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 8707691939896383438856) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 3162439) (lf 1155085) (lf 1155085)) (node (lf 1369155862660497452) (lf 123155906297886) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 8707854109071898083468) (lf 1130494776941264932) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057627309) (lf 9002839851673342902292) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 86321931657349) (lf 3277175) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 117661435084876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206597) (lf 1130511270958104632) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419117745) (lf 8707655927592038826022) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 828746454143238280) (lf 1572928) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228309023) (lf 1130485978969063432) (lf 4228309023) (lf 4228309023)) (node (lf 6510321693) (lf 1153059508886437992) (lf 6510321693) (lf 6510321693)) (node (lf 1908921) (lf 8707908146763358076998) (lf 1908921) (lf 1908921)))) (node (node (node (lf 13221798021) (lf 3490077) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 7084360455804573614104) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128106595147913) (lf 1130538755930636302) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 8781541966586139164680) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828891447050372) (lf 3391829) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12148170899) (lf 7896071241543333707806) (lf 12148170899) (lf 12148170899)) (node (lf 1071971074081079438) (lf 1098968479434702884) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507192090799) (lf 9076843000750429503508) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 7822320301741961707564) (lf 101717107974297) (lf 101717107974297)) (node (lf 14430036119) (lf 936856485035114564) (lf 14430036119) (lf 14430036119)) (node (lf 7852433461) (lf 8707800048277673082928) (lf 7852433461) (lf 7852433461))) (node (node (lf 990895282651873428) (lf 139649520484396) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 70922862534705) (lf 1130531058946473992) (lf 70922862534705) (lf 70922862534705)) (node (lf 6510338079) (lf 1153059509691744372) (lf 6510338079) (lf 6510338079)) (node (lf 141304358953199) (lf 9076897092324469669996) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13355786375) (lf 3326247) (lf 13355786375) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 6715326497336932417564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 1044920335634071572) (lf 13758980235) (lf 13758980235)) (node (lf 13282160193960349040712) (lf 9076861008551869251592) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10671480967) (lf 3490145) (lf 10671480967) (lf 10671480967)) (node (lf 99517816152213) (lf 109962840309806) (lf 99517816152213) (lf 99517816152213)) (node (lf 16174948553) (lf 1130531060959739942) (lf 16174948553) (lf 16174948553)) (node (lf 62129856913489) (lf 8781532967083465801750) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782161559) (lf 123155503644696) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548443) (lf 7822284277342989189172) (lf 1548443) (lf 1548443)) (node (lf 1843413) (lf 1044943972181000219) (lf 1843413) (lf 1843413)) (node (lf 13798700558169410289718) (lf 8560181064089500958776) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 6509813785) (lf 105565330604086) (lf 6509813785) (lf 6509813785)) (node (lf 11953940565911115726917) (lf 738675560435449868) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 15101321425) (lf 7674512142180183867400) (lf 15101321425) (lf 15101321425)) (lf 17249067249)))) (node (node (node (node (lf 1161938600137375748) (lf 3326211) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1368103) (lf 139651667968076) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 1098963530625744908) (lf 15503794375) (lf 15503794375)) (node (lf 7315726437) (lf 8707610875103090622472) (lf 7315726437) (lf 7315726437))) (node (node (lf 109960357789828) (lf 3359035) (lf 109960357789828) (lf 109960357789828)) (node (lf 131404458745999) (lf 7527082315773431414812) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510062301381) (lf 936833944711200790) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194667) (lf 8559964871516177481748) (lf 7584194667) (lf 7584194667))) (node (node (lf 29139004465157) (lf 3342703) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407855638) (lf 109964048269376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509879316) (lf 1130531061630828592) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192074417) (lf 7674737337554715590692) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3825410069) (lf 100066161770526) (lf 3825410069) (lf 3825410069)) (node (lf 499741) (lf 9371909871923351961676) (lf 499741) (lf 499741)) (node (lf 1827019) (lf 1107999867945271376) (lf 1827019) (lf 1827019)) (node (lf 2023657) (lf 9076734940747651481668) (lf 2023657) (lf 2023657)))) (node (node (node (lf 2483200005) (lf 3211535) (lf 2483200005) (lf 2483200005)) (node (lf 3154485291) (lf 105563317338136) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 1130511268139532302) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 9445561702846107680776) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887652997285959254020) (lf 3293511) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 132503030849709) (lf 8855211861385427648542) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966988999) (lf 1130504672546062372) (lf 14966988999) (lf 14966988999)) (node (lf 1080994218401956012) (lf 7674728321559367811092) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 117108257235077) (lf 3187075) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 131956428636256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 1130517868027969592) (lf 1761367) (lf 1761367)) (node (lf 9445818464106941382832) (lf 9076861025044543668262) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 221203) (lf 1753174) (lf 221203) (lf 221203)) (node (lf 12953575607) (lf 1130494775062216712) (lf 12953575607) (lf 12953575607)) (node (lf 761933) (lf 1130537662727225452) (lf 761933) (lf 761933)) (node (lf 2056427) (lf 9076861042636729712710) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1543577607) (lf 3244321) (lf 1543577607) (lf 1543577607)) (node (lf 95119232770189) (lf 7379517368183718068248) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012101) (lf 1130493676355878932) (lf 15638012101) (lf 15638012101)) (node (lf 16040927463) (lf 8560226073697495678984) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 3539285) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 7896125284738862252062) (lf 16308920467) (lf 16308920467)) (node (lf 1712209) (lf 1153011674963247140) (lf 1712209) (lf 1712209)) (node (lf 140203907735727) (lf 9445831925420820168724) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47832447000599) (lf 85772107743256) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639129) (lf 9371864818334892130348) (lf 12416639129) (lf 12416639129)) (node (lf 135804116066455) (lf 1062957274601717828) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443416757) (lf 8781695110963702595632) (lf 16443416757) (lf 16443416757))) (node (node (lf 2080563215) (lf 109962840309806) (lf 2080563215) (lf 2080563215)) (node (lf 141300197744817) (lf 1130534357481406472) (lf 141300197744817) (lf 141300197744817)) (node (lf 1843423) (lf 9076428662987640897544) (lf 1843423) (lf 1843423)) (lf 9445881521099197104318))) (node (node (node (lf 11208417415) (lf 3506477) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060967) (lf 9371657643955939688476) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388921925) (lf 1071941933398343700) (lf 44535388921925) (lf 44535388921925)) (node (lf 1621357445551800392) (lf 6493920523659648335884) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1204243) (lf 3228003) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 139649654702126) (lf 134702591025301) (lf 134702591025301)) (node (lf 132506252353737) (lf 1130534359494672422) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084186217) (lf 8560181045397803286550) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 118208171532423) (lf 1277980) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564827) (lf 9371864822732938641460) (lf 1564827) (lf 1564827)) (node (lf 1745049) (lf 1130533262130511942) (lf 1745049) (lf 1745049)) (node (lf 16577880247) (lf 8707800052675719594040) (lf 16577880247) (lf 16577880247))) (node (node (lf 6510092317) (lf 117659958689846) (lf 6510092317) (lf 6510092317)) (node (lf 117111747322053) (lf 792718755963994124) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564942032) (lf 9002677715489687502856) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304358904001)))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1138823) (lf 1138823)) (node (lf 1324114368627269638) (lf 131956428636256) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 14430036103) (lf 1153006726154289164) (lf 14430036103) (lf 14430036103)) (node (lf 7852630117) (lf 7674638242969750470664) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 3350935) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 7822338307344378200092) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 1062934734277804054) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194605) (lf 7674584206371291693076) (lf 7584194605) (lf 7584194605))) (node (node (lf 83418980840614172431630340) (lf 3178869) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015777091735) (lf 139650862661696) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916693) (lf 1130534360165761072) (lf 14295916693) (lf 14295916693)) (node (lf 141303419347177) (lf 8781587017975575740452) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101715094462613) (lf 116558836432926) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685058221) (lf 138004547862555) (lf 12685058221) (lf 12685058221)) (node (lf 2056403) (lf 1062977065811017832) (lf 2056403) (lf 2056403)) (node (lf 2105589) (lf 9076843027138708570180) (lf 2105589) (lf 2105589)))) (node (node (node (lf 10000343173) (lf 3277077) (lf 10000343173) (lf 10000343173)) (node (lf 15772016811) (lf 131951596797976) (lf 15772016811) (lf 15772016811)) (node (lf 13490512069) (lf 1130517865209397262) (lf 13490512069) (lf 13490512069)) (node (lf 9003074085041038983332) (lf 8707745983091911983112) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95118293049483) (lf 3457353) (lf 95118293049483) (lf 95118293049483)) (node (lf 1080969475564880044) (lf 7527082316872943042590) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16040681671) (lf 1130512369127571492) (lf 16040681671) (lf 16040681671)) (node (lf 69826572574827) (lf 7674737328758622568468) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117110136348821) (lf 3416479) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558553) (lf 7379481350381815316524) (lf 35737953558553) (lf 35737953558553)) (node (lf 12617996332616565440534) (lf 1130533261190987832) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577896691) (lf 8707691961886615994416) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269899) (lf 95669054717996) (lf 1269899) (lf 1269899)) (node (lf 12819292335) (lf 1130504670667014152) (lf 12819292335) (lf 12819292335)) (node (lf 15101305037) (lf 1153059509154873452) (lf 15101305037) (lf 15101305037)) (node (lf 1711438234393477180) (lf 9076843033735778336848) (lf 1711438234393477180) (lf 1711438234393477180)))) (node (node (node (lf 2617368583) (lf 3260709) (lf 2617368583) (lf 2617368583)) (node (lf 103915728511117) (lf 8855301930079440338968) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035209) (lf 1130500273425743892) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 9445669789237164769288) (lf 16577847527) (lf 16577847527))) (node (node (lf 1215997189164187654) (lf 3490135) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 64324987412501) (lf 9371909846634584522782) (lf 64324987412501) (lf 64324987412501)) (node (lf 62128917192777) (lf 1130504672680280102) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718383) (lf 7305739397988488773654) (lf 17114718383) (lf 17114718383))) (node (node (lf 47832447049751) (lf 95667712540696) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526425) (lf 7527091332868290822190) (lf 12953526425) (lf 12953526425)) (node (lf 1761493) (lf 1098986071620747332) (lf 1761493) (lf 1761493)) (node (lf 69826975260727) (lf 9445795912016963928112) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 999886538786652302) (lf 139649654702126) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620231151800) (lf 1130538755527983112) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17114587351) (lf 8559928836122088685576) (lf 17114587351) (lf 17114587351)) (lf 8658083937))) (node (node (node (lf 1122313) (lf 3244337) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 112160655638556) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 1153059503249293332) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257865) (lf 8707800028486463782924) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013707411) (lf 3178857) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 112162266251316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 1130538757541249062) (lf 14430150867) (lf 14430150867)) (node (lf 62129722499121) (lf 8707800033984021921814) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7896026205551489900690) (lf 100066027552796) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056371) (lf 7896125297933001785398) (lf 2056371) (lf 2056371)) (node (lf 1008923978503880856) (lf 1130537660177088582) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16577781943) (lf 9445840952411284226104) (lf 16577781943) (lf 16577781943))) (node (node (lf 1315079681447600132) (lf 112163071557696) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 117111747289221) (lf 882790748511567884) (lf 117111747289221) (lf 117111747289221)) (node (lf 876647) (lf 7231799291609604079624) (lf 876647) (lf 876647)) (lf 17248821441)))) (node (node (node (node (lf 1089541) (lf 3260681) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 7084252369413516525592) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 1130485979371716622) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 7231952413996934955016) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 3195205) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446959) (lf 95668115193886) (lf 62126769446959) (lf 62126769446959)) (node (lf 8117504253868195217548) (lf 1107970730551590934) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873101) (lf 7305739396888977145876) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117108257235091) (lf 3162487) (lf 117108257235091) (lf 117108257235091)) (node (lf 100617327796375) (lf 123158724870216) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832803989) (lf 1130538758212337712) (lf 14832803989) (lf 14832803989)) (node (lf 141303419347121) (lf 8707908128071660404772) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 101715094446217) (lf 1409068) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592311) (lf 1130481580922486792) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956932425629850) (lf 1099005862830047336) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2007225) (lf 8707800060372300988486) (lf 2007225) (lf 2007225)))) (node (node (node (lf 11074117765) (lf 3277079) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416805) (lf 7379472332187444281368) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035271) (lf 1130533258372415502) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274567) (lf 9445615746041636225032) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552835717) (lf 3178833) (lf 112711552835717) (lf 112711552835717)) (node (lf 131954281685164) (lf 8855256897381701435422) (lf 131954281685164) (lf 131954281685164)) (node (lf 16040648847) (lf 1130531060825522212) (lf 16040648847) (lf 16040648847)) (node (lf 13503521126143666995246) (lf 9445624759837960749076) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7822230220957885309074) (lf 3539325) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1405154423445291032) (lf 8264952087519248678956) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14430134423) (lf 1130538758749208632) (lf 14430134423) (lf 14430134423)) (node (lf 9224480056519836713138) (lf 9445615768031868780592) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 103914386137229) (lf 109962706092076) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325167) (lf 1130512367248523272) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 1130538762373087342) (lf 14832738461) (lf 14832738461)) (node (lf 69826975227999) (lf 8781713156148537688168) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 4765048839) (lf 3211559) (lf 4765048839) (lf 4765048839)) (node (lf 6936768500368374268044) (lf 9371909843336049639448) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7181279307) (lf 891797948303196180) (lf 7181279307) (lf 7181279307)) (node (lf 16577781927) (lf 9076842994153359736840) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911371) (lf 3318163) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864341) (lf 109962706092076) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027432137) (lf 1130512369261789222) (lf 14027432137) (lf 14027432137)) (node (lf 70926084202605) (lf 7305793441184017317910) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 87421443301523) (lf 109961363914776) (lf 87421443301523) (lf 87421443301523)) (node (lf 11584834534455200006170) (lf 7822239241346715402292) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101255833) (lf 1153029267149291588) (lf 15101255833) (lf 15101255833)) (node (lf 65427854778423) (lf 8707746009480191049784) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 2080612377) (lf 112162266251316) (lf 2080612377) (lf 2080612377)) (node (lf 1613893) (lf 698139315498287116) (lf 1613893) (lf 1613893)) (node (lf 17114587295) (lf 6493920521460625080328) (lf 17114587295) (lf 17114587295)) (lf 70927023611969))) (node (node (node (lf 1188989884648439812) (lf 3506485) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 97318524477583) (lf 139648446742556) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827885064449117683724) (lf 1130494776001740822) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1925227) (lf 7305793436785970806798) (lf 1925227) (lf 1925227))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 131953475846196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 1130504673351368752) (lf 14430134419) (lf 14430134419)) (node (lf 70926083956785) (lf 9076861016248450646038) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1253401) (lf 116558702215196) (lf 1253401) (lf 1253401)) (node (lf 9224227824150015983770) (lf 9371900858127027437632) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 679963) (lf 1044949473161969744) (lf 679963) (lf 679963)) (node (lf 9372058511608756486326) (lf 8781541999571487998020) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 125906229502117) (lf 139650862661696) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276696404100) (lf 936833944040112140) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1892581) (lf 8707538817509052563464) (lf 1892581) (lf 1892581)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 125355869642884) (lf 139651399532616) (lf 125355869642884) (lf 125355869642884)) (node (lf 12027736550504451858438) (lf 1130533258238197772) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1990891) (lf 7674584199774221926408) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370117) (lf 3211577) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403384971407) (lf 8855211860285916020764) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082829) (lf 1130511268676403222) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 6789077440436839301140) (lf 16040943787) (lf 16040943787))) (node (node (lf 29139004497941) (lf 3211631) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508503) (lf 117659958689846) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 936845489918836784) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107185) (lf 7674674287159932289060) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3825410071) (lf 94568603549726) (lf 3825410071) (lf 3825410071)) (node (lf 499765) (lf 8855446071655795523656) (lf 499765) (lf 499765)) (node (lf 2056413) (lf 1130534362313244752) (lf 2056413) (lf 2056413)) (node (lf 17249001705) (lf 8707800059272789360708) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1409392645) (lf 3244301) (lf 1409392645) (lf 1409392645)) (node (lf 126456052375686) (lf 8264852997332330070040) (lf 126456052375686) (lf 126456052375686)) (node (lf 57729796874309) (lf 1130500273023090702) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 8781478916191355863048) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957888523) (lf 3211591) (lf 24740957888523) (lf 24740957888523)) (node (lf 1369155863667154990) (lf 131951999451166) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14027415751) (lf 792723704772952100) (lf 14027415751) (lf 14027415751)) (node (lf 1080994218402152652) (lf 9076626827968315326484) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 99516339658901) (lf 3309943) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925142) (lf 131955086458956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 891813891691561016) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445818464107210014928) (lf 9445561719338782097446) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1269787) (lf 1638472) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 738675560167014408) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 1071986464089030764) (lf 6241820749) (lf 6241820749)) (node (lf 1153056760913526968) (lf 9003056051943247773766) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 7231862348606289805445) (lf 3522845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90673421238059478307651596) (lf 7379508360984463310872) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399365) (lf 1153059502846640142) (lf 14027399365) (lf 14027399365)) (node (lf 7986798663) (lf 9002902895471056437256) (lf 7986798663) (lf 7986798663))) (node (node (lf 918828892453707914) (lf 3424597) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16308936883) (lf 8855301933377975222302) (lf 16308936883) (lf 16308936883)) (node (lf 1071978771065159822) (lf 1130537657895387172) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175194343) (lf 9076861015148939018260) (lf 16175194343) (lf 16175194343))) (node (node (lf 17044108140563) (lf 3473791) (lf 17044108140563) (lf 17044108140563)) (node (lf 12416639157) (lf 8855337969871575646252) (lf 12416639157) (lf 12416639157)) (node (lf 16577650839) (lf 1130517868833275972) (lf 16577650839) (lf 16577650839)) (node (lf 13724904574675183108148) (lf 8781587024572645507120) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 990895282651873420) (lf 98967723868206) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8657575993) (lf 1062934733338279944) (lf 8657575993) (lf 8657575993)) (node (lf 8523604055) (lf 1153059509825962102) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099734106334) (lf 9445840980998586548332) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10134610055) (lf 3375405) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488437388) (lf 7084261378811794538524) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1925323) (lf 1130531059751780372) (lf 1925323) (lf 1925323)) (node (lf 1621357445551800420) (lf 9445795890026731372552) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11745222791) (lf 3514795) (lf 11745222791) (lf 11745222791)) (node (lf 103916265447589) (lf 112161863598126) (lf 103916265447589) (lf 103916265447589)) (node (lf 16175079633) (lf 1062940781927301158) (lf 16175079633) (lf 16175079633)) (node (lf 62129856913457) (lf 9076680872263355498518) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615985488019) (lf 131951596797976) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056381) (lf 7527172400960118521908) (lf 2056381) (lf 2056381)) (node (lf 15101239449) (lf 1044943975603830854) (lf 15101239449) (lf 15101239449)) (node (lf 13798732086115580952630) (lf 8707755016679445807160) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 6510092319) (lf 109963377180726) (lf 6510092319) (lf 6510092319)) (node (lf 11953868503918762827780) (lf 1130493675819008012) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 17248821471) (lf 8559955857719852957704) (lf 17248821471) (lf 17248821471)) (lf 17249067233)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 56628540203047) (lf 131955623329876) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512007) (lf 1130537656284774412) (lf 13490512007) (lf 13490512007)) (node (lf 7852597349) (lf 6789194527430081380360) (lf 7852597349) (lf 7852597349))) (node (node (lf 900803497552822404) (lf 3391803) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7010555477762724118670) (lf 7822284264148849655836) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323589) (lf 1130517865746268182) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742797) (lf 8707538824106122330132) (lf 7315742797) (lf 7315742797))) (node (node (lf 46732801187861) (lf 3375473) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730988573316399126) (lf 112163071557696) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12544308438262509764628) (lf 1062946279485440048) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 141303419363537) (lf 8707755005684329529380) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 31337759285257) (lf 105563719991326) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559221) (lf 9372026965513663807564) (lf 12953559221) (lf 12953559221)) (node (lf 2056415) (lf 1130538760359821392) (lf 2056415) (lf 2056415)) (node (lf 16577798329) (lf 9445669822222513602628) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4630683653) (lf 3244303) (lf 4630683653) (lf 4630683653)) (node (lf 11745468587) (lf 109961363914776) (lf 11745468587) (lf 11745468587)) (node (lf 12101424440460528091144) (lf 891797947900542990) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16443547845) (lf 7305793433487435923464) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887797112474035109892) (lf 3342663) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 132504104607919) (lf 6715398556030482104350) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040730823) (lf 882795697320525860) (lf 16040730823) (lf 16040730823)) (node (lf 1067481769849749676) (lf 8560172037099036901396) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136316053) (lf 3219847) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515577) (lf 139653010145376) (lf 1515577) (lf 1515577)) (node (lf 65426781003847) (lf 1044936279022436408) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445818463007429755056) (lf 7305739412282139934768) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1286299) (lf 1835104) (lf 1286299) (lf 1286299)) (node (lf 12953575599) (lf 792718755695558664) (lf 12953575599) (lf 12953575599)) (node (lf 6241755165) (lf 1108015258624950299) (lf 6241755165) (lf 6241755165)) (node (lf 8658002029) (lf 9445840960107865620550) (lf 8658002029) (lf 8658002029)))) (node (node (node (lf 2617319431) (lf 3178789) (lf 2617319431) (lf 2617319431)) (node (lf 103915728511141) (lf 9371765728147973521432) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490495625) (lf 747682760227078164) (lf 13490495625) (lf 13490495625)) (node (lf 16577798375) (lf 8707800026287440527368) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603750411) (lf 3359063) (lf 25840603750411) (lf 25840603750411)) (node (lf 1089971177462849682) (lf 8855355976573503766558) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 53331750395977) (lf 1153059504323035172) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194287) (lf 7674584207470803320854) (lf 16175194287) (lf 16175194287))) (node (node (lf 30238650327059) (lf 86871619387416) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115288703129) (lf 9372026947921477763116) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798001593970114710) (lf 1130533261996294212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1103514964915290292) (lf 8781713125362212110384) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 86441664369572064459407374) (lf 112161863598126) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197695665) (lf 1098963530357309448) (lf 141300197695665) (lf 141300197695665)) (node (lf 17114603743) (lf 5460875831733246869512) (lf 17114603743) (lf 17114603743)) (lf 9408965512754617893054))) (node (node (node (lf 13355901063) (lf 3457327) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060943) (lf 98966515908636) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388921869) (lf 1130534358286712852) (lf 44535388921869) (lf 44535388921869)) (node (lf 1621357445551784008) (lf 8707529812508821061644) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 1543675923) (lf 3260771) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 100067638165556) (lf 103915996881045) (lf 103915996881045)) (node (lf 1080987069898653896) (lf 1098969578946330662) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722695761) (lf 8707754997987748134934) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782210711) (lf 94568469331996) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056383) (lf 9371900851529957670964) (lf 2056383) (lf 2056383)) (node (lf 1843401) (lf 1071965573368102982) (lf 1843401) (lf 1843401)) (node (lf 17114783975) (lf 8707908139066776682552) (lf 17114783975) (lf 17114783975))) (node (node (lf 6510092313) (lf 131953610063926) (lf 6510092313) (lf 6510092313)) (node (lf 125907840344261) (lf 1130500272888872972) (lf 125907840344261) (lf 125907840344261)) (node (lf 843877) (lf 9076464691784659927048) (lf 843877) (lf 843877)) (lf 141304358772929)))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 1204359) (lf 1204359)) (node (lf 1324114369164140550) (lf 139654083887216) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1035945575462789254) (lf 1153059502712422412) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7315693637) (lf 8560081958509419560968) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 3408193) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 8855355975473992138780) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 1130533258909286422) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722466349) (lf 6789194534027151147028) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 83418980840616371656237060) (lf 3195253) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101717107859607) (lf 112163608428616) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319301) (lf 1098975076504469552) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507057856721) (lf 9002947946860493013028) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268893333) (lf 123155906297886) (lf 10268893333) (lf 10268893333)) (node (lf 12685058205) (lf 698134917183275016) (lf 12685058205) (lf 12685058205)) (node (lf 1728667) (lf 1130533264412213352) (lf 1728667) (lf 1728667)) (node (lf 17248985273) (lf 9445777908613570691140) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 11074084997) (lf 3293461) (lf 11074084997) (lf 11074084997)) (node (lf 1053937981860438154) (lf 139648178307096) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128106595147973) (lf 1044920335231418382) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 8781532959386884407304) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093899) (lf 3391821) (lf 112710479093899) (lf 112710479093899)) (node (lf 131953275027628) (lf 7084369466302363254814) (lf 131953275027628) (lf 131953275027628)) (node (lf 13624729743) (lf 936838892849070116) (lf 13624729743) (lf 13624729743)) (node (lf 69826572574823) (lf 8560181044298291658772) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136283269) (lf 3441021) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953542169) (lf 7084360466799689891884) (lf 35737953542169) (lf 35737953542169)) (node (lf 12618104422856248672278) (lf 1071957876786708536) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443662547) (lf 7305793455477668479024) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286173) (lf 98967589650476) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 882790748243132424) (lf 12819292319) (lf 12819292319)) (node (lf 15101304989) (lf 1099009161364930670) (lf 15101304989) (lf 15101304989)) (node (lf 1711431637323710524) (lf 8781713142954398154832) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 4764852231) (lf 3309861) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577741) (lf 9371810764144247308312) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012041) (lf 1130504671472320532) (lf 15638012041) (lf 15638012041)) (node (lf 16040911047) (lf 8707908112678497615880) (lf 16040911047) (lf 16040911047))) (node (node (lf 1215997190170861578) (lf 3359067) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 33538930286629) (lf 9372026940224896368670) (lf 33538930286629) (lf 33538930286629)) (node (lf 1513262256791060552) (lf 882796796832153638) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 9372026984762366017710) (lf 7674674279463350894614) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 84022336846697872777953286) (lf 98966247473176) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 864792845495992472) (lf 7896026214343152943150) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14430150809) (lf 1130537660042870852) (lf 14430150809) (lf 14430150809)) (node (lf 65428660084791) (lf 7305793459875714990136) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 999903581552459926) (lf 100067638165556) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151792) (lf 1153006725885853704) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 14967038111) (lf 8707502788712033533960) (lf 14967038111) (lf 14967038111)) (lf 8658083905))) (node (node (node (lf 40133852209159) (lf 3309873) (lf 40133852209159) (lf 40133852209159)) (node (lf 91277957943850287122169870) (lf 116558702215196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162573) (lf 738675561106538518) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145189) (lf 8707908114877520871436) (lf 16175145189) (lf 16175145189))) (node (node (lf 14161191059) (lf 3211625) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 116560312827956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309199059) (lf 1153012774474874918) (lf 16309199059) (lf 16309199059)) (node (lf 70926084153425) (lf 8707908120375079010326) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 7896026202252887867526) (lf 105563585773596) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1400987) (lf 8855337980866691924032) (lf 1400987) (lf 1400987)) (node (lf 761931) (lf 1107994370387132486) (lf 761931) (lf 761931)) (node (lf 16577650871) (lf 7674737355146901635140) (lf 16577650871) (lf 16577650871))) (node (node (lf 1315106069726666756) (lf 116561118134336) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1026937276964864197) (lf 1130511268005314572) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 942183) (lf 7305586267904576503816) (lf 942183) (lf 942183)) (lf 141303419248833)))) (node (node (node (node (lf 872488965) (lf 3293449) (lf 872488965) (lf 872488965)) (node (lf 127005875298439) (lf 9371648634557661675544) (lf 127005875298439) (lf 127005875298439)) (node (lf 40136939708425) (lf 738675560569667598) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 7305739390291907379208) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3227973) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446957) (lf 100066161770526) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707800064226900869260) (lf 1130538756467507222) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873069) (lf 7674674278363839266836) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516339626131) (lf 3211639) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418967) (lf 131954818023496) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443416773) (lf 1153018272033013808) (lf 16443416773) (lf 16443416773)) (node (lf 132507057660081) (lf 8781695104366632828964) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268876937) (lf 1425454) (lf 10268876937) (lf 10268876937)) (node (lf 4362592303) (lf 698139315229851656) (lf 4362592303) (lf 4362592303)) (node (lf 6510321749) (lf 1130537662458789992) (lf 6510321749) (lf 6510321749)) (node (lf 2105577) (lf 9002947965552190685254) (lf 2105577) (lf 2105577)))) (node (node (node (lf 13221601413) (lf 3293463) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416781) (lf 7527046284777389129752) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455614601) (lf 1071941932995690510) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274535) (lf 7674737322161552801800) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552966797) (lf 3211601) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 9371765731446508404766) (lf 1466419) (lf 1466419)) (node (lf 16040845455) (lf 1062939682415673380) (lf 16040845455) (lf 16040845455)) (node (lf 13503584177088541573166) (lf 8560226080294565445652) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 7822230218758660702340) (lf 3359103) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1405158271937331224) (lf 7084369473998944649260) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 14967038151) (lf 1153059505665212472) (lf 14967038151) (lf 14967038151)) (node (lf 2007157) (lf 8560181059691454447664) (lf 2007157) (lf 2007157))) (node (node (lf 121506572181645) (lf 112161729380396) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325151) (lf 936833943771676680) (lf 17114325151) (lf 17114325151)) (node (lf 1008927826794610844) (lf 1153052356893474926) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 14093889002893308837950) (lf 9003074085033454960744) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 9597689991) (lf 3227943) (lf 9597689991) (lf 9597689991)) (node (lf 8707709976289488486564) (lf 9372026936926361485336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5167996939) (lf 1130512368053829652) (lf 5167996939) (lf 5167996939)) (node (lf 15503777959) (lf 9445777875628221857800) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480971) (lf 3375457) (lf 10671480971) (lf 10671480971)) (node (lf 64324987297813) (lf 112161729380396) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206733) (lf 936839992360697894) (lf 15101206733) (lf 15101206733)) (node (lf 62129856946257) (lf 7674728322658879438870) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 87421443301511) (lf 112160387203096) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564861) (lf 7896026217641687826484) (lf 1564861) (lf 1564861)) (node (lf 1761481) (lf 1153059506470518852) (lf 1761481) (lf 1761481)) (node (lf 13798732086116386390102) (lf 9076680890955053170744) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 4362330141) (lf 116560312827956) (lf 4362330141) (lf 4362330141)) (node (lf 46734412161093) (lf 1130484879725854732) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 6789068426640514777096) (lf 1843297) (lf 1843297)) (lf 8657969249))) (node (node (node (lf 9740205143286557491204) (lf 3522869) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403519221927) (lf 6641602571436743295004) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 792718756635082774) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 8560172033800502018062) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220629) (lf 3342697) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 139650057355316) (lf 1499191) (lf 1499191)) (node (lf 16309182611) (lf 882802294390292528) (lf 16309182611) (lf 16309182611)) (node (lf 111225898279995991998988336) (lf 9445795897723312766998) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1677910037) (lf 123155772080156) (lf 1677910037) (lf 1677910037)) (node (lf 4362575917) (lf 9371909865326282195008) (lf 4362575917) (lf 4362575917)) (node (lf 12765570287955020955674) (lf 1130531063778312272) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 17249001717) (lf 9002902928456405270596) (lf 17249001717) (lf 17249001717))) (node (node (lf 125905692565637) (lf 112163608428616) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276964839556) (lf 1130517865075179532) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1925349) (lf 8781325793804024987656) (lf 1925349) (lf 1925349)) (lf 3195139))))) (node (node (node (node (node (lf 90119) (lf 3293443) (lf 90119) (lf 90119)) (node (lf 125356406513796) (lf 116561923440716) (lf 125356406513796) (lf 125356406513796)) (node (lf 1468229559387742214) (lf 1071941932861472780) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 133056612319460) (lf 8707601867903835865096) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 83572078723204) (lf 3277113) (lf 83572078723204) (lf 83572078723204)) (node (lf 131404458746023) (lf 6715425576528734748700) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871749) (lf 891797948437413910) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 7305586274501646270484) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46731190542357) (lf 3244399) (lf 46731190542357) (lf 46731190542357)) (node (lf 30239992635415) (lf 123157516910646) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308438262509879364) (lf 1130517867491098672) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303419363561) (lf 7674728330355460833316) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 31337759301641) (lf 95668115193886) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094009373) (lf 9372026963314640552008) (lf 4094009373) (lf 4094009373)) (node (lf 1810587) (lf 1098992668690514000) (lf 1810587) (lf 1810587)) (node (lf 2105591) (lf 8781587035567761784900) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483134469) (lf 3260685) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981531652230) (lf 98966247473176) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120437257) (lf 828747553117241358) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 9002839845076273135624) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143932939) (lf 3227975) (lf 42333143932939) (lf 42333143932939)) (node (lf 1369155863667154988) (lf 7084324430306089467934) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 16040730827) (lf 1130500274499485732) (lf 16040730827) (lf 16040730827)) (node (lf 1080994218402152620) (lf 9445561709443177447444) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 117108525703317) (lf 3342711) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076626847213796245654) (lf 139651667968076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 1130512370469748792) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818464107210014896) (lf 8707800042780114944038) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 237595) (lf 1671244) (lf 237595) (lf 237595)) (node (lf 8523341871) (lf 1130493675550572552) (lf 8523341871) (lf 8523341871)) (node (lf 761941) (lf 1130534364192292972) (lf 761941) (lf 761941)) (node (lf 2089211) (lf 9076843028238220197958) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1105927) (lf 3359007) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 7822230218754297856024) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035269) (lf 698140415546802196) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798631) (lf 9076689871766028861448) (lf 7986798631) (lf 7986798631))) (node (node (lf 7527046286980775231620) (lf 3473749) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 9371810767442782191646) (lf 12282388627) (lf 12282388627)) (node (lf 1071978771065127054) (lf 1107975678689460260) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507192058031) (lf 9445795896623801139220) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 30238650343447) (lf 3506559) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288719513) (lf 9371846803936382615596) (lf 106115288719513) (lf 106115288719513)) (node (lf 118211661586583) (lf 1044942876092203076) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662517) (lf 9076734929752535203888) (lf 16443662517) (lf 16443662517))) (node (node (lf 8117414155484147122316) (lf 100067235512366) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8657575985) (lf 1130533257969762312) (lf 8657575985) (lf 8657575985)) (node (lf 6376054815) (lf 5460866824533992112136) (lf 6376054815) (lf 6376054815)) (lf 9445881521099734106302))) (node (node (node (lf 11208351879) (lf 3391789) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 7526983236581629083676) (lf 1433647) (lf 1433647)) (node (lf 1663115) (lf 1062934734143586324) (lf 1663115) (lf 1663115)) (node (lf 13282160193960349040712) (lf 9445804897225986129928) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11745353871) (lf 3162467) (lf 11745353871) (lf 11745353871)) (node (lf 101716973625493) (lf 117659421818926) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178579145) (lf 1130533259983028262) (lf 132505178579145) (lf 132505178579145)) (node (lf 70926084202545) (lf 9445615753738217619478) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 118208171532435) (lf 139648178307096) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564851) (lf 7896107282434980642868) (lf 1564851) (lf 1564851)) (node (lf 1745097) (lf 1130531063107223622) (lf 1745097) (lf 1745097)) (node (lf 17114783987) (lf 9445624779629170049080) (lf 17114783987) (lf 17114783987))) (node (node (lf 4362313753) (lf 112162400469046) (lf 4362313753) (lf 4362313753)) (node (lf 11953940561512800755716) (lf 747682759690207244) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15101305041) (lf 8707529810309797806088) (lf 15101305041) (lf 15101305041)) (lf 17249067201)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 1324087980348203014) (lf 139652204838996) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 127008023060679) (lf 1107970729880502284) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 7231916385199915925512) (lf 7047258181) (lf 7047258181))) (node (node (lf 109961364447366) (lf 3473723) (lf 109961364447366) (lf 109961364447366)) (node (lf 8781505959783715651750) (lf 7896071240443822080028) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 1044920335768289302) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742765) (lf 9445408587055846572052) (lf 7315742765) (lf 7315742765))) (node (node (lf 83417800140907063963435012) (lf 3408241) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107957927) (lf 123158187999296) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916741) (lf 1130533260654116912) (lf 14295916741) (lf 14295916741)) (node (lf 141303419363505) (lf 8560226089090658467876) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3825410057) (lf 109961766567966) (lf 3825410057) (lf 3825410057)) (node (lf 12953559213) (lf 9372026969911710318676) (lf 12953559213) (lf 12953559213)) (node (lf 1826971) (lf 1153035864219058256) (lf 1826971) (lf 1826971)) (node (lf 2023609) (lf 8707908145663846449220) (lf 2023609) (lf 2023609)))) (node (node (node (lf 4630814725) (lf 3293455) (lf 4630814725) (lf 4630814725)) (node (lf 11611234443) (lf 112160387203096) (lf 11611234443) (lf 11611234443)) (node (lf 12101532526851584983048) (lf 1130512367651176462) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16443547813) (lf 7674728314962298044424) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887797121270128132100) (lf 3375433) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 132504104607917) (lf 6715425577628246376478) (lf 132504104607917) (lf 132504104607917)) (node (lf 14027382927) (lf 1130511269615927332) (lf 14027382927) (lf 14027382927)) (node (lf 1080994217999302828) (lf 8707745989688981749780) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 99516339626117) (lf 3375485) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558581) (lf 139654083887216) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426780905495) (lf 1130531062167699512) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913395) (lf 7674674293757002055728) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302683) (lf 1966192) (lf 1302683) (lf 1302683)) (node (lf 12953575583) (lf 1130500272620437512) (lf 12953575583) (lf 12953575583)) (node (lf 761885) (lf 1108015261108060268) (lf 761885) (lf 761885)) (node (lf 1711438234930479196) (lf 8707908152260916215888) (lf 1711438234930479196) (lf 1711438234930479196)))) (node (node (node (lf 4764803079) (lf 3195173) (lf 4764803079) (lf 4764803079)) (node (lf 97318390243469) (lf 7527136356769936703512) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638077641) (lf 1130494775867523092) (lf 15638077641) (lf 15638077641)) (node (lf 15638257863) (lf 9002947931467330224136) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961448981879698046982) (lf 3408215) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1482805) (lf 9371864810638310735902) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 792724804284579878) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718443) (lf 7231871356900223533078) (lf 17114718443) (lf 17114718443))) (node (node (lf 47830836371475) (lf 1245208) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953526453) (lf 7527082325669036064814) (lf 12953526453) (lf 12953526453)) (node (lf 15101255893) (lf 1071964473856475204) (lf 15101255893) (lf 15101255893)) (node (lf 2023543) (lf 9003074054247129382960) (lf 2023543) (lf 2023543))) (node (node (lf 105014031999119) (lf 116559910174766) (lf 105014031999119) (lf 105014031999119)) (node (lf 869299194305118384) (lf 1130537656016338952) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321375) (lf 7231763262812585050120) (lf 15101321375) (lf 15101321375)) (lf 2105473))) (node (node (node (lf 13356032135) (lf 3178801) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 105563585773596) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551710789) (lf 1130537656821645332) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175145191) (lf 7674584201973245181964) (lf 16175145191) (lf 16175145191))) (node (node (lf 82814444134824463330082835) (lf 3309923) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322458773) (lf 105565196386356) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 1130537658029604902) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 9445624760937472376854) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6715326495144419672198) (lf 95667980976156) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466539) (lf 9372026952319524274228) (lf 1466539) (lf 1466539)) (node (lf 1843353) (lf 1130534361642156102) (lf 1843353) (lf 1843353)) (node (lf 17114783959) (lf 9445777902016500924472) (lf 17114783959) (lf 17114783959))) (node (node (lf 1297071879068287000) (lf 139650191573046) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 112713432342661) (lf 828747552983023628) (lf 112713432342661) (lf 112713432342661)) (node (lf 876645) (lf 9445399573259522048008) (lf 876645) (lf 876645)) (lf 17248952545)))) (node (node (node (node (lf 1204363) (lf 3211529) (lf 1204363) (lf 1204363)) (node (lf 10847144912193109417990) (lf 5829873772398985314328) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1646665) (lf 698139315632504846) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 8707655911099364409352) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885804043) (lf 3547567) (lf 2885804043) (lf 2885804043)) (node (lf 35737416622125) (lf 8855392004271011168284) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886822541) (lf 1071941933532561430) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315497005) (lf 8707655917696434176020) (lf 7315497005) (lf 7315497005))) (node (node (lf 86321931657363) (lf 3277173) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669479) (lf 116561655005256) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 1130537658700693552) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057856689) (lf 9076734923155465437220) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268893321) (lf 131951999451166) (lf 10268893321) (lf 10268893321)) (node (lf 12684992669) (lf 1130480481410842632) (lf 12684992669) (lf 12684992669)) (node (lf 2056395) (lf 1071984265065775208) (lf 2056395) (lf 2056395)) (node (lf 2007273) (lf 9076861041537218084932) (lf 2007273) (lf 2007273)))) (node (node (node (lf 13221568645) (lf 3162391) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 6641602569237720039448) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 1130531059349127182) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 9002893888271801679880) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293049477) (lf 3457357) (lf 95118293049477) (lf 95118293049477)) (node (lf 1080969475564880044) (lf 7379517371482252951582) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16040681615) (lf 1130517866685792292) (lf 16040681615) (lf 16040681615)) (node (lf 69826572574767) (lf 8707754996888236507156) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6641530511650192507012) (lf 3473789) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1405158271937331252) (lf 7527082324569524437036) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 14430134471) (lf 1130534360702631992) (lf 14430134471) (lf 14430134471)) (node (lf 16577880275) (lf 7674728336952530599984) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946329101) (lf 100067101294636) (lf 1946329101) (lf 1946329101)) (node (lf 17114325175) (lf 1130511267736879112) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 1130537662861443182) (lf 14832804045) (lf 14832804045)) (node (lf 2089087) (lf 9003074071839315427408) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617434119) (lf 3326245) (lf 2617434119) (lf 2617434119)) (node (lf 103915460010125) (lf 9371864807339775852568) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560226109437932765320) (lf 882790749048438804) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 8781695088973470040072) (lf 16040911015) (lf 16040911015))) (node (node (lf 1215997190170861574) (lf 3440987) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 31339638464533) (lf 95669054717996) (lf 31339638464533) (lf 31339638464533)) (node (lf 1513271052884082760) (lf 1130511269750145062) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1974385) (lf 8781478923887937257494) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546404981246148614) (lf 100065759117336) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499763) (lf 8855337970971087274030) (lf 499763) (lf 499763)) (node (lf 15101255881) (lf 1107993270875504708) (lf 15101255881) (lf 15101255881)) (node (lf 69826975162423) (lf 7674728341350577111096) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 999903581552459918) (lf 105565196386356) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231119024) (lf 1153059502443986952) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 2089183) (lf 5534689829625983565832) (lf 2089183) (lf 2089183)) (lf 70927023743073))) (node (node (node (lf 1188963496369373188) (lf 3375413) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 97318524510375) (lf 123155772080156) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551661581) (lf 1130493676490096662) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145161) (lf 9076861010750892507148) (lf 16175145161) (lf 16175145161))) (node (node (lf 12013723795) (lf 3228009) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 117659824472116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 1153059504457252902) (lf 14295916691) (lf 14295916691)) (node (lf 70926084153393) (lf 9076843001849941131286) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 7896026205551489900678) (lf 109961632350236) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056363) (lf 7822338327135587500096) (lf 2056363) (lf 2056363)) (node (lf 778315) (lf 1130538759688732742) (lf 778315) (lf 778315)) (node (lf 140204310421719) (lf 8560181070686570725444) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1315106070263537668) (lf 123158187999296) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 954875284611965060) (lf 891797947766325260) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 942187) (lf 7674521149379438624776) (lf 942187) (lf 942187)) (lf 1157564758318907584)))) (node (node (node (node (lf 1409359877) (lf 3326217) (lf 1409359877) (lf 1409359877)) (node (lf 100067236438150) (lf 86871619387416) (lf 100067236438150) (lf 100067236438150)) (node (lf 57729796874311) (lf 747682759824424974) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906709733) (lf 7674674271766769500168) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624270987) (lf 3293509) (lf 13624270987) (lf 13624270987)) (node (lf 1369129474381430828) (lf 105563719991326) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8707854109071898132620) (lf 1153059503383511062) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823949) (lf 8560117993903508357140) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117108525670547) (lf 3228023) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 139651399532616) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295802005) (lf 1153059505128341552) (lf 14295802005) (lf 14295802005)) (node (lf 141303419314385) (lf 9076861023945032040484) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12416393365) (lf 1474612) (lf 12416393365) (lf 12416393365)) (node (lf 8523358271) (lf 1130484879457419272) (lf 8523358271) (lf 8523358271)) (node (lf 6510321741) (lf 1108013062084804712) (lf 6510321741) (lf 6510321741)) (node (lf 17248886969) (lf 9076734941847163109446) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 11074183301) (lf 3326231) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 7822194189957278826520) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012103) (lf 1130534357884059662) (lf 15638012103) (lf 15638012103)) (node (lf 7986864231) (lf 8560181037701221892104) (lf 7986864231) (lf 7986864231))) (node (node (lf 774704907278172292) (lf 3244369) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3691421747) (lf 7527136360068471586846) (lf 3691421747) (lf 3691421747)) (node (lf 1071978771065159878) (lf 1130533259848810532) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13503584177088541540398) (lf 8707800032884510294036) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 7822230220957683957892) (lf 3383707) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1405158271937314840) (lf 7527136367765052981292) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 14967038103) (lf 891820488761327684) (lf 14967038103) (lf 14967038103)) (node (lf 7852679253) (lf 9445624775231123537968) (lf 7852679253) (lf 7852679253))) (node (node (lf 846763051944411276) (lf 116559775957036) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 1130517864806744072) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 1153059509289091182) (lf 6510338135) (lf 6510338135)) (node (lf 14093889002892771967038) (lf 9076861061328427384936) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 10134560903) (lf 3260711) (lf 10134560903) (lf 10134560903)) (node (lf 8707655931444491223180) (lf 86871887822876) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679563) (lf 936833944576983060) (lf 1679563) (lf 1679563)) (node (lf 9076870068535266164902) (lf 8781713103371979554824) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11745222795) (lf 3408225) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337364) (lf 98967723868206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948557) (lf 1130517866820010022) (lf 16174948557) (lf 16174948557)) (node (lf 62129856946225) (lf 8560172038198548529174) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 100615985504407) (lf 116558433779736) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548467) (lf 8855256909476329340980) (lf 1548467) (lf 1548467)) (node (lf 1761433) (lf 936857584546742342) (lf 1761433) (lf 1761433)) (node (lf 13798732086116386390070) (lf 9445615772429915291704) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 6509813789) (lf 131953475846196) (lf 6509813789) (lf 6509813789)) (node (lf 55531042086981) (lf 698140415009931276) (lf 55531042086981) (lf 55531042086981)) (node (lf 8657838161) (lf 7231790284410349322248) (lf 8657838161) (lf 8657838161)) (lf 8657969217))) (node (node (node (lf 1188989885655097350) (lf 3424567) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 131403519221903) (lf 7084324429206577840156) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114897932) (lf 1130500273559961622) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449960523) (lf 8707800029585975410702) (lf 7449960523) (lf 7449960523))) (node (node (lf 15944596496403) (lf 3195245) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772796951) (lf 105565330604086) (lf 31339772796951) (lf 31339772796951)) (node (lf 1089988771796639890) (lf 1130511270421233712) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 132507192107241) (lf 9445840933719586553878) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13745439023113) (lf 131951865233436) (lf 13745439023113) (lf 13745439023113)) (node (lf 532541) (lf 9372026958916594040896) (lf 532541) (lf 532541)) (node (lf 1827037) (lf 1062963871671484496) (lf 1827037) (lf 1827037)) (node (lf 16577896681) (lf 9076689904751377694788) (lf 16577896681) (lf 16577896681))) (node (node (lf 125906229436549) (lf 116561655005256) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 1044920335097200652) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 9002686722688942260232) (lf 1990885) (lf 1990885)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p41259 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19928acc6090c5a18a478a8f110dde199439788f31256246c3b187ad060a3c643d08f04a2af105c21986690c1e3c1a8aac021003a39ba8a9d12711514546322852f0809453e88b804f11f6453603e914b91b620728a4c1972125451e32c832980c61052193c32706ce0ca28a2c0311e89450e0288095001545060ba8011011144fe1818215217619aa89ec2690426033c89dc85d2273248441651378c0644d62a18414a2670044006816ea26300340b8512f8426433c03e512d8c7a015c10a512b82ae44a642f9127921220ea17dc45501210bde17d835f05ed40560379014a24b1394891c5cb0bd51d762fc875d11d224b448e51218bae1b243e2501b8776406a596c7e10faa2cb20bbc031010e004c061417382ee00540b948358ee220d288fc03b0401447622f84c0a23703c409b46af802e02d47f146ab8d5e17f43555119926e21a64888868a22f18ec33451158c620822889c5170b35444634086d4a21f026405f41d786c60d742e781d6a21b037400c510b8d6212fa884c3b50772089a883c0f102e144162fd85fd0da93f5e7eb8274a207224c47e51018cd243fe3fd88f2a1fb009c11f81f4a1f703c409e50f9813203a287bc5d10b353d1604c80c29e833d0c7a286d91e813fde0d78ff70b3543d632d8226929315fc2c184be83ab17640ea489192920d6c44b8890a1e70c2c43fc943125221fa80ec3b9203907160d681c4a1e3125c35250ef81320302876c1b3035a0302875c92d122943a625b859a845f08bc00c50b3880642cc03f50b5809e42d2873c303042943961d683cea1c7013c01090b4a1c31fec40a50df8c92100a86ec27f0571436e02d8404a0eb065c83a50d986c60dd412d50d7808204e286ac6570c0d434e0c1830900ee434610a90cf9fb22052866c0f90a7613fa865c1b70312252a864c5cb0981431e32b806104451fee3fd88a30805431603d884f909e430e4968816a18323dc439c92110e542fe33390bd842642ee7ec88f2a17324ac43750b7a13222ea85ac40300f642ce451892b102942c64b581df130542be215841f177542b669c82d718dd42ae02e84c0a15324d4462c9291189429e22690a5806e0fea851c9f912fe07744cb50a18396263a84fc6070f521cdc2cd439d873a0f2284ec5a10f5d426e42690999256228a84bc5870b32126a84ac3031601424e02f8088a12306dc4b54e858312060c0c78e84a11f25340ee8958a11b072c4c1496192c2255c0a9894ca117019c8435089a1122e840be8b9ca11306240c18c46a10f01bc26050818f524202842c60f084a0f9a841c45f0935420639a859aa0ff0b5c308907d805607da83dc33b10b224ac441507981e204e2064c5db077a1f2a062c0c5001e03227efc3b51fbd0fae2db83eb093515d61c486970f6511fe0d781d487b317341ec447b88f615d423f50778b3a1782487c5ab0d22243a1ecc7a70fda05061d887ca827704ec008814087af0f641ae83d681230244006808ea0eb017c047507380820fda3ffc00b0ffe1ff2838c09b090a030a837cfd111b93ffe1548ffea0db0eec822506b8c460fd2834c6250cf1419e37286370cd5419630881f4a0c7011c11150618cba088a82fc315044920d61db9006901321540878809106941762a084148a2b1454291859aa0b7194411250598ca2088a402c883110e1fec402891b11f2415e3b185f10cd1415621d90538c9e1052828c2c10645413e020813ca09b0104293813ca09740bc4425049925623ca823c0f102e941163d387cca087242444350418086006281fc62909260fd281ec5b70b3540ee81a8668a07323cc481c92b1205246640489188a8f129425585470b3540de61f8c3d0b3540d681788f4a06718c402183f8a063236c44f502f925a213a816c32f144d215e2a18439082920364068856814306cc050427784f209dc1bd502b921a0fa2814c5b308be137424d5027895e12b414850258f4e089c32b865b0f99408e078816e908716d4421502181ce0a42095c3970385047e098811f0031046e08d812b0031407e68284af1a01070e2dc81c2a03b17640d780e703ad40360d6900ca0371e9c2eb86d30f95406632e8226a0172274412c921104924060d6900a90672424419487d92422402409c81310f9405e496889aa02b197411250138002185434c901187ce2404490889c919b24fc46648679266219a469c8e511a5203e40788d0a01f234c4728880a01b16ec805c3910389402644f88db10a93f362dd8fcc908321e44948840a00f1e9c3e350058002183c1f38669121b226c49688f48dfb243437e500390f224a449a493d845a0a3a486c93d127e24327f6c3871fd940067e8892e9fff0e3c1e74ffd869a3f3a7fdc0db01e2038400c4ff9817207127fbc0f903a93fd6278850a9fe713c429a4ff1817607e41314fef8d2609127f6c5af0d261eca7f5c2c11fd308b41c9837a912b24c444a4fe789fe166a7f2c395024a3f2a7f1c1c503820e5409e4fe18b5e1ec27efc1af02be07527eec62d07f53f6e4268fd992562162473c7fb11ce17e27ebc7bf128a21b6488886c9fab03c400c4fd3835e075a487c6fd0f66243c498c9331261211e49f88469093251c47288489fa324fc49e4fcf871a0f3a7e6c1ad017a210e1cb81c49023204442141c3835a049c0e14fcb835a070a7e4c68706ea166a7e3c465097d) (ReplayFast.packedGroup 6 0xc0c3c58f170f2e3c5439786190672245c4898909125623b442f891b0bf2085c8ec875f0cf6099c78987b70e161b52263d1c72312130e261858b098d023e78787971e2a1e7478c878b1e2e020c20b83c3232e3c04328808ea32f0f0c02d830321ce21644958883066e0b6c8f88e92811f3c3c3c58f170f2e3c543978083082e08948f882fd1d260b6c04783391e0e221601b8623214e15ac04643398c3214143a2408f9e1e1e5c78a8083082e47c474982db122a24b4442833902f6023a3e3cf151e323c5c78280831e1e013c20e91971e0e468c74982f7031a0b6c9118f03244a1f1c7805225860641ec87347c79e323c5c7878cb72312416478982790f721f1c4f05223831a0f0c19f88872443242440d8076a43f24244548406a43b034c414c92b1051241e4908906a43708f430a847723a544ae027817f01da44aa85cd0b9054544ae184852f2256467290cc6bb10c6224c48551a38c46468a8dfc05b237d485e2e685eaa42b072c06b5211847a11dc0574009801205528d1c51f2345222e49f888b06b505660ac8886a41f20ec0acc9091035020e787815901061e8c0378f0100c638140368ecd008e3c140c383012422483a909c92b102a01fa908c06d00c601bc7808e051e0a011c0348e791d9a061c86886471e2e1dfc78a87851e320c049088f030c863c4c385864f04ce484c3b8840d1601484e36a86810f5a3c42908c269241f01fc906d0cf041d24661848918a4170ec43f583d4a40f46e48538f0681073c3c0ac87a301052d9e05e8138949747948dd40839e16481c02f806101063c047828ecd060211543c58a4a8107017c766808316cd481e7858e051e0a011c903806b1e02465c904c18f231d481e78280471d9a1e2c3cb8f171e2a1914297830522a21cbc48c52058c3e1a0437f86a8a40717b420151538a5e0c148a952019d9a39e40e58cb51e060f044c189a3075e07428ffce931e0a3c5417b82db23df141457a51eb860246728c6c05b231a46720acc1591c0a3c3c8f587a323963c1432784431d9a47f404680331d2606048f751fd8abe10528fdd13b01a547e632390e70e5e1d8c4928862a3ef06440464a4b864e061452551eb82b2381478787a308aa47ac0cb8f050f161e5c78b8f150e5e47dc046518da31a218a8fbc01b006e00cc7838e930c320b6c28283e9113e1d128fac033010d47ae22a8ecd1e0a47ac0bd81811d2647ce019808ca3e300cc04551eba3d6023401991ef8f2e47b67498f051e2a0bdc16d8a44a3d73b347858b679e0a1e2c3cb855f033a3c5c78a82f71d2614bc16d8b66a3d300cc8f3c18b1d2546fe8ce90e705fa46fc78b51e581a644e445351a18b72070244dc89b125a016c8d051e384260a9485cd0b910b120de4958836a3c30c0410a51df892e0ff28e1c03d238547762f885ed0a5e45441828919915624643b151b98a3e14848dc8f06a31f463c03e51db88be13128ecc79d0f161e5c78c8f171e2a1ee4397875e892b12548aa476586060c043b28f16a3af09ac57551d5830e472c76651d38cfa1a628e8c7b90d7107560ea90f8a39f3a4c8e6c0ed02ad472e32791ca892b193c65b8cb50036008c00f8f071d26188c21a83f907f6125424484150a2e43da8e5c43f22694726311803d086a0fe41fd8495003213dc2cd51c784f641628bac30922a246748ba88aaa38b187c01e84352387125c1fc51c1892a12242cd51bf8a8a05d282ec64d087e41728decf132377190420151b98c323c528dbc04f080546d62f690b4a36710d433c49259126249a474c92d11d217e248cc8db1249227e48c889ea36324ac48d51af83123a4a8d0c8a521bd05667878159234146b61e28f18a3570134873c64721cd020634086a880ff01fc0008080a3530c5c112504780460fa20c9c193208d46867878f0b232e1e2c8d0519987820cf2861c64921691d962a58ecc846708cc1bd4761a186226a2fac7650bea1d820acc64f087e10542a185411d9a3c5c0259199103e207440a889311b624ac4938861106e05647808647061208520acc159234f0bf480a415982b246963d18f0482b3193c21f84150a863b3402585411e2e14ac0c38159234a1d8c31f8f130976072c73c51a58e5e1e5c78a51a3808246528d0cf17233f191485a519d8c9208528cdc65120bd465e00d8023003e465a8ccc07f00f605fc00d8023232f3a4c783851f0c46465622583faa1a3061c18090d100fd464e1348212a32322ac8ba8212a31f207c8c6c893115a437a8c5c03920f1462613e9058a30f09f41115185889a02428c1c1a1012146061de85db08fd45fe47d8668a2b7456c431517d86020b6c83d912ca2f7003431691798a3a0fea129c51f02710926129824906f545de80b88a4a25306141808155225208528bac8db10c145ce45591730cc51fee3fd88988a7f182c334453b8a7e14ec2cd517391b623ea8b8d09911e545be0dd910ea14b09ac1094437886e42928b6c7330c5a181a8b5c059083614bc8a9d15122a6055a8b4c06102f602328b3c1851e094596316851d214d458e0258157000a01f28b0c6390e5e1d8c295852f1e1601bc32e8415082e10cc8ab84411e0e23ec70288db0096008c40e915f830601f28aec3092259456665b8cb522b2429c1fd83f51c0a006c020845f00963a4c2cd817f092601dc788881f0dde182c8adc89311fa)) (q (ReplayFast.packedGroup 6 0x23f4430863d042a0bf40ba80110cd2455c304860d0c1e3c548bc8f06a453218c44988fd0cd218343cd8f14a44f3814913818322b1489e87a8083103a236c4308aad1e02457490fc78f1e2d2ab640f889311fa43d429f808300de197420a9015062e2ab287ad0f51e09478e3c98f14a1eb43d4702818f22b301fc70250f58a7e235c7818e050106207c8ac8893008e0134025804911fa3c047668e790cba09ec20a90f51559456629f88d71e06020c40f881d1126236c47e886122b201b48f18f170c72439c8ab8f0123ff197420a51e38106196433d91570c6e18f478991ff1e01456640e88db10c2207c44988fd0a7e020c76691d51e0201bc32e9159082a2ab65568f16a3ab18f48f051598a7e196440f889311fa235c781808300de10548ab85ed0c6e19b478986d704fa40643b887870daa3c6434086eb1e2114fe78591e31c0a013c8ac88ab11b623ec29f915500f54566702804f22b114fe04191d5222e3c543078f070a3a00f429f51e3a3c63c2a8ffc27d21e946be0c991aea3bf18ec87050f580d60c7c87a51bd84fa46f229fc0830c76445c29f860923be3c428f1ce05009e207c44988ad22b3020c869c63b0805415e47e892720ad037e06f8018923b221c8cc48d79c0a020c48e88d70f421e3c3cd92131e323c5c78a86f70c721834397866511e624ac42c891b243e434c8ac84150a56150c3b18ecd232f0bf418490151e01456620b8433232e3c1a869c65d0caa3c048528f1291af247470280831e0a235c295855d0a7a15042a185370abe154c78b8ecd0c72061c516842922b23c1a46bcf051c0a063c782891d1c0a434c74991e3082e159c2198f0723fe1e0478b88d700fd478e78291e32452489c915c06d082948a604182950cc2196432e86551e2e3c04789804d11da1b9478a92291465478e78280830ae2478c913c01f1e0a020c14a86611d9a012c91384291e0e3c3c20a86590cba195478b83271e023c4c182917d0dca3c5458492298f261caa913c08300fa207c40e889311b623f44309067243e3c4c911c6550829434e48e8e0521a6488c9138047009a012c0248f011d9a39e432e822301ce441a913c4331e0e008c041860f082e01f48cb88d70cda3c5c37b87871e31488e0418cb7196a28b42148f070a3e010483983fb0ae617fc2fd92018b66105400a845f0b963f9a869c91d1c0a0a542b58571032a3b3402590d32402006c01180691e0e10542fd83faa1a701dc40e88db10c2487c20a86350cb2197478b90d31e01487e041806f00d23c048e58e78a3c701b420a86350cba19541e08f011e26013413586e523c53c3e041806f22f63c048be8f1491af207c44988fd1e1d2346298857d11a224a446b5213809a012c7808ecd239f0c5480a51cb8c7a464a04dc09b0b3546e630786370dca199a48ece0501063c2c211804f123a1e6c78a91d511f6236c40e91ad009e1e3c78b808308461e6c78a91d511e624ac45191511d9a18ec202852b11f6236c40e91cf10b203c48dc91971e0e010409e8345239605d47808065232639e248ece051e0a063c48e51f99e2a47663c98f18a373013c04184230a3e46e47839197222d2476702891d1e1547563069116a353196c8d451cf82f6020c211807ea397020c31c8423009e10148a8852b1d9a01ac0ba80f1235b3a4c00f91a5831201f248ec04f0106108c31d891d0805465e011910391f6236c40e807aa0db243488b4f0f81062ab631c9156949b1a043524a49903e440c3334a47a206207a369c6d320d9247604184232426228a48bc6ef0ccd020e78787a30105066e0cd91f2922b433c03b476580da472a289c5130b351d7625c859a8cf701b42a5841482b31eb478c408f839609cc55640839e0a0564780808f1e1e193c04184170cf6018c20a87650a56417478b86470f2e3c543978763123a24b448a888523e23c1c74982db067119ee0ac8f011e0a023c7878e050cf601b47668301030e1d7478b804d21ce21644958883067a1e748d6475d8f163c3a33dce0502b23c047828f0f011e193c0418417082a14ac3b2875d1e2a19ec82e8f168ebb1e5c787467b809a47e224ac3c3067905660478f0f0c9e020c20b806f082a3c148e5879d0f2e157c2a98ecd1e2a0564702888523e23c1c74982f705b606042828a4682b33c3c047806f20ba3c5c8e58ecd060a3c543978f190c9e020c20b84150a6e174429591d500960564789863f0ec612544938f071126468c41f91ce892b3c4c78a8f170e5e3c3c30c867b122e187c78841599e1e023c037849523aa462478183c302b119ee78a86191e2e1cbc78c8f0f011e193c65b8f130f8a18fc3dc8a4d0eba19ec30382c90e75245e31f867d0ec623a448e415980ee056419e408f9e1e023c8d248ff8e1619e2047c08f11fe38140308f0100be3b341808f0b0c92011c787878b0f2e3c5c78a852f0e5e1d8c90f892291ff023c023800d1e16020c20b8f0f083a3c1c3d1878b0f2e188c8d183fb1e0a3c5c78a8e9305ee15ac2a9818d05b623b45248f010a5e01ac76648ed831a0b6c91247c7925a23fa047cf0f0f46023a263c45f0b35023e7828f0b0106105c787878b0f3a1e5c78b8f150c8a1cbc3e38e05011e3c0c8f88e9305b622147838339122624ac48d84c70ca2192c7808f1306064762263c7971e2a0b6c785878b1e2e19142638f0100b6) (q (ReplayFast.packedGroup 6 0x3a4c48c8ecd237a3c1c016879b0ff63c520acd09302b205ec3ec8033240e246684990f512323c2a7f5c3b31fd5424e0ac8f05235a105c8f387d91e0a05ec8499200a35b43d478281591e1646fc8f350f582b205ec0418f0b0fb23c0403091ad21e9487e01b808ca1eb3c0487a87d91d2600cc030815902f6021a900c1851d9943fe167813ca1eb3c040418f0b0c76480487f88ab11b623ec7808083235e198c87a87d901061bdc3708f031e26431e13e90c6a1ff1f648c38f1700c205640bd80831e1618ec20291510a563b3418a90fea40305640c58f04a35f1f64041860d0c1e3c548b28f06a30f01848d44a1f8396287a788c89310c5228e42c88a3042a101417e883b8a5605d20acc83b1e161f64900808308363c1c28f90a70c523c448b28f15230e3c143d08158a30f020c31d9201082e106c783851f0fb2459478a90a70c52487c780819d21263b3478891af00660c048ea886310b2224c49588fd1106199419d86eb059e3c6409e878701d6461c78b50938066424a90fc7d924270674019915288c7118c24f52018fb2067401992011e0246fc7828919240f3b3402f80f1229215742b38193068a04f28dfd1af0fb20674041863b0cd223cc495885923aa3b3402f80f1237d48063ec806123eb06748fa51af8fb2020c304860f240d42f6833826b217924960db80ac923b117c24f483b8fb2020c78591af08363c1c8b28f15123a20ec7808e930c7646f476680ed243e1cbc2978309124947b613586e5217d46be48e883b1e023c2c8d78ecd1233020c31d878f0f363c5c78a872f0a5e24648a851af9e163a4c3ec80830c7646bc78a860d237a3c1c01687fb8a0a1fea8dec037089a45228d7c79b12391fee3fd83e890771f6448e80611e16020c0d0883b235b105c20d9113811a00dc783483b923a3a4c78587d900c246a478b80830c7646b476680ed0a5e454445588a911b6242447d883b02ae0bf4112865722263c4a8d6c7d903420184041863b062a089432b8f1321fe14ac20288ab11b623ec889c79b1e2a18348898662a1ff1f640ba8011010d289e31d90fe923b3c1474980831e161f6448e841708363c1c8b28f15144e065c76691ad22fa3c028d6c7d9006e465e030808aa30f1cbc182852f124b055c3b18925107d289e7498f050fb2020c785841b1e0e459478a82db05ee289a8a9c061011924760418f0b0c761f6448e8ecd032e454c78391798c1e44028b5d0e722c742ec33451538fb2459422691ec923b3c147498f0b0fb203b48a98f1722f23c04030891d1e16196c112822305fa09ec8de8e791152072c484883b02a9247674980ed1e0a1f640418f0322f23c048c38a2d089a3c1c8b58f170cb6458c112890905fa24728c3cf0501063c0c1e091971e2e15c48c351978c760c1429788050679461e7828f0307822c2c3c383d6a21344240e85179810645d48be8f170f023c528b5c30522d5458e041863b1152100a8abc5910a9944d613380d2a2531764787c45f097d38161128223061e09da357c5bb0d5d235e451892b102a01e23ecce05010614fc20b84231e161f64023804d00963c04766883d8cba44d23ecce05010614fc2148f0708463c2c20b88d71e0632dc65a87d9107a067c28f804120e60fec30485ff0bf618a43168f111e2a3c3c29585410a863c5c7668639232e1cbc3b189231212217c47c912d0cca3c0436c806f230e3c4a787d2010ae520f63ec8e05010614fc2148f0708463c2c20b883d0332150c03691cf082a3c0431a86551e263c3c431889311fa1e6c78a860d0cca444e37090f58f423c62787c06d082a195478985fb0c6a32dc10a821305fa09cc0ba81731cf200442ec81cf096a0fe41fd85b71fed20f67028e93003e020c29f84231e163b34076817f107a14ac2a08f17232e055c910883a907b1f640418e050a7e108c785878f1e2e3c3c037883c9e1f020c702853f08463c2c3ec84170f1e3c5c20a865d107b3c0448a915c8fb33814041853f08523c1c2118f0b082e1f6428f804107f617ec41e8ecd1113150c915483d9c0a020c29f84291e0e1f6428f841700820fec3168f1520e6108c7858f05196e32d40c3883d0a5614f42a085371e2e18e4182872f0ec6246c493892b1126220c41f845f0676055c2cd82cf01d616ec09f483d9c0a3c140c380830a7e10a478387d90a3e105c02083fb0bf6108c785841500d201bc73c8f010c7a475442c892b102a072c03b800522511f6629f84171c0a020c2148f0708463c2c7828e93031a1f642a1806d082a44dc2fd86590cba3c5c780922511da0b3c78a851d0e991f667828e051d26063429f808308463c2c76680ed1e1e14ac2a08f170c720c140ab883b107e20f4484889311b623e449388890bea1d8c19e85f10e5e199478a87d923b13c3e29f8417010638142118f0b1e0a3a4c0c684291e0e3b3478784150cb2197478b8327060a068c51448c39266230a82bd0810b362ab607c84fe903b1494889453f9c0a020c29f881d0a5615042a18f171d9a465c5568893103e20fc0c19162955b18e482b481d8a7e381487a921321ea14fc7028083244e3b3440e8aad1e2e18e48ab91aca2b309cc109515780da020c0c982fd062a3c049148214955b207429f92271d9a01b487a8e05063246bc8ac481d8a7e489c766806d21ea0664041881f103a2ab444988db1e02) (ReplayFast.packedGroup 6 0x466a920c4030dc645ca91fc89b221148f6479923ba132216291cc05522f318ec8bc52378c1e19a291ad099246723cc88b52318c1a19a2884c029221148be37c866ca45b18641f45229921a0f8a913c51f07f54896307893ea443188c1fc5113a226035a90dc58b0bd5481e1348fc8a40706141828a20a3f3018c04651ed83a20ed41dc821ea3d71b3411151e987223f2a8f1c3af03a147761da81d094030c048c649e593ca054c50051d9858603ea8e5c0310115471e180898aa38716ec0e051bb8bda0f9a8d7c0d1227220028d0c8bf113946761808b00a33723cc336c66d0bda19aa8bac5cf03a545ae4798662a2cf149c7ee516380c6414a8b0ccb11966166a8a7c5d903a5451e23983e6a287480c1f351418c3e44fe37f8678a27b134458e513b921a448285dd0bb224140ae890860f005a40aa89bc053239544be31e8212a243183c3334f1d8df21ba478e5113a276083a884c473210943f602a9018a1eb464442c50df8c1a19b2849c62907f141a60788f02a0bf1cec30345898b12164426050498fe60f5a80cc8590c9209a48c84fff8fea0f5a7fcc94112623fb27f7c5cf1fa53f8e17e877a9fc316d40e04fc981a644ec1094f1989863c5e13e8f158cae088a789c7f107ad3c2e2e5911c9e0b17641de8fd28017043c419800a9e0705c40ba83b51e0317647e940cd819a1ffa766c05322793a4e03291409cf318f489f4e6f809a44ba65bc423229d32d60d68fe2927f18f48f649178c16245a499c63d217924b631e916a925706bc884488588962212494c04d2449248e02c91dc92431eac7e4491187123fba484c067011523fe018808691e3017404348ef8092472a476c64b11fd23ae02688ec91cb1b7c90d48e3809a464a46dc05b22e9236602d91ea912f16ec7fc41b9834e06e20e6c1a90399211644b88449193239447148b991ca2322449c8e51171202e449880a903f224c40f480791b6201a455c8db115520be46d882e916f244445b48b3922222ca43cc92910f1200e499880281df24cc07748b5926622d2418c93f106123564848922917f248445f484b9242212a411c92d10451fe649587f88bf323c42fc488f91de17e2446c8eb0bf115f646c857c906323542be435b911e0d6a401c88d06b503be41880ee8017200c00548019002002a3fcc7f90015201e403800a9017202c0054a1d8c0a1a9a493c1ad2341246e02a91ba91fb01b489b42fb83420bea443c05b2339220e30b90fc90c71e9c890485980b6437a42bc3ad1ffd05063d38140908701ac82f483d80da215a416c65120d120160d6884281f706c407d473b8f521cea3e2c7a70f891f263d387c88f971e9c3e541bf835a06fa0e0c1ad0381071e0d681c68d0f1eac34341d3835e074a0ecc1af03b107460d781d08fb30e2c7f046d38bae1b4a33dc6590cf51f36035919a8973019c8e340c98f4e0322132c06f2031056624783f881071f342ae84b901063c2c0ac805b1e021f64132805f010e004401981751d260c54782818b129d1f368e184b98fb2065c13240d982b60062041c7d90882020c78291830fb1020e041817b0fb2099402f91e90119020e40287d904ca017c41e82650a8620143ec808323063c12041c7d904ca065c402805f082a195478991471e2e020c780863d196a32dc196830301b239e425c9141105a084413391f101123a4c007803101d239bc1da81b706461f341af82c1037e286450e82db0f7247e2416d1af0fb2099402f808310c62164449892b11fa220c332833b0dc23c648f88e9305b6478a06cc7d904ca017c029827321ce2174490882d0112004401881711cde072404a80d8907f17bc35d480588821f622fac63d22c60852132cecd21263c140c290931e0a1f648b08ecd0106099402c80511e1639e432e87fd1e0612ec78986370dca17d48d78f071e2e199447988f91256242448d888720911ff6030827b044517d6766826500b243d478542658fb245840308805082e459c88987d922c20184402841723e2020c8498f050fb205647838f171d9a0c1431c91610cba01844028417082a14dc8b3852b196a3a4c076802d02ae20e441f892d11261ff449387630bea1cbc0058f150126099473c91431cde00c400c910901f6072c1638a2084cb1f647838f1709763c4c3dc91d884bf097c1b08264a34f160c262516782b2458432e87d900c2201420b91fca1eb469c8b050938fb2068487a87d903423b3402c90931e1545867668f0122c2459a900c6d90cc5479e2f78664a38702443ec51bf8dca19928b0c05722c1459e7668f011e0a0c04041912d10b224ac441805702b21f64783832722ce0cf48df819d1d260f148be91f8a37f3c047828301145146b604a80d2a2d3005c05f4805900a45863ec81a121eb0564849c4410121201604187d902b23c1c78b8639088246bc76680631e0a45ac1828f010cba1054295853d100a3c0c8f8901504463a4c13e827904f6060407684c5064a39e40ab8467058e20e400c892d003600c43fe91431cdd20163ec844100c6197420a852b1e0e3c5c18280830c7246bc334880511e624ac48d9049a2c23c543ec84411e0e3c5c18287931e320f0c19e81811d2600cc8b44f07888215048a349198afe160c26048a38c76228c824911682b31f648498159082e460a3fdc6292385056684991af01063c2c31d87d902b2)))) (q (q (ReplayFast.packedGroup 6 0x3efa94cd1f522ca3e5c1678061065a183c8f68f1f006a4a847d5841b222e23e4821808700163d440bd83c1067d47b6307800b1ea200bc94c81f71f5640bc91c88f50cda1994212863723d947d6030832d254647d417b5299805e106c94c81f6a547018401a925fa4be022a950c03500c2110432e90152292088c16083b306494a7e15190c1a18219b294ec03500c2242294dc6250409499e8179266a53340bc47a9116a52f23ec3365295a39e3dc287bc4f321ed4a4e04a8239004e014407681b703aa02aa004c051105220dc00480ce947b132c7cb81f11ea239dc12f849d047211cc51e5291914220340fb528f836e25b2946c6f9247a199a945c2d720fe4a16825833ea4731be437291eda4723ee212bc257040146be2478fb89e333ee47cb862302b124263288625044a088c1038feb0409200631882068ffb05143fc41d5904a2002005c1d51d063c6420b87fd1e56018404580311cee025401a8f1f012205ec00d89091d8a460c0cb8f711df60b5c0db805101da002a863c1cb1321428690a8efa9e331ff479590c71f8201840ea8e83235e3eac02a891b114a229c80b9139117e3c6473b809521423ee4069826720b2088c7df85fb0dc6442426b8f9708d200dc22683f8a1431ff4795806103aa3a0c2288091032e47b48508efaa4eb1c8433c4f198ffa3cac03080310116114478c524d8c62081278cd1af03aa1ff478c8f2aa35f1ff47958061235e39dc0188441011546be0ea8e830ffa3cac4848ec5004a0254030844123fe150c77d805101da072c8d751e3849e081255bce771d8a06fc84847fd8ffa24247628ab7089a110422884551f2e3eac7dc8fbf005a21644529017205e421488484691cee478c0bb81a1032e28067b88a011df5478e11b824f20ca3c7a55bc7fd0416075474191831ee202440cb8efb064e072c1808839a29e2ada3fec417012220e478f87fd1f2e187420b91831ee22424762802d05ae07dc426883703aa3a0c02981971df6072c18081549073242476287fd1f2e00b420b91831ee207547418053006a022c8a480631df63eac07683010396106c0aa8fbf107218943ff8205012a093c73b47fd882e478c7dc91831ee2082c4848ec50ffa3c7c8198631091e46f48538e771df60c9c4938301036e25ca3fec9091d8a105c8f18fb923063dc48b28fc305b600dc0ea8e8300a600ac30d81f7109a3f6491f8fbf0c461ff40ac8e76a47f0fb48ea805f1df548e62568fc0a3c7105c10589091d8a075474192391f7e1e747e282fb01223dc40cb8efb064e0f140e5830113c6478c4c55239882e107c2128fab1f2e018c01b9165237a02347e18efb02f606848be8f70921300cc0ce89091f56018c8a2c441011943768d18f9692130674048844d1f2e11547df81d51d06105c91c48f180be0644043489b91360fa2404c5d908fd0fb601b808902f645948f8819707d9075602e81d51f2e00dc226808a83ab075400d8035006600c478f8ec51cee18743fe8417088211542288fab1f7e3ee431d924c8ffb02448c1817b032e3dc477d82d7036e03b440481f6897b20cc42941d580ba022c20b805d03aa3efc22a808a83ab23c40ea8e770342065c7b88efb0ffa3cac19384bd23391ff60ea8909250a11447dc44bd88a211047dc923f1f550fb677d8ec522fa3f0a0eac03100ba022c0ea844d1f2d07561f68f1f00ba00c4045841721ba3ee40ea84bd228a3cac31a87fc87db0174018808b082e43747dc8099049e030c10285fb07da1ff47cb84bd1e5548ce09283950b763f2a86ec05d006243740455145805e184433388f5202e40bc1f381f508d208dc8a250dd80ba00c46d78417087a11247d58f9721ba48ec795827b24e94376307923283ab1be47a8805d0dc63f0413f90f90dea3f1436b8099006236bc04390dd079603640ea52898c2219a2943c4bb1f8112f631e924d250a022c043928722421be425e8f50a50f23cc91d84411f5512f636b86e30dea3f047e2827f21ba43e425e83cb032e11fa942c4cb07b639dc941c49d08e6269a926c035006600c478f8ec51cee442489d88a10dc61bd437c880d1f823f147a8907f04fe49347b850ff805e0fa40fb850121fd42ee31e90baa503105c21984391f2e3ee437191208947105c21590531f7d127624e8583094549fe324805b04d643d293ac21f013249cc93a527d8d461ca293dc60f20da442293cc2890cae089a93bc2891e2949d610f90f9076a0752939c01902ca03a289dd13b2211146e1da83248a27146c289415581da06040aa5271868e0f3a8a1c4690d4922f61d583d09177135c45e88bb202e42648a151e580aa246c13691e4a4df03c4827526d85820bc2935c65b044549a63b188d511f1035e486866c81ab035c00380d4a4cf23d43315173a2e6100a932c58f0b321302931c26d0d75498630f8a4ca4bf15c40434f1980c23c6292ec6010d4948560289214a4b7442423991a0a4b324343315257875e0f5291ad23510b1402e30a8095005208f4057900b07cd20ae1348053012a00a423980d31056405c1f385ed240d49561d78f00a4a716ec8f4525188e242122efc5df09b1493e84291a1a342135a85bc5b11351135642c90b709a949361e6870f0571492e1e682baa49318a4352524784ce0ae2922c60b0dda198a921c2550d5542ee89b86f92175466e89b86f91fb2) (q (ReplayFast.packedGroup 6 0x3eac2108fb90e4215ac960446188c21a1a46bc4170016398c213841d247d09e6312800b1cc60fb473b801d1f820814101800d00863e5c46b8f2b0ca2292c11182250f464af413c92c585820c9246bc625040a00fc02188d72289226e30c85051135235e7e086431d8a3e5c1f68e77097a002c731818d256220547ec91e11df64af446b92bf8eca3eaa95ec00b1cc6109c20e8fb91f56193c41e52b18016398c00e8076a5434a847d543ed8016398c958801b00420fb478f52b1a5624afc39084bd1f82002c73192c51e56190c963881500fa105c78c8fab0c9e12bc33c8e830c4a09cc78f92bd04254b1e7e08643256212f47ec9099042609cc74184af1f563c6420152c58f463dc495892bf0e4212f47e0800b1cc6194425c8e83258a01f440a881b2132410c48d8fab08764054416867905fa3c7c310833b05b23f0a962c651082e3c6441686791f563c7c3048621202a3f0c17e82d903ee4b0e825833a897b002c731804d00923cac25c8e82822712f408952c194661f4451a52bfa572451295ec00b1cc6008448a52bba29601da78cc00b1cc63c6420e803d1f2d4ae6005818f1cc54ac67dc87a31ee24ac479592b30016398c25c8e8300923f0495c8f97004601ec40a909912363eac037843f20a64a642af8a2ca573002c731803d0c46112c8d183fb1d8a15ac0c68a2ca567002c7318417084e10847cb8fab007a188c1fd806f25654ac67b88fc10016398c026864325623a0c139821310ba218489c914b01a6000c9558077084e063495bcf97256b468c76252b38aa6414a958cf710016398c0c7894f2562105c2108fab00d2157c82952b18016398c4d2807f102a48ec21f8faaa55f002c731801b0042081478f52ad8c463e5a955c643009a4aa613992a780f6433c10952a58e420aea951c6e908e6135a950c4af1d054a760058e6302fe41663b28efa9497002c73184b920b23a0c1338049012a292c7d5929900f2487690e8814a533002c73192398eca48e291fcfab1f72193c93a523983063bea90ac06b121146160058e63030e05fc7b882e71d89454e21a83f8a28b1e8c7b848d78c82013c00e88d708053c660058e63082e108420e8f189c0b002c0c18e62917744e490a4853889e19e21f6c24f253509de3d18fbe84af066c1278205223e17ec2fe82e11c0a09dc0098221046a0c441bd419b85ca095a005c19b00163eac031803107da3dc40d091448017066c01883ed1ee20684005863b0c923efc795845522a5002e1f68f7100160bec7df400b87da3dc40d0800b1ea248fc429806100ba3cac74191371fb223cc51e88ba90a7066c01883ed1ee20684046923f00163d4420b8451089a3ee47cb8a3d10a641f44794a3d8df2107c333419b87da3dc40d0819b11773ee4415c4510121066e1f68f71034246140058f511cee48e477d8f97005211cc45d8a3d1d060254028819b00c601847d58f2b083220aa0cdd2391df639dc1f68f710342002c7a8819b011a3b1401a80ed1e3e08e43fc8821015d28f61f68f71034248e477d800b00ba066c0468ec5006a05f451e8f1e9177002c7a88417088211547d58fbf00b21be445d52399cee002c7a891bd1f2e48e420b845108aa3ee47df847322121be48d05259917e135a91cc3ed23063dc28fac4cb08e6127456e51ed88e62c528bbc469080645dc1f35113a4b20f9a83ed23b1e55214e212800b1ea21be489d8e7700624484479909900c247d420143ed80163d444298f2b07da3efc83e86490c863eac7e0876509763bec7418057060209a40e59112a0fb47b483e5235804e08e40fa51ed8c1247b478f861b0c3a48d28f6c3ed1f7e002c7a888531e5600d491c82071df60b3c18091e110be1e74950507d87da3efc0058f5110a63cac8f68efb0602478442d885f205e410c83e8f1f006a1894103879d059e4a647e2507d87da3efc94e8f9722ca468c7e18ec505b641f294ec3ed1f7e00bc0fb82d90f2e3f0a8f6c3ed1f7e002c7a888531e56065c3b28fab00b647b4741919310b640bc8de8f9724723c7c943802f1d8a07dc01980f1059e0b6409e85211f854a1e01682d703ed48e622a8035229147b61f68fbf0eca3eac22a88531e56016c02f819700163d44044801b006a00c478f8e77047207d44268fd92132221c17e8e930a56101a8f0c05723c10fb60058f5110a63cac31e83ed1f56110491c923f0cca23cc7ec913723da3a0c02b84bb1df63f040cb854304d6084417e8e92a47f183c30692359f2e45947e151ed8c7a44dc1098e8304d64a1a1f6c8531e5618f40058f5100b647b47cb9165089a3f0c3069235083e3ee41f6923f00ba3f6474188f30cca1b5c37b8fc50bd213b42478e77012a481a91ad1ed1f2e45947e1860d10a648d479551ed90a63cac02d863d0c1e106c880485380c2214c7df91ed082e1104228844d1f563ee47cb927b1cee00c48bc91f580b23bec0cb8086a3db214c7df91f500c247c476292a315e247b494e808d0bf619742b590a71f56106c7cb52a385b60b5c7e18f1f006a18bc103529d80c2089411183b300163d444298fbf23ea0cb48f69149064a0d7c1e083cf15dd47b601b80351f2e47b478f485380c2002c7a88db11b5e115494e865123e2221478f8797044a3b147cb861d005e3f0c17e82dd03ee1e7442992a19f8a410c94cc3c3066d47d68fa92990f2e) (ReplayFast.packedGroup 6 0x45ba81ac00b1cc644540248e8301320134795804b1df6011c0498fbf021e3c7c3088f191f563f0431b827b04ca49cc257803d00723ee47cb8ec50dc6448481a9286a22b44540498fbf021e3c7c30892411f8218dc0058e6322fe01f28e4c46907cd0f361e68f70a22b024c7df810f1e3e18447e08637239244548bfd14b22fd472678c8fab0016398c025804d1df63cac0c79294a22b4904005807b1cc5043e920800b1cc6043c741804900f6043c7418fc101263efc31b88152296472448188fb1ea21b9433385ef24c506f600581891cc5043e01d8f191f5601a404c801901d606f476292410016398c6d88daf095e12d494c8f51049e3d1488781b50b7612643ae911501f20b3c77d804b02fe01f4087883310354a667e080931f7e12bc7dc86e3052a48e20dec00b1cc600ec78c8fab25323a0c0348099003203c477d804b248201ec40c88bf01ea3c647d580931f7e3f046d88daf095e1d747dc81bd0dc6135c23490eea53300ec920929d25323d4294ec00b1cc601247e080931f7e18dc372826d00f620648a5887311f60a8c8908667046e3e5c306911505de3f0a94cc00b1cc60124920807b239300ec8a588fb2391492e139912ea4833c647d5800b1cc600840118f1f1f2e18c48d29241049e4aba920cfc101263efc7dc86e324731ca44d7520784960dea8d2c43102b13c660058e63009e3f040498fbf0c6e3c6400d803d007600e47cb8f1f1d8a183c8b9800b1cc6013c903914b2349481e0498fbf1f821b847e286e51ea21b5c3078855250e41947b88237249547267e080931f7e18dc12782050c1219a278ccfc10016398c02780931f7e18dc78c8402a1bb147c8394f199e323ee40058e63009e22b440f807b0016398c01080231e3e3e5c852c631088a056278cc00b1cc6013c7e080931f7e18dc37182791e32100c304860f0c1a007c4538f971f863b1445f852709ae11a41fe4f198016398c7e080931f7e15f631b90b484f318dc92040d58c46111c0ac4093812609e47a88fc10016398c6d88daf01aa3eac027857d1e32107473b8f97003a468c76290a5102e20548178fd90d6a3cac03390591e3e08e491a81f30c360b5c96350a5a3463b140058e631cee0074850c18900ed15f67e080d51f5609e47a8857d24fe3caa2bec57d1f2e3f0406a8fab0c82002c73180931b6236bc033905921c63c7a82cc043121122de020916682b300f40ac457d9f8203547d586410016398c291c0232169128e23e88b70af903560058e6301aa012c82c40d584f23d447e08093095e3ee437480690c9e002c7318db11b5e0354762801f253a01dc40a88191fb220dc43986b51e56148c20b84a3084e14ac7cb87650a6e188c77d875d01da055c28c82fd07f6089c01e804304ce39dc78f852584720a8a291cfc104f23d440058e6301aa3b1400f929d00ee20547ec86b51e56206445f8817205e024c2578fb90dd201a46d88daf0a463e5c9518e770a4a3c7c01d89088a4b002c731801f0c3a07dc94382dd258d148e40c88bf102e40bc2578fb900d236c46d78623086a414c25a84d708d241ac819915321ee3c7c01e85231cee3f0c30d923481ab024c2578fb900d2002c7318db11b5e428406a801b0042008c00e8f1f1f2e39dc312843507f640cc8298525091243da850c00b1cc6109c86e40d58016398c03d881510323f6443980d49043242478f40d59f8209e47a886b51e56024c034864f01aa088a3aec4b50eb91ad632190a481ab09e47a88fc1012612bc7dc86e904ce0a941e083c71ee21e7c7e2409384f23d447e0800b1cc63a0c13680931ee21ad47ec882901aa3cac3e690a08d7f135c35ec8bf10311ad60498f7107da002c73182791ea201247e08815104201ec03b86b51cee025435e8ec5253a05fc7d58efb0c821f349038f2a8d7b1ad473b84170016398c35e8f97083a48e47d546bd87da188c02082d507f23c7c2348239015d1ad678c92991f550fb60058e630036008400f8f1f1d8a0b5631282d185ce081a049c00b1cc6024c011801f256d024e95e8e770016398c13c8f511f8209b402492b1102e20548178fd92132240c06a8f2b05a23eac21f80930be61b5c373882d1f8a3c7c3c880971f850b4678c891a81ab190c471409785b20fb2049c2791ea23f046d6826d0016398c95e80492562205c40a881910e620a406a80d3012e1af43748fb90dce1b5c21f80931fb240bc73b8db11b5e17241d486b50f7a464c4a08f2b00de20b478f84ab094a47247cb861d03ee0b5416888028d7b0f0415245f38d7a17cc35f52bd8016398c13c8f511f8209b4024801d012a4874958c00b1cc601ec03b8187031a3bec762876523463eac20e8f96a55311a4941c61d07cd12f6321801d25510fb630d81f684f309e478f800b1cc60fb473b801d097a1e8c3cb8f711f860b6430d81f710aa452c0c792b091af18748a3427984f2235c31292831f721c8433c92831f7209e421d92bd1f554b1e7e187991ee14af67e086410016398c1f684611ced4a0e95e8f9707da39dc2659282a57b09e41f68e771f82002c73189a5086a3eac91fc64108c1292e39084470cf1235e1f68e770016398c31a864f1f56118600e90b484f309e4123824d0c4a002c73184170f463dc43ce8fc511ae3e5c02191a32066081c1fd8ec50a3a063417a8367058a401c23086070c9e))) (q (ReplayFast.packedGroup 6 0x545198137053a06d40f74a1fa44e002c7318e830092043c7a8807b102e405c0cd8efb05d64a5c7e1860d007e081c3188f9707d2140450f813ca52f3f0c306800b1cc60b3c94b8817205e4a840fb8f1f230a28cc51686f91f7232dc21c8faaa543002c731802100463c7c7cb9185146628b437c84451f714a5e0058e6300f601fc01091851e3d489e0058e6308460fb47d542eb9df6002c7318e830092416478f80210c22489c16782eb03ee3dc442a81872575489e741810f1ea2416478f91eb143e148409e51eb8016398c01c80411cee3e5c187842910aa452c9405059807e18bc1778206943f0054495cefb0016398c04986571d0624ac0c18a1e91a316fc27888d09f8300f41fb48218866489a1f6c09300163f04731430f8c2248d2159c63100860ff212fd0b300f5066e36b8e83021e3d44049865703363efc38487071f723f141598f711042088c365830f1e3e0fb473b825f121308e44cd43ed81260acc7b886571042088c13383ed0016398c02492b300f6206443983c705490c3e6d88daf0126195c112830f04460a1c141837b1f721894484905905ca00ec7cb849d040639dc1c7847314161f544f9482185663dc40058e63009201bc7d585df8016398c21083ed0bbe01ea159c00b1cc601241e182b300de01ac7d58efb0842061c03f85df903222fc2ef42b38016398c04986571b6236bc1118267054a21d48a592b100360084410419b8126195c0cd82b323d542ce8a592968567002c731804900de01ac7d58efb084618ec0c390b28337002c73186d70126195c0248db11b5e3dc41598221202a089414382831f56005400683111e3e066c1bd82e1059a17fc10342b39ee21b5c04986cd05650f3643982a28337002c731804906223c7c0cd83cd1ced0c4631d842325410ace18783110126195c0058e630092088c009800d00de3eac211863b05663c7c950c0210bfb184428c42b39b6236bc15983cd1cee066c90343cd8c76002c731842308c10ace100820505ca17f411a837a84af1a1411a410f812609f432b8e83021e3efc8c4870b00de01ac1108fab1df60bf49208257102e205440d9017205e426482182b31f56002c7318e830092100c2f6844b0f461e5c7cb8f711f86008c1f481870e860cea159c0930cae09f4110870b0016398c41686791e3e18242fe8621004207d40fb86d51f8608dc2eb83b705b20acc1e687c8a483002c7318417083a4ab433c410f81263a0c0058e63021e095c8bfc42b08463ee48b7c4ad1f55095e0058e6300924a0473b82571e3e008403d4257812609f432b800b1cc636c46d7824f0076088c102825700d618c47b88efb1f2e061c8afc02300f93f062158f19895a3ee2087c00b1cc63a0c024810e8a7b166c255c0f509fd043e0058e63102a4264049827d0cae088c0378fab0846434a049c09322fe3a0a049c53d01263efc7e084ab24823c7c3088637021e199c3718fb91e32457a29ecfc101263efc25592411e3e043c30886370cce1b8c7dc800b1cc6012402792a0821f14f477d84ab021e39dc7e080931f7e18dc0058e6311f6452c9408e8300ca45bc0058e63021e39dc25588fb229619aa933c6110c6e1b949339234a53b18dc334517f81263efc9208f1f0c2212ac0878e771f8218dc0058e6322fe4a0294cc27b05694a0600e804900f549062558fc101263efc31b9241229623ec94092371f2d4a5607882e702794a067e080931f7e4a043718fb92482452c47d84ab0c6e18c4021844507f614749188fc2a50349048a588fb0956043c73b8fc101263efc31b800b1cc644843338f970c1218340218fc308c214747d5928107f5490629e8efb0956043c73b8fc101263efc31b800b1cc6457c023916f809a013c7958fab22de3ee4371913b1f2e47ee2a1843323fd45be32e883ca2bf12ac0058e63021e39dc335c01d00f514f6255800b1cc6043c73b801d0096457c2558fc101263efc31b914b11f614f47dc86e30cd544d61748206a22b147481ac04307f514f640a882921323f640058e63009612ac0878e771f823c64741891b012a12f47d58f2b0a7a197489a82229e33205484c84ab1f82024c7df8637095e100c7d54a49803a18dc3718519949201ea255c0931f7e3c6477d84ab1e3e184428c44ab8016398c20b80931f7e10ac7dc84231f5610a47cb8db11b5e18c481980430902122c1fd850f0956166a78cc10f1cee024c7df800b1cc610ac7dc84231f563f0441e865d095e3cac741804d04e602548fd924a8a33043c73b800b1cc600740258519030601da28cc00b1cc6024c7df84291f2e108c7d5842b1f72105c0878e77003a36c46d78817102a40bc7ec81f70a7a3c6428c84a505011466245851907ea41cc3168ec505ba3f0a29ec0931f7e3f0403780690a793c660058e6301263efc2118fab08563ee420b8fc123fe12bc29ecf2b24963a0a140c53d0a6e166a087c0931f7e002c731810f082e10ac21184291f723eac7cb803d091e469481983f70c1217ec3168f1f0a02147c41e8fc300423b1477d82dd02fe03b4089c11303ed043e0058e631e323eac88a804b009a3bec79591cf1e323eac0058e63222a0134795865d00923a0c0258efb008e024c7df810f1e3e18449208fc10c6e36c46d78f71206a3d4437290150446199c1d9831b050223d41bd902f20ca41fc11b8ec50072) (q (ReplayFast.packedGroup 6 0xf2c78f802104de01ec20b842b235e41ca137c611004218f40248817102a40bc7ec906503ee23bc8978215057e0e04137827109ab222c43282448797002479582830082468c7df863d0a3e0bac73b800b1cc63a0c0248631056620841fd8469091e3eac20b8fb910b2229c45690b509aa44e440f800301a2078c03f42eb87963efc141804105d6459c7e1860d0016398c7418095003a0124049851f07f60fdc31884691e3e149c40b917f00f5149e0058e63003a208c81780ad012e07dc0da8f71059e14860cf813a85d70024795800b1cc60f2c7df863d1d06105c94088151fb2012410a914b11f614841758f708a430024795863d050601041808efb0cd203c430486110c1a3c7c7e182ef0a4e08241598fcd027d0bae0048f2b0016398c74183cb1f7e18f4940914b11f60baa1e5d1a305050c6e3848678854b00ec10240cd902a20dc7ec8817060203b410780cd02a90a0e76282a505060efc0058e6306363dc40c6801f1d06012403b881b20860f2c78f833f059e0b6c7e1862f04050f2e40d90430016398c0c682d7067d0cf61e5837a854b08dc14183bf1d8a002c731831b1ee206340048f2b003e3a0c0248077103221cc1528f5104d20a7a152cec50016398c00f831b1ee208dc7418049031a01dc40b902f0bbe3c7c141838f049e2ada141cec50016398c18d8f71031a0024795801f1d06012415285ed05063ee403b8817102a452c8178fd911f6464c1098f5104ce148415b8237067a177c78f45218126002c73186d70e163efc215866c867b002c7318ec5003e0024795831b1ee23a0c024818d00ee205484c8817104608dc1278e77012a02bc23484731f2e40cc20b885908663eaa141c2a50bda3b140058e6306363dc40c680091e56007c14185211ea20cf49238e6e8bbf0b5c0f9433d9d8a0a0c15286090126105c19e8fbf07db192c33c433d882e182430786110c1a3e5c78f91151f850a96762800b1cc60c6c7b8818d003e3a0c024807700123cac1528fbf0c7a3b140058e6306363dc40c6801f229623ec19e8cb71f550cf61f68668854b0a947dc85211ea23b14141800b1cc60c6c7b8801f1d06177c40a8fd90572099c19e45df8016398c02492b0867b0024795800b1cc63a0c0248093067a084a290cec50016398c18d8f71031a0024795801f1d0601240498077102a3f648c9833d8c9245ba141c0930e221c247a882831f7d0a96762800b1cc60c6c7b8818d00123cac00f8e830092024c03b88151032452c7ec887311f60cf436b82a51ea21c2c7df863d0856199a152c6d700123cac7418093226e09a47df82a50e0e0f0c7e2433d8016398c762801f00123cac18d8f711d0601240c68077102a3f6419e8fbf0bbe3d4413485212325177e19e8fbf0016398c762801f00123cac18d8f711d0601240c68077102a3f6415c82670426148610783011df6192495f44958c4646ca19ec00b1cc63b1400f80091e560c6c7b88e830092063403b914b11f618f4215866886373b143d18fbf00123cac31e800b1cc6007c7418049244e01ec8a588fb246e3e5c175c6690c1218443068f1f1f86010c89a42878c6240d2141c0091e56002c731801f1d060124049913710c2452c03b807b02fe10ac2118efb1f723eac32a883c83df1c247dc419b8c360b7403b884f03ed043e01f82d4801300247df914505d600247df800b1cc63a0c0878f510092066c78f80212562205c40c902f1096025c7e182871df6061c14182cf05ae3b1429081ef02750a1e0058e63031e066c78f8e830126195c0878f5100123efc14182d71d8a03c4035800b1cc6008402492b1102e40bc04b8fc31036410c17587911f8a125417e8227204605d414382ed8baa3f4a0cdc00b1cc6043c7a882eb00123efc0cd8e830126195c0248db11b5e20b42258f9700464ac440b881b1046410c176806b242a089401d803f05fa39dc7628095031a28cc19e833b0ffe0a7408080aa85db002c73182eb1df6061c4a742eb80123efc0cd8e83021e3d440bd82eb1f2e0bb47b8831b1e3e112c416431b85060b5c95a42ed8c46002c73180930cae012433c879f086a111c7e28fab1f721bec2ef42eb82f600247df819b0016398c74180490126008c1758fc30c320bb47b8831b1e3e01dc40b902f03ee0b740cf8ec48637195c312834b06a20894006820685db002c73180232562205c81780971e3e15c441642eb80123efc0cd82ea83df06d40e583c103dd0bae04986570c4215c433c42838016398c010804900ee205c81780971f86206c82187911f8a0f0c19f40098016398c741810f1ea2024c32b9227050605ec03f88151036410c1758223044a099c17e80091df6210c8cc8f708013072c00442eba44e002c7318e83050605ec03f88152132012403790d31f550a0e0058e630126195c1418ec505d6210c7b8818d129d0bae0058e6305063b1477d817f129d0a0e913800b1cc6043c7a88e830126195c0248db11b5e0bac03580f1044608941438283062a0c6c1bd8f7105da3c7c010861123d601ec40b9017205e43fc04b81f71f2e3f0c167904c85db00fc1768201072e446a175d2270336002c7318e83021e3d440248efb05d64a5c495801b0042008c78f88011f2d24ae0058e631d0601240878f510336489c77d82eb252e01ec40b8819205e212c50f8f1f23d6419449581830396) (ReplayFast.packedGroup 6 0x22dc1fd91db8172071a8abc5d122ae13227ccc4df23b53e0e4ba81df1319392e7c18e4b083a3e62040c70301014afe20c84271c394af62d387430f6a42a47fa45398a72166a95dc7931ea54ae609282f6a55b0df414b92ac841318bc10452b78ba2104c26452b587764ace3b785d30f91049e0938926a42b0e5490a52b18fc61dbc43146d38ede1b4a957c069082915d62cf8fab0ae94ab61158244a54716d47f252a187621fb492352978e860b7a93cc4fb01f549c61a99270a4ef0d4c43552718fe60f4a424c5c907521d644245247871a0d341e9524180ce087a916c67b23fe0c8a913cef503963a028b3d1671269485e1d485c90f7d485609281be8dfb1a4426886fc9b6318ac102493b870e36c43a1884512764612905c5ab0f6547ae07a91d58e6e13fa811c31500d6408a8d9c2991f7d21260a987c1109207328d7c7ed242d46661a783d28283175c0a0519580d6087a8c7c3d707a60eb415a501b8fe23caa45cc5b5224915de3f3901a88fb11f42bb85e090d70e441e9481190d620440dc487b875a0ab41ea457b85be21dc43d888b117215ec28551858d2e16ac3da517f8b5615d28b7c45f093120d63f186cb1069459e462850a900f201c447469d8d421a743035163875649c28a2c353209144d602e808ca2370e143a187b0a22b2adc29a50ff855e482a871c6b70f7d424e16082f48b17162c24f507d906223142358506a0f718a41fd48139026232a43fc87f0f7941361c28f190f6140d62da8fcaa0070ec43f3838f06a60f4a7eac12505e939de1c782a91ced3f3e1578fc58fe23f0e1a983d69f7f1adc37e4a218bfe28827b8c5b51ee13ee63f883d49f5724e446485e09f2f1fcc1a783d68dfb1bf43df4f718fea44927a8c5cf1fbd22463ac82bf11213cae1d5834907a53c7e1c28743021a0b7c43d8879102224d40dc87b501461a241304f19a0060b7a77dc2f91d8b0dbc12e4e8382663f2a448c8910f8139de1d683d49cdf16d48f44e638eb21ef2702c2bf111536c61c085a5015236b608681b8956f234c4a34aa594f228cc0ed8aa4953b01048494a218c0a1a9250fc3ab06823f3a500c03f040124ae3128202920316d448048ad8b6a07121a3c3ab068e0f4a451c61d2469226e3128865806a0812425c44322c520e604b82d925851a16024807689ef0634943884f00fd0f2e0328fd486b7192410942e5a18a48d2079c0f305990b560339278851718440108817102a40bc7ec906503ee44bc1c0822b0015024e01090c5061d002e31e804d225e0a2c10a40098012024c25d800a85170afc0f7c3a104ea21b41ad41bd8c7a184437c866680173eac0de8f1f0126002413b8f2b0c9207bc00590e31cc507be00480930016398c25d8fab08463efc049864b0016398c21081ef248106f600480930016398c0de841709763eac21184211f7e3ee43258625063506f60498009037a12ec7d541bd8796024c00482771e5636c46d781bd1f7e189416a8ec510720a2c27b8efb0d0a0b8417482e51f86212c102822f06f6073c189835102dd212e0058e63003e010c44d8f968d0b20e40058e6305aa3b1400f81bd1f7e1894049800904ee3cac10380431f2e1e6444d8fc289ef002c73182d51d8a007c049800904ee3cac026817f231d0a2e41c800b1cc60b54762801f037a3efc31280930c96002413b8f2b079601346d88daf0022081c17082e905ca3f0c1458efb01f605fc27b807d102e405c38491951f2d0a2e00b80f90e76181c342837b0516073c07448398016398c16a8ec5003e024c00482771e5601347b8818d231d1c26282922c85ab06f47df80930796002c731800904ee3cac026803f05aa3dc438480f11072205495c884b00f920e6049800904ee41f20dec00b1cc606f445188651d8a00fc82c82e71f86081c306883890cb06f4049800904ee3cac0058e63009a2192451c1bd0126002413b8f2b0016398c0268709115a0f2c004800b1cc641640788fc30c1a32dc425c023003a3e5c73b8099208106f60058e63037a063c7b841bd8016398c0de82e703123b120dec17b1c0a3bec42581bd1d89212e1e5800b1cc6024c00482771e56013401f80f1040e182445143cb8016398c00480651df6060c004806500d23eac0058e6307963efc2118709012609dc795884b0016398c211804d05ce22b67628865803e463a425c00b1cc600240348fab07963efc00682070c1220e63188f97004632da384c093001209dc5008f2a8797024c00482771e5601a47d580651df600343128207059e46143d18f7105072364180907a84ef019c93b42718c7a19a2004c3cb0016398c741804904e23e5c011807b229623ec0048277246e3efa13bc7a30505002614180091e5618f413b42839ee2002c7318e8300123cac384818f10720a0c77d83010396453c51042838796002c73182711f2e008c0048f2b0506430c7d542838e1220e414180f100da150c0ba48398016398c1e58e83009209c47cb802300f620547ec80091e560bf41938215110e18f47d587651f7d1c267b883cb0016398c741804904e23e5c011807b102a3f640048f2b0e123bec19388d9060247547d58fbf039610fc41c4709832a0a0a293c30103962a721e5c0930016398c1388f97083a3eac2138f1885d705343ff427185060024795800b1cc63a0c0248dad05d639dc8d1851f1f7e))))) (q (q (q (ReplayFast.packedGroup 6 0xd8c1b8841b1b260bec69882f105ae2b62609c87506c60dd413092dd0bbe352c03a8bc5006a00cc63392db0b0e16642508c03182612b46bf847325ad304e43a92dd00ea2f1401a8cbd25b6177c6a58c031b4a228c609885110e636f46c984250dca35fc97b84af187136f643a92dd00ea2f1401a8cbd06c60dd413085df1a96300c96d803318ce212c8fa8d7f095e30e42a192931925304e9338d930886269203ac87525ba177c6a58c03003601d465e803f1b7a364c21490a1243a35a425d8da50dca18dc89d8c12a43b10a497150a190ea4b742ef8d4b0036300c03a8cbd007e36f46c9842918724a0440b88152296405c7ec88fb221244dc6bf8ce52372369485084ad216a35a2850c6390c7636bc6b48541087247fa6decc671a9636f420e84271ad235fc32784ad095e20f46d28c39192602541368049243a48426decd4b18ce36f440b90170e121e5c6d44dbda42201ec649804f0eca35a203ac8a310aa452c03a8d69009e107403d40759b7a228c42a90312296213441480752502235c6098c3880eb109c03a8d7f095a12bc6d28c39012a09b40694dbd914621548a5807f0d0a10742138dbc8bbf006c021803700824b6c65e8bc518ce177c9088c932142364c832884d1fb24b9c03f8077084601346b491fb19c94b9e0d881af02f6063489981711a620bf42a183151ad2221c67250a18036484464987651ad2013c8505211809605fc03b4dbd987235a4609c4af1afd177e6018817205e07d418785df0c36364c69887991b512cfe04a80ae90eb0d8c1ba826125ba21d46098dbd047a16642c39211167e127c5de8b4988ea26f259fcc1306c60dd413092dd10ea36f411e85990b0e4b9c1ed8477094206bc55481ad15060d8c1b581df03ba2d2459f85e907a94b9e1b1837504c24b7443a8c13242236f411e81ad176a01049478b9ca42336f411e81ad006e00cc908928f18ad48462c38599006e128490852d7835a4bba6dec01b172a00dc01a803317e64b6c5f192d717fe1e5c5ed8be317e60d8c2c383710b2a302c17c85291b794b5e30a86ef20ca2154817903111ea49445fd84ad17ee106c31d8666982721d496b8c1317ee4b7400d81b1036612b45fd86f3260e41045f992e70c2a109c8d083e6a60f4b5c5fd86f318262fdc43a92dd00360d8c1ba8261035a4b6c5f18617260e214442a887322960a9c25d8bd90d0a079c4b64c13a5ae4b7400d851917fe1e5c3ce8c0b0f5a304a984c79718154c1e96d81f517c5146602786ef0c16108c31d8518a60b0c54692530388ee10a41f352fb885612ec6b252f987ce4b663b0807aa5af08f41b1837504c2266a805c477201536f628282dd167121d61ba92d704ce4b741b1826110ea006c6de86df25b22e5401b803517e64b6c5f18615054607d4979d02f10e14b6636f823d054621c43e3902f11ca220c809d013008600dc5d25013976a00d46564dbd8b32161c6038bc9047a4bca43ac37506d64b5c147829104ce4b7400d887525b64be430b81f510a221cc15186ef0dbe1bc46cb879d1b7921d61ba836b25ae0a3c14892dd06c609842cc81b10b0e06cc82084a1007e06cc0d8904104ce006c0d7901325f61b7c96c92fd047a0a8c43888750f8e452c472807718ae05ec0bf818d19063484980c31522654bf65f9841d25f94b6636f81b30362410403d88171032405c43982a3047a2fcc5ed86150e120f9c60592e725b21e5c5ff52fb980e353c908c23d25e9404e0d981b12082001c97d930100fe205c40c9017104621cc8098c072422353a809c04b009e1b7c80982a3047a2fcc5fb86150cba0f9c41e92e6a603012c02781b3036241040d7817b2602404c0b8816f26060c5462d818d1a494c0e025854320271b7c33e8bdf190608f423b9012a603012c0278c6b1ada325c0c691cf1a694bee027800725fa4bec6a78d6d084e4bfe2578d82a5fb2fcc5fb8427095e2fea97dc6df047a0a8c43887c7104623940578d3f095e4b9a97cc01b0b32163c2c3859525b62f8c66086df054621c443a87c71046452c4728cad008231246548077000e013c057916108ea12bc0414ca9836206bc0bd818d02fe32a463a831502dd4b5e96b836306ea098496d899aa5ef09b415152f3806e128497a8d4ea5af4b741b1837504c216640d881ad0b0e06cc820803f09424b5c6a78c0718d611dc11e92ef836e2a0a96bc1b30362410496e803506c60dd4130867d0dbe4bcc5f98b950c2a4bbc5f382230c6a19743288bf717fe107402792d704f22fea97ac47713794bce11e899aa5e3150419252ef84d6190c0269219a432084a96dd2ef25b6300a977c239047a32f2976d2ed04da09a467452ed8b32163c2c38595183e09ac81b52eb836606bc07452e9a19e01ea973d2e708ea11c45f952e797f611dc6a152e5883a42d2971c63b21694b8681792df91ea199296ec1b10366006296dc23b17c54b660d981b10c6e006496bc1b3036241045f9801b006a00fc5ca8bdb085240ac333850511f6302c8a5862f25b2063496b8beea5b301f4342804f17b212bc5fb52d785d2080a34dc69b0d3e181a96ac5b9013e02642cd836503894b4e0f581ed12954b460b3816b003108261778208a59f0ed42ea816d08fd2df62df85c116f94b361da815f03a14b2e2ea816103a54b262ea816108fd4b1e1da816903a14b0e22f84990c5a) (q (ReplayFast.packedGroup 6 0x452c99a910900fe48440bd8dbd1915496e8dc925b1b054cde36b90b3265d4cd60d881b32082006401f8c5f2212315a999c1b1036631d464590412212320a997c01d00fe4a0403d817b009636f49975331861e024c93388550092012c8a5807f02f636f464b932f89763062996c6d726324c9c5f180212656452c47d86d70cd94cae03f807b02f6012c9945327a63206c40d9862b208200645f9801b007e2f6c993807f242205ec994cdbd17bd4c9e40b914b202e23ec38491b92242302c60386390c7a1a046078be70e66435298cc1b103662fdc98c863b009e41045f98023264b440c8905315a6164c8403a87030dae046c2cc858f0b0e165498a9319264645849338d6ca6470074971531997c62fdc188c04f06214c5603a8703023606c40d99041262a2fcc6038bf7004646e40279102a62b06cc0d890410dae4c646a78d6d0c764c5298cc01d036606c482086d70c6e4c5485a8d3ea62b0074307912111ea23ec80b914b07d201fc03d850102f6013c987818918b54c2e98c931f262a2f2408d86e526162ed45ca925b17794c8621c89a4a63f138c4d2531d8b32163c25f531982364c5498c531b80b624fa98ccbc90dca26ba98bc09523c94c5603a93150e024c2c5da8b95023616642c39317177a126c37c847314114c565ca930b176a046c5ea9315177a4c5e2568bb9096245e402a8b98a62b1bdc92d530b972a046c0d881b320822e941879267205e2f2447a81b3036241045d286110cda445c9855313895a34fa6dcc48d010135d66078cc70126499c02780491b7235d425d8c40a623013c202530f836206b401f8138a6172ee437c84ad17794a4e34090d48bbf10244d2452199fa3414203c62925ad046e2038d0925ba4c3408d801b17d601d41ba83630a42105c9858bad085210ac2118cfd1a0a34040218041091a096c6528c5107ea4a4c0fb88552296408c2ef530b835a00cc8488c509b7b06c40d7854302e114862038d0925ba4c3400d8beb0b3206b42c38521006e00d401992ef19fa32946288d050936442423988a1101a07dc83f8cf9034228bc0828a728a43101c68492dd261a006c5f58bad0a4201ec6de930b19f14c36307861119fa010c652530ba6161e3c68c530ba29623ec818c6390cd136f68a588fb102e40bc80b8dbd19fa183c8848d050cd218dc31d8d11095a34026dec0430082329483f8c508a4306c40d7804f009a012c6808ccf18fa19748fd883d0a8605e418f8cfd1a0a346423986392009046e96e801b080e34245f58075036606bc30485fb0c5218ac3138cfd194a34549858bad008a10a4290850102360fa4450881f101a025c67c807b009a012c6de45219a122eb42148ca5035a40c442a81f7012e0b3c2908cf8a063452c81888d71a0a01ec027804b1a0220f463e530b9a2a329467e83630b0e0dc42ca803318a24c1e29482f90a0a0b7457a52f580f6452c47d9230a5df11444d252e78c52111496bc48d07f14a4e28f851d18a20b7468a4407836206cc2038018a43b136c33c51f58dfe2932895c7b91701408e30086ac9b7b31f48118cce96db194433c4407880e33f400d8b6d0c6a192c3278d0125ca2eb4019861696db101c67e801b00ea187c5f5837506c62db4019803f175a096c6528dbd1a2244ac8fa8d05241f1c5433c51f5884e48fc46b8d0111421d9440f8c7d009601ea895c417087e48fc6804dbd8c3e16642c386ff0d024504354844f09352db62038cfd003601d430f8beb035a31445b686ff0d02450420b843f089e11546808d05212e2eb4022804f08e61aa403d81f9102e2bcc5399017021a0f925b6c4070c2f34446288cfd06c6163c1b5858706e216543cb879d0f161e8c68a85291a3a1f2c68c8cf905ea14143dc82db16d9101e00d807506ea0d8c02180370082096c6528bad18a2112c20386171a0a36f466787970f4634541128cf905fa063441c4dbd9b7a34043248421216936f6026876520a6417463e852b1a3205fc07692110612483c0ab440798a22eb40d786350ca2193c3268ccf1a023464026912b18fa21d42958dbd033244cc17e888710c222ac2034dbd9a32333c6288ca506c60dac1b88cf905e20c8c16b892586062bb243ac1b106d60dc40d7817102f2066419146178e2a123435542038f4633e203ac36306ea098496e80751a1a2fac1018cfd0086329411f804118a200dc5d6801b1106214442a8825229621d468486171a0a11d421580af000e01ea30bcd09194a220c42a914b175a111430b85df1a02013c211807a8bbf20f42ef46179a123294441902f11ea185c5d68635124a108c68084ad1a22304e36c8664924b329411f8ada90eb34343cb879d1a2a1eb468e45dfa42231f2101c07517d6343496e836306ea09842cc858707b6185423b84a10bbe08fc652803f18a200d45d683db003606b42c3859510ea304c1f3889d1142209440f82030c5e3454294850516d22a4c0828924982710a44958d0890eb00d45d6803f06c60dc443a84291a121e8c3cb82f490eb00fc6288035175a006c1f3889d1142209440f8875124b01e4003892490eb00fc628803503122eb22efc5870b320f6c250807517d634341b1837504c24bd203ad2dd06c60dd413085990b0e21d460185df0942352c03a8bc5006a4b6c6098dbd214211446bf50a188e626f26decd69006600d44dd8c67197a) (ReplayFast.packedGroup 6 0x35943208bc1003a4b946a34b37836206b401f82e7033e04da07fc6292082123400c825b008203fc508c445142103fe6318cb90472013c00e8363035a0dc46cd82f90c360b740cd9235166e29f407f884d014e1fe28dbd1b7010216642c7930b0c9e1322985d1b7010201d438a861f26164b8298ccbe719d2336498b8c1ea61710ec33c51b786c60dd48db825b00ea1c54040836b2616105c4169315851e4baa987c61f24ba19e2985c44f13494c1600e802317e54b862cc858f0991499e93392e113720a644fc52e1852e0a6c4e052679366274414e89c8a43b190485a51b780ea187c38a86ab0d4e180490e5155868a0bd2429cfdb0425020603a86810e06214c040861f0d4d2d3e010801d17c5020603a88531aea11ac08d8bff1782351c00e80811972228c30e8855229623441729281009e46da468c41d22a90206381862b11a218ac5a78080a36f35945abc4bb1869082601f8208969f136c4d2485380ea11ac1ba836304b6214c5a78bff0e0618ac4688b56a2ab12b46b24b57836606c48208d470c562d5a78ac52b26212d5e2568d65003a2d5c8cf8d9e96af12b46b2804f003a1c0c34087811b361864352846925f12d3e32580750d021c0c1b1837504b618ac90e86a490a711ac03a836306ea096c5e0864b0c561c0c42948d1836606c48208417095a1ff41f68bc08ffb105c3fe841d07da35923fec41707da351a235c07506ea06c41b181b308d623443fe8b312082096c6ba4b31895a2a74214842326252a765dc841b17691ff603a88d10d0211ac08d837503620d8c0d98ad90c52410412d87fd172a2e945de8239004e0c3c20f88511772209425d8b99167e11a435647fd86c60dd40d981b108d62b64820825b11a2105c08d81af0856108c5fd91550106357c11c830f0976488c42688551862150c8a58985012a012464587fd0d09234623581b10366234454e904115b32b64214842b1a852b665de842517692a76468846b023606cc0d78a9d172a2f245d286e504720c3c428887325ee0a8c5cc826701d12a760d881b3085210ac2118d4317f645546c180831abe1b9411c830f10a22154439914b054609ac66e91fb0032322c020921118bd23462358417023601d41ba836316ae096c78a8429084623445f18bf317ee0084314848d153a0fd42578bdb0a3a2f646058049033605ec0bf932891a30d8c1b88c3d11a233046a782390c52123454e83f518d614746da82f905ba2b62468c4af11a21b946568b311851234637284af06c60dc431492e7091a01041fa851d05f223446248c17166308e418792f325ed23461ba836b095e0a4400e81ad166208e460e8095009209b44b780a9169e499c08288d096631b9400e91b7104640bc1878c1d012a012413680ab1662499e08087fea36f007440b887124224bdc1518c1923f64bb261ec5990b1e161c2ca9161187a35b278acb5702362e545e48ba5187b1b9431b861125c20c3a5abc46b02360dd40d8836b036641045ab8bc9176a106c5dc84af17320a445264b57836606c4820811b06ea0dac21484231a9e34fc257829118522936136899c91a3205c03b446b82364c2c23588d1149a007478a8b5725c646da5abcf152616046c23588d1149a06cc0d89041262a006401f837506d612bc8139267102a452c7ec883711f610e45ab8c3d009223bc674865d23fe20f4295930496af1b948dc8b5704da30a2982cc3d18d6325c47780ed02fe33a40ab82fd044d499e00e807f250201ec0bd804b1b7a30628dbc01d036606c482081af1ada34fc8dc860f11ea23ec80b914b07d201fc03d850102f60134025930f19b2321c62d816f031a4c1278ad30b023611ac4688a4d236e12c42568c2d012a012494088151fb220a447780d319b2099c78a51b7a61611ac4689323149b06cc0d8904117e646dc5268c06a36f06cc0d8904117e6046c31b91b9264223cc5fb9099236d2936011926691a311ac08d930b11a21b945268be3180e0084933c4ad25c62fda6dccbf31aeb18a46dc4a4d823611ac985801d26424ce2468c46b02364c2c03a88d1003a29349909266949b18ec027831100f6452c47d8667224218243068cad198611142468a118a3a0fd2468cbe30c224c845fb863b009e45ca235d31502364c2c03a81a5149a2fec37c9319264e0ffc5f1861100424cac40b88192296405c45f88fb0cce18dc31c8c071aea1504911843317e6136426b83e90b3a11ac4688a10949b19840d881b3264a4104526925b88ae2692526c5990b0e06cc0d893252082126c03a862b262a293408d930b264a496c37c9332a65b36f4641525b836606c48208d831a861b9492d532582364c2c99192672662046c985932324ce020c37c932526763302992c11b01061be4985932324ce4c549978817202e4424656843314054c5608d930b00ea1b5c98a932d003a4cdc9929339a5c6499e2cc858f0b0e16548b0809324ce01340248d6d19b209dc6165325803a19842cc81b10b0e06cc820849b08ae4c949718d3ea64b00748f68d5f0c76013c992533780ea046c9859315265a1b5c998933726723304041933b8c6e44ec656843313494ce698a807502364c2c99693370dae4cce99881b10366410400c803f24b6353c62b933320cd4cd630286aca667007447a88fb202e452c03f921102f636f4999525b803a496c47a88fb202e))) (q (ReplayFast.packedGroup 6 0x163c2c3859509b2096c8b0861f247e28ea2f7c7a31a4913660d981b12082166404085870bdd0f9637484d6814b136440b811b047208dc00e808100ea11ac07f80790c3e1afc052923f07ca28ee66089098d021f3637f86a687cb08dc2cc81b10b1e161c0d990410936082690284be814b405c11c82370b3206c40d68587036632c4820849b1a7e0f9c30c8d710412316c53980a507c91afe04080ff0b3206c42c381b3009e32c482085ef8936269a26cc11b0472020423580ff00f219ac027804d009633646588c8725ba1f3401f8d2518b6063403f410f998234d40878c6a80f316640d881ad0b0e06cc5ff8bc11af6359400e8421009e136403c82391972410424d84571a8e2a440528019007e318c1f28555902e01ea1f2d0170ffe040c1f2407997fe2f046bd8d6509b2013c210801d0b3206c40d685870366155465c90410936115c6a38a911682006401f81f918c62d94082810d00f21d841f24555809e108400e81d489b3013c210801d036206cc2398d47208232e40ead1b505c903fe040846b023601d41ba81b106c606cc07f84d917fe2f046bd81d50c52410412d8cb9047217bc23486bf036606c400c804118c647ec2198c8f23fe0fd40bf855514751afe23481b3036200640208c63208232e41b18371082e13348ff83f50a3a153c6cd82f905ba2cea2f7cbff036606c48208cb9047200640208c63003647ec6479211102e208c0db80b083ab046c235808109b235ec0ea8d970dd22f045ff81b3036203fc00c801b1a8e109c23986b9197200fc63186bf0bde323a35fc1b30362006400d8bff1af61ae465c803f18c611cc21391cf1a5a063435f45ef809605fc2f741d58236020423584d9178235ec5ff81b30362006400d8599035a161c0ea849b1a8e11cc35c8cb9007e318c0db89788d73109c35c41d580ea1a0423584d917fe06cc0d8801902360dd41b186292082096c65c82390d5a01046318bc117fe006c0d6846907e612ec61a89bf12da012404a8b3f0206075226cc0ff010201d426c86bd8c3e1a0437f865d0b32161c24a849b0d4913663d184d88bdf135c35e807889b31e742f788710102163c2cc84c51212161c24d811b06c60dac3e583d1148a2ef45e48bb517622f5423983c316f2417426c4a4586d6163c3e58b5720ba29142138d291b1e242c6c54a459a42356c6ab890b87861ee44fd4909a5fa2e52438c43f134921be3ba83248d7f1afc03f45f3831a0b5c52245ef8236020403a80ff06c60dd40d981b12082096c2f780190082006c2f98be317b61d945ef804b02fe066c98445f3836606c400c80412082006c2f9808318be1d94645804b02fe066c3cb8d868be717cc830483f86d60dc482e8765064917ce21a91ff036606c482085f31982402411c855f12a117ce13381b3036200640209041003606b42c7836b0dd2266c11c8c4920ba1d948228cc718ea012c07685f30f721e7466545f38be6260448580a5101517be21a91ff036606c400c83db0cba2e545e490130472405424a871325621dd45ea89c309b31ee45e840ff8102046c1ba81b106d606cc07f84d9172a2ef45d485ef051e2f2413586430dd224248208ba5004e08e4151887110de40bc481883f03e924265d48bbd172a16641b5858706e2126c5da847320ba1d945e8832b17420c245a945ef9212105c07f864f0bdd242607f864f121210fc2f7490989b22ea40408b9501fe046c1ba81b106c60dac0d9828f179209ac4849041086a096c5d28239166524265de8b950b32161c24d8bb508e62b923ccc61f06e2165434086070f321e3439d44d98236020407f80750c3e16642c384d917ce01346da890909364c1403d88151fb21ad48fa8c06921336d426c8be7009a046c0d881b3208224245a78c07228301ec86786b49b6b13645f3808117f6046c07f81b10366109c5f990411212468c3b28b4f180e2f6c5ef817f19e9136626c80ff0c9e36d2484c0ff0c9e242403a5009a3461d94635817f192d36d620b80810b320dd42c7836b036606bc2f7828f01d21312292cd43195a1ba42924cf5809a245435a4b579b06109c6a745efa28201d226cc11b010203fc03a861f0b32161c26c849b23ea17ba5a2c6ff0d4917be00e81b1036617bc00c803f168a013403d8817102a405c7ec86b51a9e31ac38487971b692d162f781b30362006401f801d19ba33a466a8c4d0dd211cc35f92110eca31e22f7c01d0bde337466a8ca10d73228c80488d68bdf0074026807b102e20548178fd90d6a33044518d4e89b3046c04080ff00ea0dd40d883630b1e0dac0d99041086a096c5ab84d9009a012c66e8ce9194231e437482390cf62d148228cf10e262d1c3dc8cf489b306cc0d89041003a01ec40a8819120621cc45f91b719ba33a465086e904720b9426c82a7168a17bc2f687130d721f6c67a51b7803a01ec40a8fd9036606c482086b5198208e456d4b578c9e242637f849481ff0204235811b06ea06c41b181b317fe2f046bd8ce101fe351c820825b121232e207fc0ff1b2e013400e8473084e01ec40b8815202e3f641f385ed11c62d5a07fc04d003a06c40d986e904d61ad442e886110e6452c151807b0472109c65c90411a8d020608d846b236e03fc1ba808106d612bc1488c35149a365a07fc46b236e2f0408d8bff010201d41ba81b106c606cc6b280ff1b2e) (q (ReplayFast.packedGroup 6 0x34c46bf864908424342042c079001a0d2c5cc8067053e0d8c1ba808504c22f145ca806917722ea40328ba125362e94441884d1fb223644438bb106121e345e84085853e01e41a58b9900d2019c5d48065175a0dd41b580850ffa2f24147826b0dce1f343c28bd49687105c484408580f22e545d6800d010a2d0a5a4c715097d2d0e03c834b1732019c5d48bad008e2a045e487fd853e242420b87fc950309ac85c86b49213187c415c64b227d1ff614f807906962e640328ba100ce2ea40348bb911b61e2c5e8429f80f20d2c5cc80691772019c5d4864900ca2e845ca8bad17820a7c1358bc90ffa2ef437c841f11b644ec5e88bb50ca620ac340916d179a1834946482b8ffa2ef45d68b950b320dd41b1858704c22f1424f823d16911ff603c834b1732019c5d48bad172a0a7c13584b117910a7e5cc8bad053e2f023e6cba117522ee42c7836b06e216545e8832b0a9a14bc1848b54853f019c5d4804700d22ee4324821310ba21cc3e68bc5001a06b40d78085053e260c0ee896a8a4b0c841808ae0869701e41a58bb900da2e845d6806f175209a41b580cb06ea0a3429247cd847a1bbc151434b80f20d2c0358ba10d7b06bc8464085846e0212292c1af0893072c4c3434b87fe032c5d6807906ea0dac5d4828d00e209a45ca81ad035e25bc4c381b703b62e740ca895281ff187c33c4085847236c45d2407980ea01e407f811b010908267c189f683ab2fcc5ff841b17ed046e314803708924b5a042c079035a4b7401a8033010a2f8c8488c48810b01e496e836306ea00d412d899b0066046c042823917b502161b1837500f24b7401a825b03aa03fc08d81ad035e08245f9882b010a269420d8bf7095e065c5ec908d17bd082611c928e83ab06c40d9801900f207545ff811b06ea0d8c01a803304b632e46318239035a4a3a0eac0ff00f201d42cc83750b1e0dac30f871508a619e432586510c9e0a3c97584c881ff01e40d881b30412075407f430f883e109469f41d58b32161c03c8a3b093607541ba81b106c606cc00c803504b62a020eac1d5061e01d42cc858f04ee0d2c5ff86bd09810d2e08d81d500f206c40d9820914762fcc21286f9036206cc00c8a3b17e600cc5ed834b2352303c31c902b0a0a1e6c605434b80662f6c5f1836306e22fbc17882d7133d0c3e1a5807903aa046c0d881b30f9a14945fd8d831af61b9498e90610032099c01a8083061e0f34428452580f206c40d98209023601e40ea834b0f9a16642c38a3b09360dd41b1825b25ba006c019931d20c2099c3fe90a11a8e32b46a7852525e60c3a3fecbff17e610943fe47cd814a1f3451d844312121094572cbff047232e2484ca3b088606c40d980811682006400d80330ffa08e42398cb91e3a493a3fec1ad17c62ffc6038bdb0c3a1be431b902b237223d4817844103ee0434538434b8b3201e40ea858f0ca208941a584be8f9b2fec11c8082888724245f9434b86d60dc4425844301220d2c0b1886e88d7042495e41d586ea0dac0d981af15ca075414780e883ab2b940ea836306ea1ff412d846b023606cc0d784d901d22d0436689c10f9a1be46b24b418b32163c2c3859517ee08e48b04b33986a09a46704ae580f228ec572837506c61ff412d8599035a161c24d8a4495cb0dd41b187fd04b611ac03c811b00ea16640d8858f0b0e06cc5f38bd9098a006401b849b17e62b9490290bb17fd2b962cc858709362fcc902842517fd07561b183750ffa096c2358079023601d42cc858703aa28ec24d8a80952310646a34a81835a29164b589a70152266a51dc1b1036600dc00c47cd80ea1a041b183750ffa096c30f87cc83ab0ffc2cc858f17ce2f8c51d8bff03aa12fa51dc41f247a06f2484c23919591ff6052807889b30dd41b581b3035e03a425d828e88d701e40d881b301fe082601a801881ff2fec03c811b06ea0d8c12d808304724b740d68033251e317a052c03525b902061ff931c80f302040528bbd01fe357c1f785990b1e12fc2608079218609dc66e4079810203fc0528d5f177a046c235807900ea0dd40d88363036610740ea8d432082096a052c075023611ac04080ff00f2187c2cc837503620d8c2c781b3014a11a410483ef097e130437f920504b641043fe827709b211cc69f86bfa186335226ccbf721862f9a1f7c1b103662d3c820930484130294234811b08d6020407f807900ea16641ba81b106c6163c0d98b9508e62ed4820825b0411029603a811b08d6020407f80790c3e16640d88587036602941f78ba52082126c8fa931c87df03fc04085990b1e12fc1b1837503e2096c08d807508d6020407f807903ab187c48440a580ea046c235808101fe01e430f837503620d8c0d980a50842109c69f904104b607544848d6c83ab16642c7910a814b046c040846b01fe01e40528bf7009e06c40d981d517c641049828bf303e701ec40b9017236a0f9a0eac04f00ea187c08d837506c607c4010825b00f6206445f83e51212301a052c11b08d6020407f807900ea16641ba83630b0e007426c81f10d72096c052849b1a7e481491f8d4e814b029426c836306ea07c412d8add036206cc00c836306ea07c412d811b003a03fc0d6804107de0fcc5408b4303aa316c083810d00fe213c0f941d5803a013c0ea44d98236020423580ff00f201d42cc837506c6) (ReplayFast.packedGroup 6 0x161c4428091094215bc27644b98b32163c25c918909911c2e0d981b1208210d665e8c671a62063403b8817102a40bc7ec809721ce36a43c08dae841f10744d240cd8e4216641ba81b106c60dac2c381b3094241043118a4b04c6192c32882930569029e2cc858f099610d4260820f014e300c01e80cd041b06cc0d88063003103360538c03041e00f421a8c39041a32f40d28bc5004201243c687fd19ca1c2c69880cd00f6205c40a826f205e3f646c9809721ce36a43bf8dae819b1c2c698820f014e300c01e878d0ffa33945e28435187201241068cbd004210ac6c78d931926188c410818718ce033403b470b978a1c2c21587a31b251c2e10780a7180600f43c687fd19ca2f144298435187201241068cbd0042069403d92ab04de36946c986550e1612523c6c4350f19214e10680a71806132c1ba8363053d1ff60d881b300de00623c6c58f0b32132c260420f8996161c2cc84991a9610d461c820d197a029c601820f21da08dc0188bc5084e0124323c61d005e43140fa4435841a32f40538c03099616642c381b3035e10d4686820f046e1e34034864701d2352c24c826704fe09ec017861d21da369467280310c862f14026885303e91e3621a8d0d09961ae40338ce51ad2132c21a8d0d0d7201745e28421041a32f401090c28d7316642c781b3035e03a413f84be8c8f029c601803d036206cc2efc069003110d610680a71806132c1ba8363052a0a7e12e820f8b3206b42c381b3018a02fc01e8498841b029c60184cb0b3206c42c381b30076083482085de841b029c601803b0c8e18c41068c930f1a478c686420d841e132c2cc858f0982029c601803b035a06cc1068d0d049e02fa106c05d178a050c35c8ce5041e35a4023820d09960a7c46d8daf0ffa10d44d247fd830601fa21ac6b919ca083c6b4820d0c8e192440a914b213223ec21a8d930f061be4333860d1b511e361078d69041a1ae4672806521fa30e2323c0a7180600ec26585870b32177e24c90ec841f011c10686b919ca029c601803b099616640d685870366018c034806d178a30e464985df1a96126401180c7049e343413490bb00f6364c40a8fd90426083c32383011b5e1e3469845df80d230e410686b919ca029c60184cb06ea0dac2ef824f1a1a0a34134843315c508360538c030076105c10687fd178a10ac2138d931a96468c8bd862511af0d8c1b887a305ea081a3fec20d082e029c601803b06c60dc40318d69083e10646c98d4b0c4a468c8bd820705f60bd235cc4cb0b32163c845820c8bbf00ec2cc81ad0b0e06cc063924d09310a2e0c3807e841b029c601815180764b72053c4cb0146083461c8151014e1ae46724151851629145e284cb0b32161c051849f082e109c8198d4a814f0a2c5228bc5041a30e426585990b0e028c24f81b1035a06cc05390411a9611cc5398019007e362a053c01d009a01ec40a90991fb2205c2cc85870146127c0d681af00d201946b48c930c92221c202815302a22a8452f80a70ffd0a2e5228bc5003a08340d28cbd0bbe364c21586110ffa33940268a4900f6024c14547fd841a30e405184cb0d73019c03a827b00ce3c5c3fe45df841a30e405185df19ca12e403380788bbf32f435c8d4b11ae188c5228bc5099616642c380a3093e163c1b88595082e10842ef83f920d635a4490800d0c9e417428e905e91af29145e2804d003a01ec40a9099134a10d621a88591ad11ae65228bc5003a083461c84270d72235c68688a10972207c6728db5809a01ea522c20d1872132c2cc85870146127c1ba8363035a01740528263148928ee212913a841b28ec2658599041a2f142c780cb0882130251dc4cb0b32161c051849f041a2f142c780cb098228ec6a5847300c601d426281b106c60dc42ca81b3003200cc01a8c67197a36d46c988ed0c4236a417c852905ba14145b44db588e6109458a4a3b80c628ea6c5c1b718cd083606584cb0b32028c2c7820d1b16421c03c4d8b841a032c26585990b1e131406584cb0b32163c13e88d9098108366728049012a028c6c58da50bbe4a04867820c8bbf132c2cc8587093e105c210842b084e35a46c98d4b0c46454c835800d0aa6488a106c095009233946c58da50bbe324c00e84cb0b32161c051849f06d60dc49408817102a452c80b9099029a23ec42c82691ad2343432a820d042a44b43238d9300121c2c3c68321092a2c0c2398d4a841b132c2cc85870146127c180820d061234c4004878d1b2644246a58db5251232f26dac4332065177e672801d0092363c9408817102a405c84c88591ad236d47ec821505fa177a6dac5ed0c7a191c6c98daf0cf610d48a38d4a9b1f10842158d690eca364a2efc815213206c40d788591ad201b42ef81789b1709cc3218fc89b0f1e8c698414d90523f6410780cf029a1fe26b8c42b0c7a17f26adc269139934d621092fa9997196420a4c9b8c16199a3fec5990b1e236425f4209835a06bc3fe81ad035e08225f9c983134607944d64b959a0a360c35a8cdc8b5f16bc1c587b296cb054c3ac8c9a96af060c67a4b559a12108c6804b538236018c614841b1859236603790608ffb1ff44b481e512f91ff60f581dd1329094e0d881ad04a51f360d681af130625ac3e681df13591f36380858f0b0e17aa3c2c5990b1e13121a5c421247d0a7e6728c931ad2)))) (q (q (ReplayFast.packedGroup 6 0x108c5ec90e10e15148e2118079008e101400e8beb17b240645f344058c76108c85a414f88d2034630783e680e301e4023800d004e34245ff8c35003a27fc03d88151fb201c4647806b19c219244714071804e342461a8bff00f200344ff93171b2e1a04023801d00f620544149099012a024c315844300e616642c7814322a201c46cf865721aa053c13380d10e061302068c6810b32163c36a86a50982136c3bc877713ca03420a7c027001a27fc023801d00f6205441491ac8127110c03c8047004e0dd41b581af21b22d3c550807b102e2054817909915ae1f0c133828d052201ac0498d0919722ffc61a8c8f05ca08e404a87ff0bda2a640a78404812701e40238b4f00f62054414909921b218ec2028093183a2f8c63a8095019e053c3fc409380f2011c03d8815213218ec2028829102e024c6118beb18fa02543ff814f019d024e188863b004e024c37c85231b722fea56bcd651a022d048328cb09543436403c800d16aa2a8421189ff93fe10846bd4aa19aca2fdc21584291abe34fc6ba8c3c93ff108c20e92e71a8d1f0e22187c325c123b660e891b198115f65aa8d011a1215f468847c388862d3c3e18b551a024b8c68447c3888649940138703133a43644ff444380f2009c1ba836b00de01a414688ed21b2110c3e18785133a1f344ffc99b053226ba221c07900de23b41b5806906ea0a34023800d004e12b454e844319c232846678be713fe335254ec431080d110e03c8047088634446cb8cc1180e353c4ffc4290125110e5a790d900f2011c5258861229601ec4ff827315ae2a44221842915c92a46684842919f9292e32186b5042629261398c22948b338467491b919a92846218892093ff30d42148c28820730c46458bfb19ba1c2c00e809504d2040a385c07f25021c2a3e1c36b00f201a41ba806f051a01b40138ccf184634245f58c7d1a0a18f400e842b25564a046888817102a452c3408655202e3f6447d910922ba33f468c916d1a2a183433386d70dea1b543e18d1c91db01e44768d091422341421589fe94232fac03c8069184601bc6678047004e284425e84ad1a21284620b842919fa2486246903291db01e4034806f11da2ccc49089ff881a2692490d2ed085612b466e8269186123b61b5807900d20dd4037828d1339235e35284db0981227e98c8cce910b0d141a8817290a70dd41b580670522088224ac03b09291e3602180448e2f2a744d242538082094a19cc89f06711c2e0c18bde8d7b072c4cb414d829a35ea342c7170ca203fa25cc27b099112563158259040910d624890ec829b2a446b24113a11e252a06ac05d24c9029e30086a6808b09446d84027814e35fc0138045089e364a022c027014e35fc02284511789011601380a71afe011421c8d68808b18ec02780451a96008c013841701aa205403d40d5809e01146a59099014901160538d7f088a009e0538d7f004e00340228d4b134a053461c806900ba01946b48bc51926108c6c980d50c46468c8bd8c0307f6319c6d48495003a1404076817f197a186c16e8112829b053467289a5008a352c0138047001a029c6bf86bd1926017c0368bc51ad2108c6c980d5234645ec601801d092a1e8c21a4495a346188c46b44498f460bd21f9c269089105364d280451a96009c1b1837100de01846b48bc50846364c8d1917b18ce36a43d18d3105ea0b6c4cf4103829a2052022c9a5004e00340228bc5085210740118d931ad21ff40368ce51926040c65e87a30f2e34c46d48187060220e2081c02700da324c00687fd19ca01a461c864f008e029c6bf81031a1a361c17dc269030e0c0490686848207189493a4045804e0174030806300be30e46b4841b008a364a056c8ed0991011664981cb19ca0dac1b881af05f634c419091c6804f0d8c0d68371008a364c24a8c03004e352c96e89a508522f1401980352306319c65e8d3105e201d60db82d712e1009e0d981b10032125460181b30362410465e8027014e35fc01b8041178a319c25c846907e601d46b484af187202540248189036e01dc0568825103101d60228d93092a300c0138075035a18ec211804f0e1630e404a928112ee27fc40b81030ffd1c2e0d981af01d2099c13d84032322339225cc04118ce0dd424a8363036606c48208263197a300c0d68371097218b46d482f905ba25c44da80a913b512e60d981b1208232f40208c67092a300c0538d7f06c606b41b88a111b520be416e81b712e112560228d93014e35fc15d8d4b25ba00c45e283ef8852269215dc03d091e43b2066c37506c606b40d980c1018a00ec12e4045808a03348e58bc4819b029c6bf804501aa352c01180cd19ca0aec6b4841d21850aee67280a71afe0dd40d8836306d60dc40d984af095a30e46d2829304e6006401d80390f2e32f46338da905f20b7456f40cd814e35fc02280d51a960dd41b1836b0b0e0dc42ca86510446033481387fd0e4200ec01c8679197a319c31093071b5103360538d7f008a03546a5820f1ad1029620e8402808b0fbc6b480a71afe12bc052864f20aa01d439081b106c606b41b881b3092a19e43108625003201143d1855f0aa60bcc09d40a580ea1c841ba836306d6024405280cd04c613b493882ba87df269403a83ff0972339402d878d178a0fbc20e8d4b23461e8c385478d814e35fc03a87210b32) (q (ReplayFast.packedGroup 6 0x2e000800300e2009c0d2800b001a011c03484351a0a1fe466e400b834a0004001800b101b12b466e804d0aaa12b425d87f998624ba4477400b834a183c1ed800100060dd41b5828f0016333c6828d11087212bc5248ae28f8710d4013400b89b24bb4005804900f617f640a914b1fb223ec8978a448017307c00581bd809a24fa0d2c07100061ff401d80390c1e00042fe81a518a2317c8dc84ad18d5069600187fd00e200e401d860f0bfa000401381ad034a205c80b902f13ca06f4256808320ca08dc0624555895a34120dec37506d606f414888d8837b0ffc065800b2372407a0d2c18900fd002e2cc858f0b0e165497f90368003000c03880010aaa00f401c803b0016069437c81bd097609bc307866d0bfb003447a88fb202e40bc8a583e900f601fc025817b0bfa36f462345fd8bfa32a2137c1af195a315c3088d4f0c6e199c47a88fb205e452c83f807f242234840bd9301190506f637c803d007600e4013826f195a315c6148611009201ec40b914b205e23ec0fb866705ba18e431b8d531aae06f46a7426f8df200ec01c8027035a1f0c8428469018a08dc3fc8817229640bc47d90652372448462486390e1209ba3fcc07b00fe01240c48c168f8706bc4509017103e23d403d807f22420124025817b0c723064620831f226517f608481f684df33046638cc3037b1a04399862721a906962aa930d00e200ec652803d19fa000401c8c5109ee33e40c4807f102e405c384879b1a29002e2aa800d0002000c005807b00fe0134025817b1b7a31e2005c0710aaa00ec01c803d0002000c051914b11f617f40d2804d001506968a588fb102e405c0138ccf19aa291462686f90d021954384912119da18e43138cf10e66181a005c611102e40bc0fb90650702452c47d88151fb206940de8d71225e1b8c115826f001517f66568ca51942183c37c863d0ccd1556000800300e2009c0d881b30ffa15542348497101a17f403d8817102a405c7ec87c3210a3354477801900d21fe2406c0710002155400187fd101a17f403d480d804e125c23488172296405c47d87c3210a06f466a45fd836206cc2bec0470031155687680708003000c0388027035a06cc000801b0046008438587fd0df2148c24b80c7046e09646508a8111b6466c25d87f88a471254656400380e201cc01380030afa155400d80230042007c2fe84cb0a4606b40d980c704b232b462486290a3e0ff22fec921004d15560398027035a06cc2aa880d018210d405f89e5046e096445085fd0a7d279623480d111c520362aa880d102e01ec03f804f009a01240258c2d19b2321c16a8315031e3492406d02f101a009c2cc81ad0b1e161c2ca81b30c52125c1fe80c70a3a08dc12c906522c2330c027863b0c1a01ec5238a3c901b132c039925a8aab009c006803d0076279440684690aaa405c0688d3f11c632b437c831093cb00ec00685990b1e161c2ca82370aaa40bc83292e322c115562aa81b3035e013c026804919b230b414480e8901b06b4062457d8afa34023e1c4690922125c682908519f91c2e0d681b30e1515f60278027035a06cc3858027035a06cc2be80c1086a02fc23484971a0a08dc12c8cfd210a329445085fd901a41922bec63b035a00ec652857d007a33f4986863b22ed15f606282370127419484d8402800701c40d881ad035e024c2be800325c635b431b86e50bfa46e430788f511f6405c8a583e900f601fc2808047009605ec643816f062a34940c6918b18b517f601381b1036634fc01e80190f86011c2fe4921a1da238e24884971a85000e01381b10366006c00180230042236c3e191e50ff2019c00c47c38b3206b42c785870b2a06cc8b087c31a7d236e0d681b31a9e1f0c66047f9835a06cc61487c3183915f60388027035a06cc2be870b80361fe2049c071004e06b40d980930c7a1c2c6808777216a1fe6011802119fa32943e1c4970ef30964063470b812618f403884431ada1c2c3bbc01b21691c2e0138435088635b40398027035a06cc6c186f90622330412c80c70a47269424b8456888718f402690bc812701c40138ccf19b233a43728311092a3282038c02700f2110c03880670126148c3858be719b248fc674470b80f201c40338093004e110c291877700ca011c31e8779003a2fac5fb8bdf0e16301c98d90d10c1a2fbc3c18c0a8ef318f403c804700f620547ec912f0ef209ac85a8d008ef318f485a8d6c8eef01e40238d0917fe33846cb801d2281148e03c800d1542148c4ff8d648a47108c291409380e212c403c807100ce110c3bb80931aca2ffc67080af803a430a049c44300e202bc3bb80270d0201e402380930c7642d42019305003a229c3148beb17f622fc37c914309ad024e2218079008e34046af86f901251dde69a8d7b0846357a385cbff17be2f9c607842311b502be01387030dae01e4038806500ce110c0238093015e007400f8b4f17fe2f7c5f38bdb084618ec8688b3717dd02be03c8047088601c403386d7004e1c0c049800d080a27fc8618ce0812735945fb8d5f003a10ac12f4071888601e40238027012601c46b28d01185a2fdc04a801d0a464a0440b8815104620a4069826d1ada009c31580790d0200341029265046e1c0c8a180ae8a4710ac6af84170852248469f407180f2011c03884230c76148c03584610c76) (ReplayFast.packedGroup 6 0x40c0008027238a000c3fe81a506ea0dac0238069051a080c24a81f28407193c30f820283e709bc0f98d43172a008c974426f835a06cc6608d4f0042191c03d8237102e031c80b92a883e706b40d986e903e608dc063846904de1ad492c885c84df328466a802125b24a0a0f9ca811942191c66a410384de000c0d2808100f2040c0f98047004e000430f8bf7003a01ec40a8fd924ca019c66c86b523ea35b2087c10f121109be00181a5010201e408181f3008e009c000861f06ea0dac32787fd00da01a48a9828d260a01ec40b840704de2f9c5ef8bd905f62fba137c37106d60c840d7826f19aa31e460f8473012a264417589e684df0b941378c8305123062203c0270f321e12172cd21184e0a262398d5a84df0dac1b8832d06020bec1908c2908e6279a081c0471abe1ff40368069020507ce2348079034a000c01380010c3e0dd41b5826f03e6193c3fe8069051a272c97682038d021bfc36a82030c0d07ce03c804701020694000802717ee242400e807b103222fc0f9426fa12e112c00041f387ca35b2040c0010102007400f81f3260a468c5ed41f3804e00040408021004607cc656844b0ff507ce24a802681db008401181ad036608249828cad09221de2040c003004e03b421a808101da0ffc01380010c3e163c34086ff0d4a1a9c2348491092e08dc12c81f3223a09bc02786470d7d09be0d981af0512019c07441f3809e07cc65640ed804e00041ff89a501da043c30f86810dfe1a94258844b212d043e30f86810dfe16642c788d681db013c03d881b2086205484c8fd9102e01e40d28003004e000430f859906ea163c1b585870b2a09bc14884070ca201ac85a85ed0c82301c81b8c9705ca025447687ff040e03b411082cf021e0bf40c3833a84df01e4033826e880f0ffc44f92ed06b509be861884e8407163c1b583710b2a1d9c3e487910e750696013826f00021e2c0d28d01004e000c1018001089633f4011919f1a3109be00181a51a02080c4d24209888e101a101c417083a108429041a58406105c0d280691846000c3fe8ccf009a000401389091a22292c139885d227208248d68bea8413105c8e28cfd084e17f46824203834a01a461180030ffa333c0268001004e10fc4848d11097a2fac38592aa834b4b74001c001001a01e401e8039000633f40d2841d084e34042aa8616834b003403c80390006314401d8ca5007a33f400d8001040634043d18cf9034a012c3b28c7c8407003403c80390006314401d8ca5007a33f400d8001009e080c0d2c1a5031a453442a400380061ddc013800104de148c2cc858f097e0d8c1b589a509c20824468c3d50f3e0f3a438c1eb03ca285a406c1df1435148e328800d00f200f420b81570a451dde013880d000109be3bb8003001a01e4013800104de003403c803d19aa336420e801b109f4874674480d801a09bc03c47778006003403c802700021ddc137880c906f192487a480d8036013403d88151fb2426435a88591ad91fe600680790e2a1244227930e8eef003403c803d082e148c2fec71509224c3a29fc4f70991148e291841d084e357a291cd3f0842350a27bc37506d64c52137c61f0d021bfc35280bb0d4d069630e928680e301c40cdc955020e25c2038c10d0212252a001c00310e20002001c0030002003420b864f00f200ec01c801b004e01c40abc71501fd01c62138c5f01061d943d1861d191634a4908884f250d000e0068079007200f462b81a5001a01e401d803d195a00e462b800100361d94641804b03361e5c6a9400180e6009c1ba81ad06d601c400084170ff62a44001842308522b6469f87c3001a006c01c803b1662315c6568d4f095e0a443088c29009209b44b781a500ee33d440b881519aa40bc41b865d23fe09940fb883d0a560bf40808157190506960bd817f2659000e0008071004e105c3fd8a911a8e109c6bd8435084e35ec20e8d650046105c1ba836b001a00e44688c631b2e12bc61a82910092000c03b8cf5102a338441b865d23fe099441e852b05fa4734647400382f605fc6de8c8e800300041378ce1000635940d286490eed0696000826f19c201340388027034a125465c4003800209bc670804d00e234240018d470046009c0d681b309ee003403481a5186a01ec65c8817102a096480b8fd9018e464c23491ba89ef000403881b1036613dc65c803b003113de038826f0002338402680031a8e008c03d8817202e06b4323928309b308dc23480c484df000403880031a8e06bc26c87fd007200ec6318cb90c3a13dc1378d2d0096323c0cc930084df000403880031a8e13643fe803b1972187401c826f18c513660018073004e06b40d98d6509b232e412c803b018e124492d44d9809e000c6a381a50072318c30e804f04df008c03d84f7102e34b480b87090f36366a0d2c0031a8e002e30e8023035a06cc03d8647102e08dc80b91c9018d000e013803d092e43b2000c07100e6009c0d681b300060004005801b004600844718523018e1fe412c853e8017000400180710016069440683ff0ffa00f49898d42834b01c4001800b034a1ff401e8039007633f46a786e504dd069603880030002002c0d28027036206cc26c90410ff2020c6c18d0519ba18440de44d999aa136402685fd00f51fe631491a48bfb33f497685fc834b009c471800d21d9))) (q (ReplayFast.packedGroup 6 0x10ea1f5c4db07d51db601d91e28a430e5429047338b22126238bc69124151c2e20684c28437181c37d821b06451c261b782628df71dac3b986068d9f1b0436286068a370b0428d46c7872a3f2a361c393055607ec116825c8d7f1b0c36386068d770e9c8d946af88a6465a06ac41f01a9191e31e8c9a8c8306b496a4627883e49ea30dc4252175185e20d91788bfb003c35744078e96101a2fac3a721c517be2df8ff2823718dc08d45ed8c1a40c2076c61b01d9029602780a488d70e1423545df803e48422ccc3951fa906ae026924a81df06ac0774587830245f21f6c3a507d90c3e2e5830e84f3175c13c426f8b6609ba0a6c06302990d6e02d835a8afb01b46de45558b4e446a29fc02d0e11148e1c491848a4316e474144f78082208226cc06d23f512f602c9150892f0ebc7f7426d8dbe1904136867d0d75124e0d6889685f7176417d448780864932223c06f23fd10fe1d792c888773f2c0e28099023d10d609881c6880f0b04099915487db171473143cd8b9a0edc3e4430f88be137426242fb8772039c0ec42eb8ee20c920b6c16d23b90b962ed83bd0f910aee36480c885130e4c76282f284f31b443b687c484df117c26e849e83eb07d4262420d8082207483d42098d9e181a101c4df123907d687c8069097d07ce1dd86cb200d075624384930b3506960108611196d055e026912e829b10f48e5411b8c164802087c5b708be43da07fc1db03c625f2063c06d0cf6031a076c2dd03ed035602d8278819f01b4063c54310e9021626d911c80af0c042fa400b891a1a92001c06502f10006005800101da0832000c00b0002009c0d68085175a000c20b8439087e10cc5de8bc1176a1be430780570ffa006c01c803b173a2e940638bcd0c4e033c47a91b90cce2f2431c868121aa1ccc5e840cfa02e40bc84284d90289015e2198bb5087e2f043078bad08722ef437c8417175218f485d9121173223cc7ec84bb00d22ea431e8417175a06c40d78bc9127e09ac02b821108122e8417e8178800726940008085004e1fec5d6800b035a000c5e08ad9092210d4062801b007608dc25684af174a41945e48b9910a21b9413683cc8007021430f864f019e000c33c40cf810a003401c803b20ba2f445d28b9d0eca2e841b183710f462ec441f82f101030c1416b89d4801700040138081019e002c04287fb0e2d002e0678081004e002c06a80790ff626941878d5f0836350a06ac0d5001703b406780810016009c08d843500f2053407f8d0119fa106c97740ff80be01840878cd917ee321c31e80fe829b01745a989a4821f017c030863b134a106c0ea8cd501fe320a067c00b0002009c6848bc11aca03b4067843500f22ffc030805d00be338461a8c8f0c9203fe04a81cb1d99033e00580011782020401385990b1e42ac03c87fb029a2692040c08108a2033c076c00d006201e2067c5990b1e42ac96e409380b620da040c0810016000401381ad035e02145d68bb91782024c22b8bbd0c5200f424b86f907fa15a455240938c7600040428417088a024c5da40c78e120b7494840938c1e009c24881ad086a031401d8237174a40ec0a24081882e002c00080270102024c0428bad17722f045d4805b018e0aec3818bb5244a2f22063c0010126002c042802708ae18a401e84970ace0ff2049c4510126009c03c805d0f9a1e12049c093004d0206013808100c201e4049c0310005020636b84170016000401381ad010a2ee45e0863b01020aec2488003176a031401d9121046e2e9447a902f028902065e08bb90c76105c01381b1035a06cc22b8629007a125c00c83fd018e011c28f823704b22e745d2802b0125002e01385990b1e002c22780810dfe12fa040c001001611545d68085004e12543d1845517622e942278bbd06c60dc43ce879717aa0bcc5e686fb05b22bea005c0270c3e02045b68081004e187c1f68081004e00041ba858f06d60dc42ca828f01da043c00680470016017402f92ed01fe19343d1904506461534067400b8002009c0d681b3010a2f245d487fb0d6a2ed4005885b092240bc063823704b22e940a2c02f0c3a07d2087c001004e03b403c87fb25ba00c43fc800a81db16642c78bad0a7e16642c7805d0991033e0d78a9b15d62b9c5b28ae08103009c37f85990b1e2d22005cbb9177a2f245da8ba9083249fa001c1ad036602fc35180c08003009c001800b019e00040408b430b32163c96e80670991020601380010016105c30f882b019e4c7401380030016033c08781a5000208240768081083a336467a818f0bdd020697084f700ca0202087cd6d083a10846a792e71b05033e00181b10366177c01380030ffa00041ba836b051a080c06741038e2a1a92067c5990b1e13140058417004e00043278156810333546a78b571905002e000800b010210ec4d24081804e0004001800b01da02040d287c300f2011c03d88151fb2033c0338cd90d6a12c46b640cf8b1e02042c385990b2a009c00080030016082469f87c317ee06940768079008e01ec40b902f1146458440d9043102a20a47ec861f185a043c04a8d6d149609b466c80cf0ca2081c0358853059e321c17e83450ffe34940a2833a801716642c781f3097e07cc04080270002040c24a8cb10006187c34086ff04de06c40d9857d001509be8788d3e83e7000c0d981b10032) (q (ReplayFast.packedGroup 6 0x25da69ac9a3144707ac4b5487187263bea406c871101a21c451181e914c921c60f68870901b078c4064d318c520fd2696c0cd00f134a603180350115349601a8a249a43064423f4d1d825204644ff4d19899a269a68ad2d312ea07a44ac4709872600f4020870886df18dc333436186de0d8417c4d11882a180c27f4d0d9ce211dc79b4d0980ca019c5d44d059f0607ac0f289689a03273414b89bc95472a8c4d14cfd906e0dea494cf471c263c844948f2e99f324c48bf4cf5934633c60f28982846b0e540d68605046a1e62676cced03c607b44c64ced929a07944ac4ce986662682551caa3133914c62df85308ef3004c3bc4aa3852e266a09fc015001a04fa2e3c5c702a6073253bc7d10be928c653b8aa303b628c2124c249194933962fa8ce1a0021c5a66ed0010f6532a615f8ca8960f447c50081be95a316e40e240f781ee0dea44bcad1112d1ce65838af9065e2c3a18ec0b7024606fa18cc3bd16924acc0ba40f7863a03da124c2e507222f041de85db08fe0c645d08f05019206b43d380f706f6027412481bf2566064a166c017002a03a207bc0f70e720b3266ccc631f85335611581ee8b530e0c2d48dac999f15c44d241c18b76048c0e04cc786fe0cbc2aa839d912a0e7259bc5d9166d202e115880a91b7175446d42a586ce0a9221ac5b9072e02dc21a4cc3875e20223e0c3a50f811dd63ba817098cf0eac63341c181720702660c37f0f6532f601e8f4499733c643da415d93fe057400c4cb18cb2427a656c1091fe932a61158381100532961c89256994311448f847b5870a1ed216fc33105bd326e00780170279325e2ec85bb0926117c7fb8a90923b12c448e4c938c561a92185c3310615323e1d08e0485930b241914c8b8afe469a643c43d011113f627e873a99070e943e08759029643ca63ec7870f261cea060c017018131e63a185a7021241323e0c5c50f8131d61c2871698d72f3434c4c6786920f42085c14b0215318e064827f1e0922463278606850b1f9c3e4409d850a0272405c3a10d6e1714448410b874a1d6487983ec82030404085880a98bf18941034c5b82d248b262bc10d252d2006021880098a30ab41d683d0989b0eb415483d0989300fc83c4c418822197a5a7cc31169e030a61ec61103ed30e60068138986b0bd401f82f29863004c00680c2985b00c48cb4c29872a307a613cf450f26302a611cc19006a0bc260fc125054a48525eacbd505252b460a5814715a130762e990448ee70e543b98133054930661788bfb04091a9e31586a68f831d643e0421b85821d243a3821a84671eac1194c179816443a607c16902ca00623ccc7a90f31302e01c803b05ed095e2c184670ff1027604e8256921316ec1ca8908980f13ec2cd4a918bb22a42410c521072a06b42dd9233092617f441086c6980713fc3ae4bff8b8a1d641f684f102964452152cbfb054a0bc25fdc2f10c5e0bd254cc5d915312fde1ca812f05ee00ec0df457980da05d223cc8b5118611e42bc850684870e2412291190f6907c6179837b03e208a412145ab8b561a443da4bef8f9e0aea0b7c06502dd2fae09082f48d970ec43654be78fce491a13ac3a70d6e09d25f1c3af1fa516de2db849897bf1d243a386ce97b717647cc47eb8bb23f7a365c7eb0d952f660d1855f02f12f5680a84c882bb05748a74bcd90fa23da5e4c24f05e12f161fe82b3007a096a5a0c39303f22d025e0c3af07a52ef632b86d4977302cc0504bb580d6453a5d8c9ff229d102e20584c28ed313e43b48747109d1a1e34e86870c0d2eb620d8e3c97530b041904ba58bb22e8623f80651fa52e761c9812f016e06fa5ccc08711fe00cc0df4b958afe160c2644b6d8812174425f4b67806202223e5c5d704f208243e549e58bb211fc4f28fd296af0e4c0fc812f05e12d56160877106452d4e1d883d2969f00440ba422580c208925a4c77105c92d0e2e285f4953708b454d46c38d421b0a54dc3b915352d0605b825a966f050c23f47738b721dca3abc7530eae239c8b54b3380d6455a05ec0bd0b762472598c7e30d9529661608a491fd61ea452c4ae582ea2b6616180f105e12b5e16182f295430dfc3d84a9b8d9a408254cc36705862a464ff8fd294b30b047f583b30f56086a4f2c15b13fd24f61b482628d971b244f241f58bae1b240fa4115833211fa088c3dd08f5001608a8005022107ce155822d07761b2c0f987fd0cb624f217dc16105f5162e2bf858a94971eac118837a94930e4c0fd874905e529160e980d982ba036251ec1f10e7a0bda512c05d0115285e0fd874905ed27fe071910c93cb175c3e540df81ca037a4e5c1b105863fa242ac0e110a924860fc812905ed242609791da91df176c7ef48ed823a04bc00c48e38a0a40aa46dd2d108fd235e01c8b669147195c44fc06b0445225e52c8153144921d61b7836105e5215606d801890a711fc7fb8174909f0b1439d4339867214fa41fc2f305ea00fc102468788ca1a1a41bc2c3003120ae0ba806d08ad20a63a487a49043047400c44ef89de14d23fec28f0ffa0a423fccfcb0ff2071240dc03b2535206601d910e8fff052c29a47fd80ce08923fcc03901851f360e28fcb00723d123e1c7e305751e66162837a8e131c2417c478580d640923bcc01702e908d604e82348eef176c1de90448ee704cc0e3443b8b72) (ReplayFast.packedGroup 6 0x5b632e8606825b04843f88cec8243000c096839302421c0438686cd0d8a1b0438781f904da1e843c987870ad6154c144816d03f61624438426d83f2048409680030bba1e84387870117be0a2416281fb04da1b3c3b4857283f3159c090870f0e1a1c1c380812d0bb2000c3d087930f0e15c40fc911d152107e614481f903f60e4c20682c50d9e0b8c27e8139003208bc0598260858b0e4c14482f503f635d2136c195229d048609685d9000617747cc87930f3a1e843c381210e361c8c26284c30b22119c427826d058a102c2a98c411a8d102e38485730d0e1dca162c4c3081610cc3438230824304b41c987930f42176400185dd15360b1409087190d42131426184670ee609b40b6857284db17644908a448243000c2ec812d058a2a6c1c987930f421e1c3ce8f99051207ec136856b0aa605b426485911a8e213c0908231176a197a0b6cd0d188205b417a83670586360a136c0030bb23e6409682c50f261e84144903303f61e7439484cb15361e1c3f187cf0dae17742d085bd099211642c8884f046218d44d28503120a2ccc4d885c10bc2238445989031c6638d42168dcf0c1609b4526d0390cc9240e307841b0cca39047218dd111e619f448192628a07140c21184291ef639ec5268f348a072ea44d885c10bc223742818e7d149a3e42281c41d1ac63e9441885031351241670a8e5b1cb2395c6e98e551c7e1cbc309867d04da23a44824ba99e72107479e45bd872617647cc81af094a1dcc2b98c1f0b7a355c8a7819505e90b163ce84e308161314394869d0b220b1463e4919a2e202923b9c769082208c2343c7490d0d1c2638483f68d0f07ec31942318c0e08c4343459d9346101e0f6894e82db0b041da8c5b175104b62ec800302da04b420387010e1a1b3438787f10e961e842ce911d1232162438f81330a3e2faa2cec5530bb2488c03681d2880f04b40b685d900063e643f8874b0f42101c2648d47026634d2203c7a102da154c2b587f1000634d41ca8773080e16741b38d838af207426a3c5910b061c7a620c12100da453a599ce0f0836384238fcd470a5119de2fd8414825b159c0b64121825a0484781914e84cb40741584257832a41e20b6c16d0fe234d20b6c67709c61e8426f871f0e1a176400185dd0f0e1e4c60f8573203a05b412b82651666087a60fc59906ce3f4a12bc3950bb231048a78257107a132233bc7f11a6a19dc3d085d9000617741ca87931fa6453c5fb8367183e15cc968854308ce130233bc7f10cee34d2415c36706ba0bca33bc6770f42176400183950f2615c42ae8fd3229e2fdc1b383b518320bcc08e8487105535d616286ce9a1b09940b68446984f013473c42e1802e004406140038fe2000a073c0f50271000e69a800305c2309c5ef8cf501ba038c0734a9188ae1e4c159828885c3309c001870f0d821b1438083510f121e5468a8ced07260b841b4825d03f60b9c363858110e3213c30342e1973a06b41708871023a2a42613c7f11a1a309c6a7cd05246633b2613cd05184e33b2686c7f10f4203740718d0d1b1634d2686c7f11a6a1fc43d08c271ae9305e2c68597097d2fae5518d0c96ef0e34872413587262ddc17982f7026a2a625bbc39301c603740fc89ff106e2faa001c0030a421fc42b58d148b3b00441618121183103fe2ee80fe81cf2e746a940038fe216741a880e70abe1e4c68281250b32068c16082c30005039e2ce80e701ba038c1a883930f26248441b87919a3a0bd22cec7f119da038c06e87a10fe2039c68a8b9d1b0d0b861c982e105ce1b1c0df8585240d12764768fca87fb167c2ce8b7681cf0ff46c183510f221c6c39180e708be353c6c7855f0f260bdc60b8129093a080c1fd89490bf64aba6c7c3950b764b0c95c40e78fe2360c3c880e71b251e466c187f10f22137c6c74d93984e34126c7cd35184f0d4461392148f23360c3f88791246634d23c8cd8306a21fc41fe87911b1e1e4c60592151a0924a668c89289b1f03a41a885d901c634742af8793082a0bdc7e38d6d8c561ab23c8c3fd1b060d446af87f10e521e4460592151a1a35b45514d4f850e353c40c849c81cf039c1584d8b9212361e3c98d529b071fc43d08ced1aeb037407187931ae935fe0c78a2c9aeb35d468a4d7b809e185a605cc0b1e8935d65fb8d529a1b031469f8d75099a34347a14d7592f207ac4f94d199a3226926b4d17f1309357e81983f520e618b417b4d4b8c4218941794bc58b8215d246bcd5f07ed21fe31183fa861b0e9443f830c90eb270c4e9829713f50ff62718d4b12921fc433b85710f421e4c22b83fd072621d438d82ab0e122f1422f849f097e093c2ec82f7059a235a5e2c2b305e60b0c4ff8cec8e13010c384487587261ca493e8629178a0acc43a43fd9a96138c33b84570f261e842b887f1090e0bdc02083fd1ad20ac21fec7290c520ff422f84bf0bb233b207fc0ff129a07a44b440ff81fe077c4a54d719332078c4b34d6d81ce34126b4c0e719d935964a781e31305357e1ca812f007a06fa6a5c5710fe2352a6abc2c31aad352e6a58d149ab717fc99a4d5786e60b147f34d4b8ae201a46a587f10f421e4c6a980dd19d9354e1ca883711da0bd26a7c5bb0931352e3d0879317ed351e81982f69a871a5c115824290cb18ac43240e98bf6408a007c00f001a03a269fc9f103d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf3a393c5fb082a1504444862b06ca16147e5812d17a62e8c42e836d06e61c9c5d9832524051c9e1738201049e1e8439346bd8d7a2e8a047c85d082e023c6948bc290bb1894448408f884e008c1ed84171afa3a0c3cd8d9d0c32217445d808e95c309ac570408f99221e3c6d0901519c60c241bb858d06da12b42578d99052630dc0ec808e91771e3c1b68373065612bc2568d9902da18ac6ca867d0f1e368431f8c3711b2099c648879b1b3a1cbc45d888c90bb1e3c6d0879b1b3a1cbc30c806d107a150c8e792230c6a12bc6718d99186e0134139901305fa085c42d885d11d244e433e8d95092a46b46005013833216341b68fd302e53a0e039841706ee0db41b98d2f122a3a0c036883d0a863684911865d081612bc6cc8ce3052630dc181827315c12456697836d06e6324402581872022338c1908da51b4224548d54da58f521e9c32c8da4a02340549788446a01323dc43983c1054d36a602581871b51401e2578c3aa003243429f4ffb8dda199c47a88fb202e452c7d28c590bbe3212471cd2f1a4634e462a86ed11c53fae6ce8d491b4231943978b549fd303c400c858d06da150c0ca910701ba3f4a7d2c02324a105b63d587a902d90a2e69980090cda23ec8a5828b1faa32522a5cd231a92350431c8d590cda23ec8a5828b190a152c7d24fe7805203427eac5451f493f2634688e8885b0a1c28f842c80171eac687800b1a0d3f1e37c86e31a253e963d487a70cb60c7c3bd4f91807e4a527c1cc7d0caa33ac372858d0c6216143d5859706f232c4679842b0f3610cc67790330bda11a47bdd25911ed3d1e20d853e9e7b1eac36b86f90dde2efc0058bc69e7331f4686860d1e3e345c215922e9e6f183c21490469a1b3cdc21586670df2343279bcd071ac219548df8d849e6b10a46a24f2f9a0e44dc35a8d851ac23c8625d8c329df7010c1bb83651df53c7e305860d1b5636245088d729e3b24341384a478cce291c6da4f1998fa197c5088da69df7429497382609d9b2f0c6a48ce31ace307c01190c284b308dc63e804d1a1619546cc8ecd180209646ca86df15013b3663e86551b3208dc0268d0b06ee0d940518261150228443748d7c9d8b06346324e83882e19ec60f48918f561ea44484e7d8076093c7a24daf8846013c513471d8e3a36ba73dc0f1032a05d2738c18d1b51398e3d5859706f216342c28d591962350272cc01d003e2f7272bc7ad1af1390e8ad91aa9c7b31f436b8daf0862336c6b5804d0c161b646b786531aee24b420b82870a3e147462e88eb1ae510c663e86310f56165c1bc858d0b0a32c432a84311b761b64004443198fa19542188da719d6182c026892d082e0a1c6c1851d18da23ac6db443187b61b643718dcf1b0210c41438d830a3a31a44758daa9c2710b41434dd3803a182c9814dd188ee0f9a6e7ccdf19ae336c5088ce69b7b01344964daf8f5636ba6b1c65518fa358a6dcc7ab0dae1b645e38daf84a21a9a6d6c4ad179536a6214915e80af01343d587a90f4e31f430386091b5236b46d28057193936b63d487a71b5936a63d487a71b5236b66d28da09b531ea43d384291ab236962a0877a9b3f108c2148d409827182c6094d9b9aba10745eb4d9797a635dc20e8d589b270c0c1848c809b1f2eac66d841d19ad362e1808c9c9b0f35dc20d8d589b0718c427b4d759a0a26544fb81dd12f9358e2568d449aaf355c20f84251a81355e6b0841b1a89351e2208543032e3a4a686c6e31a0619546894c7d8f561ea43188606953b19b483386f91b4e2a746c24c418f561ea462086070c6a195491b90671aa1316e6d391b91a993106315862f188218f46738cef0dde437a620c917246236aa61cc63b0c7a336a60fcd671a9210745e14beb8c1e18346aa41459fb605125f3c05304d22d425efc5e705012ed63f8834f18a12ea6349869714112e56307841b222d2d6e1c881be96ab0b6c19c4b518c7a42fa599c3b908fe3fec7e94ad3871e0abc1ea4ad1877a2f9a142c3b105092a6e2e783af08fd2a4622f903c948b11448e5489f8076093c10285fb113d27f602f803323ed24a63748a80920b0dc41b58320920714145ad48e5849e121a40dc24f1035238632490da91b711dc014901111c921c60bd8090909f0f7428448378cf6111c19047b187222b423b9cbc107ae0e3c15a470796de1d0c5c746cd9406133450446c1944a1322350c4d313f91a1e00a8c388bfb0e3441583d287930ebc46d410b857e042a14ec29d0791171e2ec8fdf12e516f680e8d04875315543a19166839b0ea40e64591868a2d522c4c1ad0bf90e8e1d185c689fb0e445e040ed805603b2165c2cb09f9140e1ba80010d120d8c13044c38b4e3c7a22cc06524e5102e036922c858b0e54476883705f10b0e1d28b5084db0bcc45b82f084430e243d8417986ba0c92096c57123f904862e085c30b7e2b4a001c7f108161fc4001812d0e1e1c8c09082c2825b04b40bc870d0e0205ec1368395024a1fc43c987a10f0e15c417a82c124661b3436282cf058a2a8c1108928885b147417a42e38b82170c4cc417982421fc40bc8cec8587322c17141798abe1e843c987f10242000c0bc82c10b3234120bccd051fca04942cc8b9503460b0c0368178881b45fc4dc440b824233b2171cfe51a090a262c68597098909b609087f11a0907e6009800d017d) (ReplayFast.packedGroup 6 0x363c14784c903fd045605680b1011e0a343ce8d9b06da0d9422483d5082e189418d878b1b2e161410b81151f9a3f9458341158b1a0db43d38d75022a13245e58baf12162eca264c7a7083a354467f890b1a450c6e325831a88930a342cb85850e3a206c25041ff97962ebc37381fe851b165c2c2849b092a126209ac36506e61d2c22440b1826a02b40478417183e2f0c6b38487100240cc1438421046e0b3c23485011afa429428f8c0118ca3964002c1b7031202c40028833104d04d6056808f082e0a0c143856b011e02b4141841720660a1c2b181348507367c5dd841b176d04d604780ad02aa165c1b2836d0b0a085c1418fcd079204d41e983d504a2093c250834f100104d62c6836d1fa6105c14684c910020a1c1a7874b026913262cb836506da161425087a107e71c741e7428d86ca0db412788ba8507085c04780ad02aa165c2c6836d0b0a121c141828d094220647e983c981fe28c2146c7ab06ca0db438e86a70e320f52141c217082e0d942c28fcb038a124c05a8b07026615cc1e48d651359085e1b2858d06da161410b8fcb1f9a071424980b5160e047400c8ba119da258c4fb81e11329085e68a896313ee079c4be4155a15e2efc2118d60815b023c20b8613015a0244030805f042e3222056c0ad100200d462f836d0c2601742c6805f03b2018420b815501220a341418c84851b0db41bb828d0836342c61b8ce304d206842924155815a200401a8c5f040e18ac100836d0c2601742c6805f03b201842cb8585049e12840aa841b1b2a30dc64887271801055620b836d06e6335c642918302aa348a056c61300ba16340478597015a130215cc88d206502b620b80ad01210a0e1b68377051a335c61583f319fd02b6056861300be023c6448061042f336c1b6837302aa06846934155865a0c0419089a0815b184c0bd82cf00be0184056841b042e0cb415c828306ca0dcc0aa8c8485730d941b98cd702ab06740aa421786ca0dcc0d0819d1a4605568b282f4815b184c02e805f00c2011c0478a11015a30dc6718c910572099c0aa83511a5d05563248301042e217c89381cb02aa067463242b99922338c1b6858d0f561e9c1b9859309921c4436a82b90ca60d341958da10a9a34bc297830313d513262c68597099102b6309805d011e105c2cb858d0c4a02b2508c61300ba163402f808f0b2e2844549864b09912a4e1b6858d03b230dc8468c908a4b3244671836d06e614946974a1186da0ddc309805d00c20a343d587a90c0e18940fd8d0b1ffa2a8a309c035082e022a0accd671a9210646be408f882e023c69481588bf30ddc1b28201040e18ac13041ff84d62ba2047c08f10ba105c0ff8d4920660a1c12c878d111a36542fc86130a3a367212cc85d0c6205b46718259090d22362cb85850f1a239424f45f983fe21740478d490c62105c63e86551b3228446ca867d0b1a16143d5859706f232c46d082870a0218d440082cf0a3a3674397874511ce244a0ffc08f082e10ac0ff800b90ba0ffc3d5859706f20d942c6858506e617e42438631100231f48198287046e05b465882cf0c6a19542348501111a002c6c28dbb1e32360c28e82f51b6e1cbc3a290eb11ea19943e3c6eb0f4236fa005cc7d0c6a18c40b683ff0f8e199460986d70dca1b84005878d1c7a36cc3d08d328f8f01348198469090e08dc47a88f30f8e3f640d58a930d3319f436c869895270ffc5498d810f1a3cba549ca11200d22366e78ceb0cfa1b646358c128bf335142fc8d551526335c80a844705fa12b429585411aa2356431b888d0e5e49a2549c63d095a354444688f31fb206ac2578c2a911b199460986e50d7b353438e8cfe8bf30ffc3d587a90c5e1e6c0b686071cc6348c66b84ad0c6a390c6a886e10f2635720ffc08f07fe105c3d5859706f20d942c6836d0b0a0dcc304860b02da32c46e781ff1a8a2fac7318d4d0f361e4c38e83231a4635741e88cff06060f0c57f41ff90020a1c3a58f1e82b3023c42e841717862edc400828702b218343a58bce82b3023c5db863118fa19545e5858d0b0a1eac2cb837919622f4c31a8417050e21745e181ff177e28440ac8bc710fa19f4446872f0a3a2f3a0ffc417050e140463e863510020b3c371851d179e1cbc3a290eb25bd056663e8655179640cc2348487046e18c442e8bc306ee0d94508815904c22f1c6dc91d2811f1ea43d581ff0c0e195431a816d011e1094214860f082e34a45df8bab179612bc5cd827300a617e45d786e522b644da2fccdb90e3a2f1c33e921886132f2c5d5837706da0a3c5708bae83ff023c2128429082e0db41b9862f02022efc6c4803500c602348a491f10342323463090111a56161c66f41018c5e18ac307836d06e612bc080804700da01bc0318ba317562f1c5e78b9b0c7a12b45e5867d04e607fc5e9878f064236920ffc72f061217e47888216820317ec257862f0c56183c1ed859706ca16142c98415095a1af401a803f007607fc5e38bcf17362f2c5cf8529038e2e5c25088890a8218dc33e850508ee02545d18bd315262da4028872f020217e235ec5fb095a12bc31583db0b2e16341b685851a522f1c5cd8bcb11121b645d181d90d7a2e5c250872788ee431a35ec5fb095e34a45cd888917460db42c681d9095a0d9435e84df09ca072c39380c51aea093c56988bb8f42)) (q (ReplayFast.packedGroup 6 0x19c04785250cd634dc2508cea8cd712c430cc0590c2d149666b8d230943016c496420b8e9e0d942c6836d0b0a1e9c1b98b2f165628cc59481e90eb229e45848fcb038a0c8c192803f113e01ac59991068127019c10b80930a4a35246cc86191b2a082c68583f319c61284339866b19c61d3c1b683731a5e0c8c1818b088ce711445e180230c2a023c34887ad07ce367444c879b1fb246ac69744a19b2a19cc04785970b0a1e9c3e886930d222d1c5c0824f094119ce047836506da1e9c5c387d50f5a2dd46ce879b07a5082e10b8d490c3236543d587a90416338c86a87ad0c5e3672105c6f1042e0ffc047820b163a1144766466b8f361eb46ce4619811e1eac24a862b0e3a1a943538c0108d208dc014861907ce2274296882519c62cfc13b8c368c33342c047836506da1e9c30c8d9d20b21e6c6328d2f07a20f0c4918c91039a2f0c0c692c10c2715c4585452d80b61254600808f1132228484c881f097a19ac64881cd1785149604980670c8a023c3d585251aa2183c2968da7092a18ac38e86a51812344c23480290dee444a296c60f0c8a023c375866311e6426425e8c99039a02945e545258c8a023c258867f114a22ac80b88fb0a5a149437b86630c16184a292c4b10cfe22ac47d8645011e088c13885248a5b023c3d584950c561c74352852d08d21bdc5f68fe719fd016602780590ce519fe04784bd21a6013c339c0551736073460d46139876353402a860f22e514b604787ab0f4e125431586a52052136c5c387d31709149604787ab0446149467f8c2500aa434c45288ab202e23ec33186eb1a1e125431586a517da11a47f34525811e1c741f98c2119ce0154375917287e71eac3d3827d17790f1e5e3871d175d088e307860b0d79073601a84512291024e0338645042e023c6d18dbf1aba183c0e68db30126347c377866311e6426425890d300aa3112049c1cd1b66023c3d587a7044617ec36a826704fa024c67b42238c1e023c111876d182a11dc83680d08447006c0148205049e30520e6c60f011e1eac24a862b0d4a1a9c60a8469046e00a41f3889d104a2cfc2588c4480cf019c0e682230dca1b643708d1f0e3a36ca111c217044617ec03381cd0c8a1d3c04785850f4e164c1e38beb0f4a198c47a901705a214a41f987b9170e2e3c2b8856d14ba2e443f08b7f069e2dbc383810918dd0fce6e18d5d1e8e31ca168c03f05a10f1e1ff8217044617ec03381cd0e9e1ac432f8645011e1eac82c879b078e3574639860f005a198c47a88f3202e42641f384bd08d2327c352806b1b6611dc60a8a451af62f5a1e3c08f06ca0db43d387b9170e15b45c887e107a62dfa0e6c7cf00ce1d3c358821707fe088c32f86450996023c2cb858d06da16143d385e90f261fdc3d08beb07e60f1c20b866311e6426425e891b0a4a2e145c385a10f76178446e8847039a2b245f1847f04f613b444f84a08a4b19145f5866311e6132c2ae86450f4e2cbc5958b290f7616842f0852d0ea22374473867d0cfe2e4c418441786ca0db41e743c797d61b6430940678e9e1ac410b83ff0446197c2fd808f0f56352420b87930f42367469786191fd600fc1028525092a1c743528c011a1611a4014931707ce30dc4508067103e0f1c5e1866f809e01ea292c7a10f4e17a43fb836506da0f3c6ca87a11a5e352404785970b0a149412789a517863004250818f0ae211dc4ae43f386ca0db41f944178f4e368c3dc84171b2a1c7468586e71429105e3dc86db082d088e3d587a90446181a1e3c451033a0232111c74f042e023c304862b0c5e0f1c30986d90db635246d187a11a5e3fac01f85251786008c111866f1149088e3228f15044519be80b869107cd184e10b808f1b2a35346d586e50dc21cbc6878db30f4234cc5aa8c69089e36e4292c45109930674048444f8046063c65b43c7842e18bc31586090c8a023c1b28585078e36546a68dab0cc623d4479901721323d1c25e891b18d2325461d803f032a03c403280190132301401483e90a02071483c444991d223d21e3c08f078e157458e43c78cfa18bc30486450e9e085c04783c71b3a1cbc20b87b91b461e846978feb007e088c47488a484471d3c1b68373097a246c6488c3700ca0654078910702ea21541118322882f1e9c59743c78cfa19143d3866311e64264473872f078e1d4459743c797064c442288bce842f113c05841ff8f72002209acb1f163a1adc57141158cde181a058c08f134902b63398606811f105c05680b10c4a0454819808f026a1e746cd81ff02062f1c3d68797179d040e3d5810283ff02b420b81152066023c05881350f3a366c31287ab083a07fc6aa83c70d4a085a1e3c715042f1eb46a641ff8f2e02c209ac135084210746a24135977e10645db408f815a105c08a9033011e02c43128bbb1a82109c6b0879d1af204d43288797241e35cc3d68d6a826b02b420b81152066023c05886250f16365c5dd8d41084e358418d8d6f0f3a35e43dc87a71b1e04d438e87211ad61b6c59741359ade0ddc1b687a7051e475c6814115816204544008417050e468c09a411581621894056808f082e0d941b6828d0f16365c224831b022a35bc68188d10f4e07fc3ce8d7883ff1ee41e389fa822b105c0588625051a0c6c22480ad011e1e2c6cb837706ca0db408a84e90bd220b43d183d51b36) (q (ReplayFast.packedGroup 6 0x30320e6c567162905de1278176814b029402c828d011e07342968bbf009e008c3358d7d22062e52335d0591b1219ac3348d808cd718943d581150d4919a63d6879d1b21191602c828d07fe023c3b6824f0c4a115c58a869715b514b60e6852d014918661008177024a0312296c059007e06742964617879e0f045868697054d14b62c6836d010e017402f8c331fa6423464645258052374228ccd9108a30f441e1c3c302c615b458541158f561ea408a41cd814a016414683ff0f560734238847308a2189428586a50dfe305a285c625011e1eac3d48c050eda343c30386510c96339c25ed27f1b4d1286325860688a302c402c83ff08ae06742398471007e16341b68087008e017402f81d908a2125461d908d1929114630b8c00839b029402c828d011e2c5401f83ff0f561ea422881cd08ad11462cb858d2156497a227c3ff182d085e69c87ab0f520db41b986250c0e1944326832319de37041818b02839b189405640a580b20a346308217039a0294590808f162a1e9c3cd8c6f0e862bcc3d0856d069e058c63941cd80b2318414685850b261404294862f0f2e0734632421788e211cc634849517b907363d5863b039a2f7451d86d70dda1a9463441cd8c1e023c24a876d18d2314c2389229122d029602c828d18c2029462a836506da07343c9879718e6319437a862717ba12543b68c5307a21cb41e18b10839b016463083ff011e1eac3d4836506e631bc17a8067040e00d401d8607173e115c5ee834b0c9631b2052c3650b0a0dcc2c9862b0c5e2fec6348c6f0a5211c4590874315e5016605281cd0c1a18ec047866911e6426402c804f21a50166058856d00b21144227836506da1e9c5eb83d302c72cb40b14059816211440e680590f0e35646bd8bd2839b02942278059042e36843c38da3011e26942b681cd0e3a1eb46ca43f38e220fca052c059042e02946ce87811b41029602c80a50c1e2fac3c08d58814b023c25088f311f642648a584bd1aaa02949778bce814b18ec05244bd889e0164047862f097a3564271d0990f561ea4303865b10b2335a25ed059011e1e0469d8c71097a4bbc5e944a18c76128225ec04f1ce112860478668889f01643cd844f0f1e3702227c79b00b2085c047878f1b42356431d8beb0db62f4c3d08dc50942198c47a90171e8e411c6388501033e3e4422744a18dd61bdc004871d1a35113e6ac86db17a6008c3cd82171b422fac64e81830db632dc5e943e38dd61e846e24067962e1d0c57840598162016403386d70c8a085c047879b08a2138c2278bc3179e183c33188f511e6405c84c8f47097a2e7c5d182d1033e3e4428083e2889f019c02c80b109c613ac3228217011e008c28582d105ce067c50086090c56128422788f511e6405c84c9047097a14047c88c951ba62f84127851918fd12861738a01033e1e6c322874f07fe023c2c6836d0b26367439784a10a9a324425e852f115223543d0876308fe2b4c67688968a17019c02c84e30f36191410b808f0a163674632872f0a7e226484c84bd2622324429581990f420ce46d182cf0f5a3654315852d040e338c008800d062a05d2285c04f0c8a023c3078a27089d138e3cd8d550f4e1e846ae87ad1a9a1c0c6a887b9136112860cc85671f21113e36b808f0cc50f8e307808f0bf618ac42183e3179e36ac6779047121a191a1f1c60f0e5e198c47a90171e6e0f8c7e48bc680b3019c2718058839b342c697836506da1e9c6d183d10786058e3398b1280b3085c02c8067089e342c697808f06ca0db40b1870d1b460f441e18b0a82c7016410b80670c321bc40e68bc3089e023c6cc84a10e32365430a866b0f7619f42f487cf0de234bc32284cb09c6142c9888163114a2c043a988e88a1719143a8888f115602920b1cb1b0b42178446f88c30cfa18543229311163222940b1901711d2149451690470e62063428546f19a5e1d3c1ff858d06da0dcc2c98c910a9a0c9435ec52f060a2c12335c7a7136112866858d2f06ca0db43d38da307a2242a227cd2f0e9e023c3d387230e22368c6cc87b9163e15c43d28451146a41647628bc280b3186403386d70c8a023c89088f3213212f402c8c81039a02945d94059811e1e9c02c84e3163d016604786450dae44844799099097a183c25086db11f6452c47a901700b21ee4335844f17ad19ae32286d7011e448447a901711f6452c4799099097a183c25080590db61c6433586bc8db7023c97746bd811e448447a860f178e14943c98bce8cd7191436b891922410166307866b00b21c3464c81cd089e2f2a02cc08f1b7e327c67b81cd04ee2f5c02c867f804601ea335c08f06ca0db43e7866b0faa0f4c585466b8f9e0d941b687a709d61144596867318a20f4438e87111b4e32646758bcb113e374c604461980ce1d3c10b808f06ca0db469186191aba19ac3dc8d510e220f4467f83c3161613ac339c7d3161d19ae691808f0cd61e9482c8c588cd71e9c58f84510ae22edc0c68a348c33085c6a480670c8a023c38c87230e1a353467f8d510c16245c47a85250f263552292c67d0e5e23a2033c0670161024e191909480cf191410b808f08a2019c6a48bc3004642d45e1406781261e84228879300ce19140478beb0a4a18646a882770cd223cc84c867e8c3319ac13b86188cd72f2c2278d368a4b024c3c98beb0f42) (ReplayFast.packedGroup 6 0x351442e8d7d067601446c0862b0d4a016434e816d1962341c31a865519be0a3c6c68d8504d646e45758ae311e6103c7ec8ae70eb20842028c33b1a8a00b46b0885d1afa183c04787ab0b2e0de42c685850d1211dc6c480511b0a19f436c8637023623d447990170a4a2ff4127872911ce1cbc3a08d8d15f607ec6584051805a358442e8d7d06763514307808f0f561e9c32a80510dae1bbc36a8d07049e09f45fe8cdf1e3a1492028c33b0f521eac0168d610caa181c0fe885d1afa014423b82371a8a183c047866d11ea23cc80b852517fa093c68382170c7a337c46c8267253d085e6c48d45202e14fc6308d2b042e34ac6be8d891a8a183c6c6872f0892405466f892d11ce1a34802444986da0dcc191832500de3fa2028c02d1ac221746be84771b123514307808f09c6337c80a806f239e0bf418b8c8d1b1a1cbc31c84491b0a3c5c13b8d0718661bbc028866311e623ec8d8914b0ec614ac91184410cfe2efa224c6390e5e183c33e84490235138e0168d6110ba35f423b8d8906763514307808f0c7a138c6c2867d023623d4474872f0f5a1462271c85d1afa183c047827111ea405c2928bfd049e341c3778be71e4111de0168d6110ba35f46a2808f0f56165c3d483790b1a1614317816d1962181c31a86551b0a1b643cd8d8d19be183c1b683731a560c8c1818e43160211045df433b9a8a00b46b0885d1afa183c146808f09c62ff42fc8d8108ee149480b88f506763624317816d15ba337c349864686773514307833a8bf31eac6b645199b1a1e246c844e3805a358442e8d7d007608143178d89092a36046a2860f051a023c19dc7ad1b220cec3c38d8c867717b4397863911e60cec56e868d11cd0cee34788e6842f341c1b287a71b4a1e1c633821684a31eac5a241778b2e16343344115849e05dc1008fe5018903563d58c9280b31eac31582510d5900b602c828d011e00b46a280d518b2416428c8d490c762fac08a8bf5092a3534376866711e623dc84c8873067633fc22782d105ce17ec50082370546099c42c90d320c6335a227ccff06ca0db430b8d22867700b408a8bf5092a353406a8c59007e0164146824f0c32191208ac02d0a32352406a8c5920b2355401f80591a8a0a341ff811519fe01146a684750dda2c943d68d5d0e1e305a08ac0a30a3200b406a8c5920b200fc02c808f052a17e41738115046e08f46d88d4c822b348c6aa8d451a9218ec37c90092461035602c802d051a0ffc04787ab06ca161407e80d51a9a125431586ad0d4a2fd40e3823704a233fc08a8d49182e1b5c3808d5d06761e9c0db8a7a86771f5486082a681ab03f402c802d1a8a0a3404787ab0f521e9c34485191a9218ec30586ed0cce23cc06a8b15163a1a5c23a8adb17ea093c394833b09c643546ac862719ad0cee04785850b2618bc0fd852900ce355206ac02d0a323524305863b011e01646a286ed0cce23cc7ec83ff0f521e9c22b80d50bf618bc2278d590676335c443855d1fc50cee6aa8d490c161bb433388f9208603f48c38fd5044a238c64282fd05b6060419d444f805a14646a4860b0c76023c02c8d450dda199c479828d07fe165c2c687a70c4e113c66b866984ee130206ac51900b200b46a4860b0c76023c6a286ed0cce23cc14687ab0f521e9c06a8d59089e189c86a8cd68c4f42647ec888711c21d543ac88e70d1a2c9a06ac02d0a32352430580591a8a1eac3d486070cb6194c66b80d51aa114b63c3872c8a33016431283ff08a31eac3d48607039b192c60b40a58c4a1eac3d480ac805b0164146808f0f561ea40e6802d0c4a029423880ad1629029601681cd00b21e5c3348d88805b0734052802d01fa0164146808f0b0a164c228862f0a52146431d852d1b1214145908691205514b6928890d0cd514666be8d9d08e214145904451839a1854052802d00b20a3404787ab0f521e9c22885191afa11c459383e7164a1a2c30388990dba18d47ec8d9911ce43543298ce31b421d4c443451988a2073402c828d0a3211c43768b248a33073430a8059011e14643b68bfd0ce6149228cc63b08a207340528059011e0d941b687a71a0e1bbc58e902b0a0a36243cd87930ada142e1e881631b2111460e686150d1202940168059011e1b5c285863b0cce114481588f50eda141480b872d24a21e4c6c4450b8dae073430a80a5005a016414683ff011e1ea46be8471162a0f9c22b889d006a21f4102823723a61b3c6cc44518c2a18ec33388f5202e49442928bfc839b029402c828d011e1eac1b2836d0f4e07346c0862b0d5a1a9412886d71a0e04546be863b205614146c4879b0f2614646954217878636420e6c0a500b20a3404781cd08a2189c10b852d0a0a2c5c37a850b1b291bd63d587a9092a18ac60086070ce21a9210bc0fd06ca16140518473038e2c845398505021a041c6ce8af3145e0d4410b4627814a01641468451011e189c5ca90010a591146047836506da1e9c317879b0f261e5c37a86270dee34cc6028db30eda114468746f7811e1eac1b2836d0f4e12543568bf1182a09442288bec8deb023c3d5836506da1e9c6ca8d2f1b461ab412884511a15073605280fd00b20a3404785850b2614a40e6858d0b2e0ffc25f87a9011e18bc2b3856316361b3c89e46f1a1aa305a339d01711ea2e52335c63b0dda4482296cdab092a)))) (q (q (ReplayFast.packedGroup 6 0xb442e8d410c4a001c265828d011e1eac3d487a7092a03541288bf90e2635bc2398d790c0e1934338912b1aed006e003802d011e006c6a08bbb1ace00a46b584710dda019c5fc91a12211019e0338035000e132c14685850229019e003802d1a82359c0148d6b006a132c146808f06ca1614681808717f2053466d861b185e0174033414d800e132c60b8007099605da043c6ed0c1e236c80580871ade09dc6174029805a3504307800709960a34047849501aa17e45fc86d7046e00a42399109113a405c41288f5167e30bc043827706de35ba043cc391475006e00384cb051a006c0a68087178e2edc24a80d503422e5c36b86371475068600384cb051a1eac3d484950c56035430386d70c6a195451d8c0882c71eac3d48d4d1aa218ac0abc6550c0d053600d800709960a343d583770f520db46ca8d49092a18ac02c8c0102da181c685847319c619546cc828f00a309ac4e6401b811e014400d413591ee21cc22740d19e2e02ae13d8288811b06840464087811e014622089a48037006c344800709960a340478bc317962edc376847100a23dec9224051978618f431c8bab17a601bc78b852d1649006e003808f00362f0c5db8637010e2ebc0558b9700a24422055c0070d62132c1468e7d0511021e003801b176e11c436e86b10d12132c14682950e522c92033c09921de021c00c81171f95014680b805080af046c5e6869880a323d4922401b888234a2003c02d00a2006c0038057029a359a02bc62510ba2eec229831b015635ba003c01b00a2001c01680571ace019c3cd8d730f5a1e7c6bc40a58c6a192c3268d6f1aee19f439788e680cf00b40528625011e1eac3d486071a4e0db41b9864d0ca235dc0498cda80af006c42e8d4900a2001c02b879b1b3a1eb43d08da280af008c42e808f06da1e9c1b98439122a2c7c2a1867b1632102c6d087591601006e016801b00ae35046b18d5080af006c0288057005a019c36d8bba80cf019c6d6405780360144003802d00ae35bc06881350f3635cc3d08e56826b00b46938d6f011e0d941b687a7026a1c443868d0307a20f0c6bc4135811e1e9c58e8b2f026a35e43e9856d165504d60478b1d0f4e17a42ae87870ae21fdc6bb820b082d0346003860b005a023c37586ef1af2340c1f98cdb009a1e84693892d0f0e35da02bc01b00a2001c04780570f3612b46db87c70046182c3d3813519d618f4026864711ea23cc80b8fd908721e3c0688215163e36ec3468756826b405417e83171b7618e4397866311e646c421c87630a56111a081c04d16a1015e00d8051000e182c25684390cc2023c1b683731a6e040c41e9011064232646758b01060a015a081c65d0cb233ac6de8dba815700d435885970b1a1b02025c2e7140100ee133826b11b22eaa00dc08f00a2001c36c931f135d001e016803b1a8235ac24a8bf90052040c6b3871d1a06006c6b786e5000e2eec43282370c5600d4103808f06ca0db43d391b911ea23dc80b887301a24bdc2348c2f01aa017438c8d25010e35e42758163069a0f4200dc0071776219411b849517f200a40818d670c1e023c38180d508d2034444e9017104a23d459f8c2f04ee09c466d4007892a2fe401481031ace1c74681862b011e1ea400391b91ade1c0c06a929308d2336c06887611b69001e307849517f200a404788f511f6405c411914b00360fa403f807b046e14040bd8007009602ac64481b5020e312462e41038e3a340c24a8bf90c56023c3d581030e2a11a43538237026a2eec0ab8cdb09b620b20abc04d1b6a205c40a88231fb22cfc35a8c2f096235ba09ac08f06ee0db43d3803508a61abc18d8d6f051e04d201dc08f0f561ea442e803b1a92365424a862b0e3a30040b686071a1600a467186350caa36641358101029b019c5e14101809a4a9a01dc4ad011e0db43d3837300760a5438e82231b4e10e458f81011b560534004878f0a8220dc6d2414d8f4e2c7c31b85ed0e5e1ee447988e71b661acc3918b1c82031c743d5859706f216342c2862f0f2632c40ff8db280cf10f4694403b83fa019c01d8d0f02ae243400d403b811e1eac01d8da70d4e17e427389a48077023c8dc88f511f6405c8a5801b0076008c0148bc7029a301201dc01b0c1e023c1f4803b040a08042fd862f1b5614fc63482e7087220f46998101029f36a464a403b811e0d942c28035007e00ec5e38c69038e10e403f810714e1006e0478db10bf2006c0a741fd811e0ddc1b68d4d1aa233fc315816d19ae0a3c135893315c6013421e8bb680cf023c033815718b618ac0b68c4082af183c047929d1a25019e04787ab0b2e0de42c685850f4e23d480b80671a26343c24a862b17da32c40148d1b01a211a406a87190422347a033c8f31fb2019c6d3862b02da33ac89b84af187d019e04786e500ce10e458e406791ea405c307808f0f560ddc2cb87a906f20d942c6858502ae1964658869d0c5e07ec1308dab029a2f1c82385010872019a0abc6e511ee21cc4798fd9046e0ddc1b687a703fa0a3c0ab8cf3001209ac38c8aeb05421f546e241fd86ee0db481388d882af0ddc1b2836d051e07f438c826119ce05341358157178d07f604787a703fa33dc108c7b908722c7a0fec7a704d6055c5758ae30f7210f45eb4051805a023c3d583770b2e1ea41bc858d06da16143d3828d1ac2) (q (ReplayFast.packedGroup 6 0x1eac3d480291ad635cc62e878d0c1a007c68186f900ce343466d88f711f64354439914b1ade0a8c97b85df04ce30bc6448315248100a626580070052001c318816d0046007401d8f8319a100ee0038c7d0caa3f1c40080230c6205b42c685850f56165c1bc8cb1003a0ba4016801b099618d4047804d00b601ec8a588fb1e71008e003802d0036121c11b8c7d011e2f1c5dd878d10ba19545d78bc31f8e2f2c01d929e803b00b40038c7d0c621eac2cb83790b1a0db42c2837300a200745dd8bb302da32c432a8bab06462f4c1818308803b01440168007090e08dc63e8631011e1eac3d4801d0ca2197486a8d671a06349c6b78fc72012419a00ec051005a001c243823718fa007412c8d671a06336c325804d125235ba00ec051005a006c0038c7d0c6a023c02c849500462fe46818d2719b6007437c8101009a39e41358d770ca635ba011c6610036001c63e8635090e08dc3188043011e1eac2cb83790b1a0db42c28373196219541918fc7004601fc67d8d37010e334a03fc0a519a22a7447b88fb10e6452c1538ce900fd02960268e791a362a046dd4059800e121c11b8c7d1ad6343c6998ce70caa10c40268a811b4d0146016801b0996001c15c878d086635aa016c4cb000e00b41ff84cb0f56001c3d486310de2001c63e863100a201645d78f3d0dd22f0c3258bca80b3014400d808f00b21be437480ab1b4e33ac24a80af014902ae0038c7d011e192c6ca8ce3092a02bc60040598036001c63e8635011e343c24a846117d90146003808f00a201646858cd110b2229c45f80ad09ad0166047800718fa014402c801b0c6a02ac32586531b2a125401190b48157013c0038c7d0c6a023c0558ce319d6100c45388bf07ca02b6234844b206502ae00d80070c62121c04787ab0f5249fc6d38d99015a40cc3518b1c80b30ffc26581cd17850146047805100b22ebc5d5927f1795016600d808f009e0164859807b003a029424a84bd1a1d02965f6927f1811016600d8ce719d612541a58be880a3198400d800718fa023c3298051009e016467384950046097a02cc007009e31f4329801b00b6013c04780591b69016e33080070c62023c00f8023092a00246348e7905a234ca02cc08f23bd008e0038631011e007472c82d1004501460038c7d0ca620040478bab17a6016c73c8bb305d22f3c91e85ec8097036407d404990ba0732016c88d0566159c15c402988660ae2011cc0117d230446138bf08037132c00380b1003622342b382b28037006c3768029135d006e003802918fa008c3298657016210cc225801b011e1e9c6b38d0b19c636843798b2f16521d648c64029800e008c31887a90d9d008e00380b10866132c60b401b811e15744d24007800e132c014805911b201bc068802900b205b4304804910ba006c003808f005a3524685802308e20f9c37991a0805b012400d8007011e1bb4028800700921bb4014805902da182442e801b09960a34016808f0096152c09a86668097001c00d8cff00921bb4014805902da182446c8267202a023c8e783171ab218e494f8ffb046e012a02cc0490052217400d8007011e016405286ed0c1602ac67f8cd717ce0134615893f09763542055c0070092023c00d802910ba016405286ed1f4a405c47a86471882334202cc0490052217400d8007011e0164052cd4919c6008c30a8471009a4be202cc0490036001c265828d011e1eac3d386ed0c16016466b863d009a191c08188f304ce3f6410a80a508ea2fd43b68e7d0bf618bc6158d550356354436a870f0f5a3572052c2fd0052001c265828d011e1e9c58a8b271b4a35643ac855d16450166047801b0092001c376805181ae3e92024c02910ba006c04787ab0f5201646a68d95004601446d386550c0e18bc6d5804919ce18f402692f480cf18f437c8a46809301643d487ab005201446d386550c0e18bc6d5801b1a9a008c42e8d95000e023c0378f1704ee343c61d86f9009201ec8a588fb0bda00243c7828a80a30164014885d1b2a001c26586b10dc648e402c80070052014467388d90d62132c055405180b2001c0288d4d08e63014014885d1b2a183c00d802309960a34047804d255624fc61d8e7d1a1d0166028802910ba006c00384cb051a023c3d484950c56016406a85f90d3a05b432a806708e630046048bed17d2183c0de4067805218ac0b6800709960a3402c885d0036023c6a4816319fe110c66b40518052001c265828d06ee0db40338d4d02c618ac02c86b102da33fc147805119ad019e014885d0036001c265828d011e1ea401180671b2a18ac02c80d50bf21a740b68d0b0c6a19546718d99010f09ac08040678036008c014800709960a34047860f210a228480b881f11ea019c06a81a10dae0dba033c60f011e019c1388ce680cf00a400d808f02da18bc6d585ed00121e3c7ea814f1a6500a600d8073000e132c146802d011e3504014845700ce35ac24a91ed17f1019e0168d410052001c265801b00e6115c146808f08e22c52014c01b005a35040118007011e18940148d6b0c2a11c41f3889d10fa021c11b80a500ce35ba052c6dd23a5021e0168d41000e00a46b584710036008c047861507ce22647ec86250f561ea449586070c9a19440528d7719b635cc8d582e91a4d006e00384cb0036189442e845080cf1eac3d484a08053) (ReplayFast.packedGroup 6 0x1be69e807517ae01dc10e8da300de0a2c0028ccd0c220084211911711ea40bc0ec406f800a333410e8da30c2201dc0378d3d00ea2f5c6e2863904e209ac6bc8423034a445c0bd8187031a23cc64f8c73213203c441d931084e308746e287a51b4634f40028ccd00ea2f5c67b91ab0126216c214902f1aba41fc45b8c7284d701dc80a421d84d601dc0378d3d000a333403a8bd700421e5c6e18097109a3f648d5905b19ed01de03b821d1af2111c32e836d06e62224437421d80ee1eac3d4821d1b461944146860683b307640fb421d800a333403a8bd71a7a063c0d2407785fa34f40028ccd00ea2f5c010836d06e633dc19183210cf60872037cd3d000a333403a8bd700420db41b9807705fa09c40378cf7064201b410ecd79110e216c81780971b861dfc0ec8c3d1b4501be03b8005199a01d45eb80210f561ea4037821d1af2181c14684051b450a3669e8005199a01d41b283730c42188c6a58dc31b360b64578427186da0dcc191806b064901de69e807517ae16342c9807700de01ac6bc8c9f030e09c46e2854d0d7909c60378d7917ae0014666878b034a368a03bc0771b8a09c4145cda51af109c667b864900ee371469e8005199a01d45eb80210f521e9c3c08dc3012e21347ec835b23c2327c0328545188a1dec13986531b7d01de67b80471a7a0014666807517ae008418190e710b640bc04b8dc300ee01b46bc8271231901de69e8005199a01d45eb802119ee011c87388612296327c0c3807684e345ec6cd41d9800a333416c87811b85071e32e888880eb071c67b8d3d0b1a0db41b9807500ba017c6228c9f0642076429340759a7a001466683650b0a0dcc8e580750115071e69e8005199a0d942c28373185a465c03acc15006631cc17881c700e909ae3c58dc481270db41b9874f012509863d18da2841b16d42e580dd041a0db41b2847f0926097e1e58fca841b137422f85b5035a172c2cd820d017227fc12cc0f51fee09461ae8fca841b16d40d6849f093608347f040239d0a37740be8df0803f008c00f415182a201e2127c0112261088e11181df03ca29fa111ca6103d62a9a10bc61d005e201a10ac4d3040d08462e687c4841716142c685ea840f015c2fa41bd875606f2102c34120a107f62e085f483e70ebc56941cd8fa645fa0dec341258906861c8916283371a5435d411b86ee046a0bbc41f085638b20b6c7ef0bd5058e2d384f102120ea20a7c7f1003902961c680a4829b3eac2aa413599ba485a08dc00504b904561418c1e82070e441e740d187620342080c0c90f0e1dda06bc6cd09a21a8206ac4231c5d03463f3927681871f8455040b1877a4aca057c83503e502b63d18e2281571e5c3cd8e20814b0d0445e408f877a4b22043c2c1076e0baa03fc943101e2cdc29a407b85820d041d5832080cf0ebc8cc405b85f2067c1794059876e164202bd06f0bc101461d782ec8093025c825833680870e3c87f403b8bae0a12016c49104aa030a015c5cb0b3500a62148bac804b0e345da40238212041453a401f83362bd200ec39110f5006e1c486930b421eca005c02b1071001e01783e8800b001c400836506e6001400584450859002e00e801b001635f200ec005000e20041b283730896468c709400b803600746c4860d00150076002801b000e0d941b687a70a3a0a1c15987930ada2234285400b800a006c0038c7d0c6a2004318808f06ca0dcc39e82f51b06147c6b090a7177e013c88040058036001c63e8635100218c404787ab0f520ba400290d5001600746c48d850c1a007c08d86631b021b943c68d06803f007400d800710020ba46c4800b18fa001432d8d8d0c1a1cbc32e8d610c620b4463082cf011e23d447d90eb22961d1428090a7177e007c337401d800e00143d587a90c62435440082e900864b9c3d0801d1b4e36fc3d68db6803b001c222903308d2010c973800b18fa001432d8635090e08dc047801d00120f8c3058699179a198a00ec08f000e2004174804325ce11143d0903308d2002c24382370f4e00746e18db30c1a015a00ec7b91409002e0038c7d000a194400d8487003a3bec6be40058036001c63e8487000a3bec00580491af9002e3c7801b000e121c0028efb1b1a20041748d890e5e337c167808f0c1a09c447a88f321d61d142808287086648ec6b040058f1e001c40082e9052a1e8c00e8023088a1e84002918317ae0f1c3d68bce800b001c40082e90f1e1e8c00e8023088a006c63e83db000a197c1ff8f1f00150016003880105d21e3c3d1801d00461e84222878d011e1e9c38880051b662c743e88b1e800b001c40082e90f1e1e8c00e80230f46007438880070c620b444728e59088a0a1c280903308d21e844008487059e08dc0478b1d0dd631cc0028c148047001c3c6801b18fa18d440082cf011e1e9c6c48cdf057222346c08d8d0c1a1cbc21982b31ac214043a28627122500760038801090e239431882d100360b3c11b8d7d18ca300422286db004a40cc1438bc308d21404002401b800e20041b283730036007422691650a3e460c17a401d800e18c4853801b8036001c318802d003a0b4401180290076217412c878d1b2900ee0038c7d0c6a023c6b58d6718ba1e343258651003e340c6b7808719b500a601180070c620074168880105d200b400d84cb18fa18d42438237011e))) (q (ReplayFast.packedGroup 6 0x18c026404780160db41b983211b4a18f402381d900c601346c98d8b1a750136002837306ca0bcc1b68321011a2bb2023c37306da0c846d28047009a364c4d0404d800a0dcc1b282f31a7632740278072808f00141b9836505e60db41908da50b1a11fc0bd804d0346010428f907309ee41ec2fd856f025a011c09f80bd17e60efc1e787f1056a099c109885f208626846c98d3b067e013e0028d3b19920b646e0404d80c615ac09685fb086d002e3308005023605540ac803722ca1e1c8a4804d02f606740cf841f1a4e35dc62e8d731966364c005404d81220552003c9a5000e01bc03b8021009a198400283650b1a0db42c287a706e6164c027806102aa04543c985e90e460bcc3fb8787077e01d4020823d0a3e06541fd83f7064a17ec2478227038a04fa03ac00500ea108c6938cb318ba063c9454075800a2e9c5d98b9f03164a2a030c36d06e6018483a81f6809f01d4030806f00ee00840268661009e17a42b7921f02b1013e1b2807706da0f3c03b806f0f2601d4030804f011b47c402d404f80ea0184003807700420134330836d06e6013c0ac91bd03ed013e0378793000a0dcc1b2807705e600141bb836500de1e9c3fb871904ba01842c291f1148a3f2c0278b3514fa07ac59d4075800e01bc03b8021009a1984002836506e604543c982f3082e267c0468aa300e9001e03b804d0b2e1634003827d0971001e0378077004201341b2836d0f4e0f3c11181a50fee001c386815513490696002837306ca01dc037879305e600842f4856f0ab2158c0aa8a2d16322c5c0b18af0812713c4040c5a70751001e010806f0f0e087403b836d06ca0f3c3c981a5000a0dcc17986d70cca23d480b822505062bc45858075012602043a18f37000e2e9a112c06f0042198403b836d06ca00141b9879305e61e1c1bb8585133e016c28f804120e60fec83d85fb0e521ff42478325038a095a111c36d00ee0d941e7800506e601bc3c980210cc21eac3d4858d0f4e089413587ef06ca01848f8807700b600141b982f300de088c38c823a84470d942c291f11f960db403b83cf000a0ddc2c6825d239602440278197167611fc111426b8f4e1fdc130c56f012108963c9878721aa195c13b82251fa60c940cb91bd229218cc12787010ab21fda11ec51f209e15cc078854c847701dc0268c16843f00dc1fb421d8c7218dc6dd41f7a4d60c9410f41c786022bb20cfcd891a5632342c38c60812f0c1463d407d97a62ecc1b6837317560c8c492402180fa0082049c3c11a7102061e08d2280fb1e740374075800a33ec65382d91a2d016e002805b1956331416d8c4a80b742b416c82dd18a9013e0028075194e2fb411f8d0e804301dc0378021000a32ec6978d0b06ca0db41b983cf07821e4c1798d9d05b22bba026c36d06e6111c2a190108043001465d80771a5e01bc02d8bc30042013c671804d00fa067c0408da121ce025c42d408199c6001465d80211a5e19ec648818706021df441c8d9c80fb01bc03b805b009e338c697836d06e6024c6d0807d0cf63244190919c80fb01dc697806f00b6013c671800519762f0c02680212412359a027c9a51a5e013c1b683732022067a027c1c7000a32ec5e180211a5e359c027819f010205ec03e8817012f40bc04b87931b390206697819f178607dc040419f800a32ec5e180210f4e067c39185e90f261fdc6ce818f077e0b64942809683ef00141b28373043a07dc45b82f30473010428f813c83ef001465d8d2f06ca0dcc17881f6843b001465d8d2f06ca2b6407881f78be63192040cbc3022a35fa02dc05b012101ce18081851481016e0cb806f00ee016c6be8005197634bc2cb83650b0a0dcc039871b0e1e36541448a25006600dc01882f118ca3f2c6a4849918020b5c0db8471151501ce03b806f00b616341b6847f134a02046a480371afa001465d8d2f0b2e0d942c28373033a0bc46328fcb05ae01cc51284c080e732440398d2f06da1e9c1b983ff1e0e10bc6d08325115e22c41828fd112622abc5b08b5f150e485c36e85ae810332440028cbb1a5e0d941b6837307b60564783819d1b420c94178808118c9016e0fb8005197634bc1b2858d06da0dcc3c981971e0e016c6ce8c9108fe368419284af05b20c1461b81cb155d07de0028cbb1a5e0d941b683731ace1e4c0cb805b1b3a1e1c2af8c9105b23684192852f060a2d720ecc1d9085610945db41d99e6a2efa0d2c0050c22183466241599aae05620cfc1551afa2f0c2108d668237338c66d841f19bd01d6002811b00ea32fa08dc23b04723012046c00506ee0d9412d87fb023501de3d0806e80eb08f45f2406f80de01da003c02f202e40bc003874303ed01be0378d79034a2f5c2118005199a18446d7911680df01bc13081d900de269403a8d9108562f5c0318037011901d603781d9033e31cc10e902f11ea214443e80751b8a12b46df8271091e09ac60a42718c72001466686110f56199460986d7249236ca135c005199a1844234848d1b6608fc34c419f800a333430881d90b2e161427b851f0c5241cc6d98469033e305424f823f1106214443e8699095a36fa0cfc1d90a3e41cc037819f008226942478d91085647e45eb421d800a3334076879b1b8507660ec89a480ef01dc6d141d99aba01dc6d1842917ae06968c1806e80ef1e8c03740758f1e) (q (ReplayFast.packedGroup 6 0x1fc493b444180e61102230c5ff14390c761cb831c88ab0d4c42b4317a2322442025c0b30b02012c0ae41c1855a3f1205ac5d9038216ec12f914f016a013a0afc393035e0b040af83b5259a292c68e831688a70d4c3f38772849b091c126837a88a3105c1fd444fa2d205c206fc50f152102ee05d80de889b09bc83d90288893169c3a187b4887b3f048398fe085230e54174413f872e02f2070c2ab045a0e5c1dc81af0d861e645a086bf052204fc07080db087a272a221c467177111063be8776887b16141334439874e32a221bcba5104110c626584098fc61022216c3b10fce46621d4c5c10fba1bf21bec7e707510c2e73785b5035a1e9c2e683d900ee46bc253837d23d6166a14ecfed112a0a72174c5b5115a3f2c01c8099876a0c2c04c8fee81b32e747f29215024a160405980d905d20d9c07d815c8827175c2094417802213fa209c7c90ece1f2a207c351142d02d605a80d8881701a4392440990c61b243b382790d3a08c433a8724880b0aa41a78b7688071fcc7954085810a001a1fcc62d07e90fce1a48f1287d7117c1f543e5875e17541f2805087d3104c1f3c0b50172006204dc5d509e616e40d681d31fa6013c968836d0135097e06e825e821f043c2a8800687cb016c23f43e3973a27fa1e8c641023d0e763f882af19490a5e8bf82970739047627d8167023a47621e6c5072152148a1e5c3af13c90f1e1da8808823f047c49343c387220ebc04b43c18fe2019a1d4c06704910df62f185b523d206b43d383d9094e144a1bcc5b522450dde3e7800686df0ef44f2402f822a1f3c017434b87ee0fd400686768687045c0ae433f8b6a0e5c402805b1f950cee4618508866f173c2da85ea862f0b041a28bfb0df64b1209cc4dd1e1501a60349052818300e406081388617173c607847e86131234698429d86fa0a7212fc5d908be16ec4ff825906da0d9412f847e84b306b412c859a860b27fc5f143018eee0edc60e824e85db0e5c0e242118fca0842175c5cb09ba3c3a030c06f00c107764f9897903ba2642174c57f08fd0b9e2ac817485bb1e5c17b42db8ede1dda16cc3a71fad0b5e4158d2105ed09d61158274829b16840a642d18d622db215cd0cd0b3505b62e784e902d90ace27a8a90854f0fe41fd848b09020a8e287859a8543004400681748227044c149c29314be079c54f429383b60784537421b868a086a005c7a90015011e2ed804680cf0e340334029884a00a2085c331021507f63eb81fc851f00cc478428d871e313200bc011002d08161d58204851711549094087868a021a026c7e500990a260028c7680371f7400d42839742214a13ec381101509c63bc8b4e84370ecc10d426b9a621c22133c395093908c6367823084bb0e2c62b4257868a296211ec52111ad08ee1d887e72565089e28790cc844b1f4c1f642238fd20aea110c2bf18f1030e2d080c2843b17043df42138f1e0b92106ce911cd608fc74b42098b421f4c11041158b6604520fbce85004606140ecc18b1bad071e34b846a834b0d947e541a38fca02c20cfc75902b106760ce819f1d66109c754419f883a1084755419d9bc2377c20c8de282b30afc1854157975226f434889c082ab05546fb8ed5031a3a220aac1551bc6061c74e4155830205fc70f413f90aa0a42042c5d108120212096c2c106860bd208dc3b91fdd04562e584dd0bd502361c885b5115a02347e540bd8bb2025e7e98ba10875005e00b80151aa5023654d805b092d01de2e687ed07621f2203ac5cf1fde0f2c23f40738da20822037c7d10fbe2c4a030cb110faa2cba02dc09900720f2a027cfd306ba0712026c771079901263408156808f1e9c1de8ff6805f13740d6845f0b9616cc2b685590ade001c106859b1fde44748a780f9076a15e2010c4f10b7e14ca005c37306ca0014178874c800f01bc03b8021000e269400587870f26013c01780491a76361c0238f0700c632746798301009901263c38060805f01bc03b8021000e2694027800b0bd201240178bb30852348a017c04f134a008403b800700de002c2f48049050600bc02d837306da1d3c19185e90b1a12bc7e983c913420654039405b80ee0084003806f134a002c2f4804f005e012414184ad06e60db43a78323000a0d9417983770b2e163402d83cf0e4613b42578bd51f9a0ad202dcbf30e7211fc0ca859c80930124264802f8e9e0dcc1b68323000a0d9417985851f96016c0178af903d629b2024c00506e60d9417985850b2634e4691841b1a4e018c8f8852900b647bc62a402f800a0dcc1b282f30b0a164c294805b00ea312c6278c6f18b200bc181804880eb00140c5928b194632bc66283031205013e046800506e60d9403b82f300de001c1b691bd064201d43c38c9d1a7633cc02781c6811b00141b9836500ee0bcc0378021000e2694005836d0f0e0c8c030807500fa016c4cf407d8a3e06549374075934201ce6c9809719a501861b9836d064600141b282f31a7633cc027806115da011c6c5406197a6108c6bb4047800a0dcc1b282f306ee0db4256867b1b7633cc02784af18860a4c1398ade801700142cb83650b1a0db43d383730016011c33d88890a860c8c2fd8655098a351c0ec84f705e21e4c02d8aed00fa2bf457b842b0eb23632023c79300160db41b983211b4a011c6698cf319be31ec21583051756) (ReplayFast.packedGroup 6 0x1a5c55542d185a21b4c02842d1807e053c0f1816b05c602c44c2414f80a203fc0a78cec84eb45fc4db419b92d202a44c240d78aea2a9a058c4d10ae90146058823b01ae066c02889cc8337035c505405181ae02c4079895d00a2032c96785d50b8207a44bc8579078608ac50387d309720f04504853f05320b6206bc0d713a6035c2a585f5007e17044e889b30fae15d206bc54b0162035c0cd80510196259c01f896503fa2514436827512a1066e6b887d30b82035c2a5803f12a2066c0b540d78a960f8c058854b075210d406b85d50786014496783af007e16442968157141e27bc49c847d0442028c4f0812f0a45035e3e983a70b8201441c8803f02ae1f342c180d709a21aec4cd40d7807e17042cb89c1125e3f442ba87bf09960b4406b4435886a35c223ec59f1192224c23e44358fa6078c2a5803f02d610d44c243a98a960ea44b385c1007e25441c4846912c9066e268819a875307a407f92cf12e600fc4bf896d13020e8435b8299075110d626886b70869152e2a580b10bbe254c0f1898713a6175496783c30fa6271c4e782210bf30f044e245df92a6154e0f4896e8a97152c2a987d312cd154e2a580b10fe217e403392cf0baa00fc2a983c30aba177c2e089668bbf18242ef8a37029a28fa2a9c95104560e248bf896712ae25544a5892f074e0afc0d3888a8a9702c43f885f9259e072401f859f03d2154c3e9854b1385181e3e989808aa707a405887f10bf2019c96785d5039200fc2cf855307861574303854b0b82182668c85748c0f26dc4da8221137d154e0f480b10bf21fc403392cf12e225cc110855312f517e601f85f91ae21f4c2e0855d134a13342ba89508bf300fc2cf81e31332261417181cd0fa624e4464855d134a13342f045f589a227422f9c7d30fba2d622a5c22b016226044cc89ef09fa0e242ea83a1069e0f0c4f0854b141d17b60de813a8bbf13344dd459d845638122cbd17f138116468bf89c28b0f0c941af83d28b03260405489c28ae713444b240b1816215cc0f6895c88d31f44672429d8fbe0a721a1c123068502c623480b087c31f7c1f044f98de613e216fc38305bd09d614c827485671ea4159416d8b6605b20cfc3a5033d10b61c6842c833f052c0cf401f82f6007a2bdc63f23a102c62b980b1099a07b42ae895a8af300fc4de457393e602c42ae84cd13e10f863488cc087bf0f841ef88068aa345fc59e454d820e2d8a14bc37f052d02c60588cec886b0e2414c890e816302c401f849d09d902c696784350161152e3a18331057e04242bd412f872a04bc0df45458d222d3229fca0914161adc4e644ed89ae07b44f989fb178a26e226bc96712a22f144ae40a19fa60da4050804e886b157421a84d70a7e00fc2ee84ed0a8910d62a987cf0869151606b8544886b00fc55184348a8b1aac93381571e8510d62a289e313ae10d44ac454583da254c4ab8955198e257a29fc03f0561149e00085270a0514d63e989b08a5b28542688a0a891b123476c45298d02192c37f86d48a4f1a24066452594ae078c56745238ba211fc0b389fe8a3317ec92e450b8bfe180c33c44fb9e8213e47d786e51f6913e636f86ef1f610cf65e481be859b0b34007813c848f00141c7824706790b7e15f810505bd13d63f087dd13f113ae3f087d30fba2dfa273c3931fe1138e2c0873283f707ec03944d78122000a135c3f50c5a09aa264c45f09be12fa262c1b1180d12f6038897b12be04144ee416182c2267a24dc3971f95126619789e8873f27d42aa89d685f30be43c182f081ab392c01480d51ee90b0e1cf83a7058502862c180a088ef13e439d4443816611da1bdc063190d0bb6044914900ba074a155cfcf12fd096e266907684931f4c6b8422d8fa61f7456a403f8abe00fc6b2416b932e078c4b240fb930e078c4a940f392ba078c4c840db92aa026e0f18988807f06bc2ea92cf09320e5c7e6809b077208b47e9847f01b64b4405b8b9d037e0bb401f858504b6098c1bd82ab144203ca04dc49901360ebc0b587cf15a603ec12483e38fa61f7450a416b887e17541e1816b08860144967823b141e27bc11083e313c1110e1be896682d705ac2ea80511f9a0f0c2d092cf073a0f8c22189cf140e2774506838519c207f2221c5c10972110c24d89c48973279c11089da89371704221849b13bd110e110814d09a227b20b5c43f129d05763e987dd14b903ee1f180508137057404d87cf01f607b43ed80b112cd03ee3e780fb016227ea07dc7b70939026e0ae84991f9a12e40f6895d0b3e03ec9678957072e17547e981d301360da40b3816b12be110c00c80b7173a06fc4aa874301fa0afc197904c81f70f8c4aa855312be3f344ae859f259e255c19792cf12ae0afc1cb85d50e86413407e8fcb037e160405980b713fe4b4407d836708fd12e64ac84b9259e278c2ea8fd303a6026c1b489f508864b445ce822113ad12e696789e312b20e5c07183e30876275c21ac9f504430cc4110409b886a026a250c11d173a2ec44ff816b25a208be117844287c704741f1449d8fc21f4c4fd4161865e26820aec499063a4b241b392cb02c203740ae834324f1126e0fe84d100ad126624c855f1a29126621f896b092b07a44a74491802a003409e448d82fe3a9a245c7b91f0d121e00a841488ef02dc00c44758e6e2ab2239c3af08e3))))) (q (q (q (ReplayFast.packedGroup 6 0x2fdc54c40c386fe34044de89e7045608944a088671262090451e80c286df48cc5114129877a104c207812906dd0cf650783ed13d10c369198c0b2429080e7d583e08093137c4ff82031f32447434f8048848f1dc412342038b76175422f89ff04060fa4260409d835e1e9c1de80c905ca3c1404e9180861717240a98759061903de71181891d41027604e80f6860b01b40b842d181e2435a0e8c1c7156e1f020e3c5c503a1067e2e2819f0eb2052c0e342bb8576063c0c28dfc857738940c18ed684af10e44a04249858230a2123c3b720a24b1445190448223133c088422f870a0e2c50c422d8ab226aa0a7c04d029d07ce2e4846883db1fd40f941a3a05a28a20b4ca1b14a20434521415d929602a44a8407780ee17341ec87a7035a16d418591af094e14e20a7c7e50192068c2da85db077a1e9c78284b70505021e2ed83bd23022e8457240438086021c0f689f2810f021c097837d02d104fe0a58149157104be0218a0b008607b44f980430fa6170400e812f029e26ac4f383ed0216052c3ac894313b6203c2908ff3140d04be097804302d2053c3e9815d203a0ebc2e089cd14ee2504498801b137a176409f8be308fe281c06e845902c62e744ed412f808604bc50441fb87da052c19e412f825e010c505412f8fa607b402181fb16f204bc5b583c1045904be00e80431716058c5c48087003a08b41ce82d1025d08b6021852483f7021c02181fb13e60f0407941fb808600744d589db0216279c16889f282d3010c0794087829e010e021808709ea05a4043804303f60df41f141fb810e010c0f487dd12fd05a604380430fba05aa06dc38d1e55021e02187cf010e0aec67686cb010d035e0a581491569021e02180d701b6021c0b4849c83a3052c3ac8ff282d3010c3e7801d0722019c79589ab025e1f4c0b441c7a01e3fca0b4c9e11386071c507412f87220ebc2dc87b10f9a09c40e840e1925e41f449a40db808607a430340d780861f3c04381f3093902f63a18cac810f0924021c1ed008501663b8808700b2228c3bb40af8fc602ba021c04301ae036c05e801d135616fc3e1812e81b702f41be815d0b7e02f40f4896d0aea1344365897e81af00740f1804301b62b0c2df8aa7101a02f406b917f099a134449789a5158a233407085210fc62cc45608863076e13c43a787ff156903862b380e081b702f4216801d017a26ac2df86cb01b5025e0a581491315010e05e859f003a078c02180971a2a14845ce89ab131a27d42df83bd0bb63c148c08ba102861f0c4fc84d10d22178446e88df119a24c42f787af0e9e1cf44ff80dd0eee0b2c0fd82c4812f010c0f180bd003a34541cb89ab13ae26341de85db012e058c4fa40e195622b0c0b18ac0808702f400e842d008605a402181e90b3e26ac4b8897f0b7e03820b4c9ab0b7e0df406dc59f02d6036c070c4d11f5631d205ec1ed017a03844fd4165a03a2722097c9b9016227e2070c12f01c2007405e89ab03c62df44c6816513ae0e5429089f5081a13b449784cb1fa223342ec901d07da27244f183a7076a1efc7e9847f0d621f340a1894907fe00820b2c0bd003a26ac07084ed02c613344fa856713e1038600e80bd1356078c5be812f01c206b42cf898d13f213442f088dd11be3f4449883ed03fa278c4e48257027e0e7a070c01d1356078c4c6824713ae03844e483a70bb205943de89430a42203c4fa822d1fe505963a7875913c60d1416083b5258a2d5c0b48165181e27fc117424783c62634085816313c627d409fc3b5027d08b60a1814b08fe0ed44f1412f9a2a02f60978247003a26ac2df89c3017a27842ba852d0fe2019c6b840bd803a08b44d583911ae20ebc05e4247803a08b44d585bf0b3e35c4123852d142a178446f89310d2231d43d789e10e7a0d3c5ce80170bb20c1205ec163017a283a123c39d1ae108b60f48980825f08b400e89ab1aca0ebc12383df02ae0f0c290840509a210d42cb89c10bb24074008800d025e24dc1c4847f13a205d405188690456287c14a8244880b17042cf85e111ba237c7e889310b2e07f480e857513650f7e6b283c1003a26ac2028d65075e0e443f88f2b07bd10161f6810b128233e44da43df93aa058c05e89e884eb237446f8fd112620fb413a4247803a26ac6b285c10b3e0e741ef8521173a10d42f08405048d10d61d785c109a228342ec84f117c611fc06e8143181e27b41f6833d8eb24452123c521072206b446e88df1fa2230c1f683a9143e0d0416084fd067a091c07e82f30e7a3fd44e781fd14190f7e00e89ab1aca0e741e1c3af072217042cf83c30bc240741ef43c389a20f0a1efc8df126223747e883df13a231d44e243df83fa0f0e4ef8163017a28321d4c9ed03fa271a0dec1bd040a093c035910718310b461c8901a845b08b40ae80ff0b8207a44b68575099a13444bb897f078225c42b3816312f508b611682d109a207a44bf42d1845a03fc2e0859f0bc223747e881e912fe07f480e8552845b0abc1c780ff075e3ee20aec01d135503be07783de80a30cd4579401d803a014480e80f2829f07a44bc401d80a240740a7801d1299053e00e805103ca053c11687cf02ba294c3eb92b514a9057602883ad0f9e4acc0ae422d80a21b4c0a7801d007e15cc26b401d80a20b443e781e319da03fc00e92b504590b8e3e9899885b3) (q (ReplayFast.packedGroup 6 0x7480680a312220d6410e86b10a420b3c081801d03fa117c07292b681170b3c09a808b216104d680e800281630b3c0e485c303c6079409a81cd02a6040c51c83bb1a9e293c0588b3114a5054e0e681e5042614844fa81c9039a07942e181531a9e27cc11a917e82a707340f289b881df054c27885c30352134434885e108fa128c46e88df1272117422d8847119a22d438b909d074617bc299811108f60d5c39f83390eb60154077421384260736216813583ca078c09a8959043604d411985210392353c0f285c313ea27cc4dc81cd046b24e4464825b199d08ce0f289fa843704d4109c1c91a0904d60f185c303920b3c10985210436040c012816b1ae225441c486930036030c09a8939134a1ac4464819103fa136c072870a832306442f0421b842607240454213839203fc1c681df059e084c012856b0fe204644bd8981068e04a44b9421383be170c4b6897f0186333a094c1530251082646e88df1fa224c48bf8ab915960fb45674059824a0e540d682c107660164096408b86a204945ad923318620b84124803197b200c42b8808a840715145a54197832e46020dec2c1071a06f20fec5bb0b12099a002c00505e507ee3d0821280b308cc10d403580b200d20d0cd4b107d06462b9895c82c326841f689b082070464039800319da10b41c681030a5603fc6b8852112be16843e981610fe23cac4b0812912ad05863e980ff0b7e05ac5a18941128e24c4464801b0bc225442b98fcd01e5057e3f084d10405040e2ee83c919da10b4097838d03c616fc29089990206264c17187f109e23cac0fd898a8207265c07f8fcd0205049e2ff85fb0ef504763d385d7098d04664d5855f00063592081c985201a028c080c22b05320c5c00d40fb81460faa06cc55f003901ce4e28073000603ec216807f13a648cc0928b5b0fa6273405180d91f9e00fc04385f513a226ac08089c681b303ec03f89872466273421689d30fa6170c4d980d90bea15d2080c691044a11f44a340fb930e07944e440b18fba02c206cc38d06a2049423882a516b5030e2d0801b09a63eaa043cfe50b0a04940d6834d071a0eac16081a1049a49b203fc98703be25ba039c0fb000701cc00180c3138a27241d7843f248e26ac3e785bf15a204740af856b13a6273c4e384f107da1d6403f40738006271403980d900060404043812f12a5021e4a985f313a2021c4d98fcd0aa5021e4e9801b125e3f442a9838d04ea021c4d583ed138d0406216807281b3000c2fc8072810f0d0441040738006030c4e440038006267a02cc48d031a061c74740498bb20e44249825f17c500d67018e2b030237ba001c0490006049c01a4049800600d45688035000634d41a883bd1e0a090411a874900e6040201ac003085a000c2ed83bd0f4e06bc68a8f0523022e841ca8c9701ba007447681bf006a01645ce8a9919fa092c04382c505f21e5417240358bb609c41a282468007012418680490186000c4fd84eb006a00fc4d5815f01b227e44f181fd0eb2250c4078941126200fc4d5839306a215ac3ec89f50e7a17bc49081431532040a01ac4eb01b226e44fc8ff903f9000e06189fb0fa6030c02480d90bb20d44001803f0726057c4d5856b13ea278c3ac83ed1282250c498880f0fb217bc39e81431242074c54c879080070e9c1a881a7018626e41c3822b02c2000c2af89ab0bb23f7c4f183ed128224c44018209057a1cf416b803513ca0d7417a811903222ec20b0c9b90abe26ac2ec816113e610344978fdf1fa20fb44f141618abe26ac11583870bb20e9c1a881a71fbe278c3ac83ed1282250c4988803101e16bc344816113ea13c42f7853102860bfc18383ff03a63c9416a84c881b30364186c3af248e0d3408e83cb0f26248208ec3c1075e0ad47fe40d9893a03644ba410385ea04645d840d993f6157c5be9233072a070c06c855f13560494363857f1fbe040c1fe837e8207237446f8fd112620fb42a88b708093125406180490f9e019c0618495093a012608189590206010c08e8d1512120dbc02485c1008626ac290882113ea13c40fd89e3076a0d14186436f8206047468a804313f207f44a089311f9a006c4dc411d820627ea024c769023a17540244103871a0d3c1ce894b04ea0dbc1d78103071a17645f1847f174203744768b5b1cfa49b4572439d875e010c21b896a86df0ebc21b427584ea00721a0c3af06820c3668492c6856725fc00d896c84eb16ec8f483e50389058626f85d9035e05842b38bdb081644a20b0c6c508be0acc367869b07e216da094c75907da2adc2f740c383d6101c06189c512de1f84919855f1fca03644e689ab0afe26cc8bf85bf1fbe24bc4e385751fa217d41f687c313a5030e20380c3133e036451141279e0a0ef41a8812913ca3474490840f0e8e1102061c1eb080e030c4da89710fc2049c4f088ef016a276c0b08296824f1f842e080b513b61a5c8bf892f126e24e47e8886911924ab405187eb024e27544ee822504b626ac2ae89d88187101c1df83510186288c9198fe50b4215fc13a8fd3061a0dbc27a82b724ce1aac0ab92ba84eb4854051923306ce0ef413a859886df485405192330b421f0c1208275938621d4505873d1a85030e20383510b821f6c1b7855f1356288c09292151fca028c2bf8fdf018609d42d0837f8bc215c468c42418b32) (ReplayFast.packedGroup 6 0x218c1a882790ece2924118401b811e022c06c80050036177401f8d7513563f3407d85bf03ca264405a899681f717746ba808b000a33b490a80a3007e26ac2df8fcd072603fc2d089f913ea27cc34884d10bc2237c45a8111199d036606c808f811e04d206cc08f0036275c0f28988811f036400d8d1501f61f0c047808b003603ec47780d903d625cc4bf85bd12de0a6c66381018ad625ea047c08b003603ec04789ab020200840a941178b7e022c0a64101803603644ba40fb81b2006c68240d981b203ec009840681f7006c04580fb19da04ac00e40ff838633b207dc01b011603ec01f801d19d903ee06c801b011626ac2df80fb19da079400e89930862053207dc01b1356022c07f80fb19d903fe2df80d9011607944c88997132613440a640d98036022c07f85d3007e036400e85bb19da0ef48c08f0517420b6c0b383e72386040427983d08203022c00e82cf209e12c484140ff803626ac2eb80ff077a004c7828ba101ba040408f81170172097a08bc04312b104064d580ff0f863c148c08013077a175c0d687a7020216ec7e6845f023a097c12c828309fe475405c830108c22472080c043129d03fe2df801b011633b400e8fcd025627cc4fa814d0996134420489f88027022c009801c81f73f3400e409b81ea04f200dc5770136000c2ed81af003605ec04580430f4e1f9c11d837d16920a144d585df0e9e16fc0f4816312e625ec1d0814b02b206f4440409b803605ec081809b003603ec0f4804303c63f344b440fb8116006c02186cb047626ac0b185bf011603fc0f18985130e065c4c9810101f6263a07fc1e3132d006e00d894e81df028c07740a193da012e04389de8037400c025837d011600744a9804b00060284045801d000a08bc4a8810102ba006a02cc7e70281006e08080a3003624bc115808b129625740d38c8f12ae4b3c4d5802100b2257c1f5895a8143022c00e86cb12c90206045801d129a022c00e85a10b8625440b5801b020224e405188c9201a0642025c7e70d960ec402583910101012e045801d01fd004e025811706860284009844280970c744f28367072e06fc0258fca814317640918117068627fc050408b811614d2068c5bf0b82296a045c08b02f213d2045c0d106fa05e40458118837b234c2778a9082331f744bf81e912c9022e0688179011503463ee81790bba0464068816a82f31b2c5f78cf482cb0d7c0bc416182d215340adc10502122a32097c3dd134904863a183cc821b169c086411982be284a05ec5a70179040e1678102818705ec097404382f6010a018c445054d00762b58031137e00c400e815b023204841c887f101a23cac4e180c3136d056e01889c1006200740ad85c3029a134c2b889ba82b700144da412183be25b200ec031003a2612018c031135102765058a771399024e0518101130d00c62b88119003a00140b0809308e20eac068812101a202740184121931227844ea80c3825200c2049c55f003a04640b080d1024226ac00289a502ca030c049815b01fa494c50441978186265a0b2c9a50186277a0b0c01d2161057e4cb81df12fd056e266857482a715ac4fa4119803a33d2086c7430aaa42a428640b58b3e057a058c56912ed020615a83d4803b15ac00e808106fa460447785db077a40743c280b502b63c143e189ff24ce0adc355815702463c8c7a98e97032e07ec3c387931c2e3ccc00488eb1e9d0206040901d000602c400e8a0f137e281c4e785c1070211a4506847313ea0a5c3f584988163407401887eb000602762aa892f1fa20582040c0b5003900963f38cd8804313c404e401d8b42001401081a703d600744778025137e27744fa89e9070e0afc47789e91e0a032c3f38fc301920a5463186b119aa273a012c021003a023c4d581eb000a13c404086cb004902060478005011626ac2788025813a275a00ec02103d6069c0028025003a26fc4ee89f5087e26ac0e089cf0fd6283c4f482570679007601080b103d6069c002801d073e26e44eb838b125e043404084f113564b3c17d89e3058616744e44025804207ac0d38005004a26fc4ee8a0f13ea283421f89ab203a1fac4e7827d13d1009601081eb000a0094058c43f135613c480e8003013b04340404025803a0e7c4fc85c1125e3f4453b8164804325ec01280210d9600141cc87e301390086010808ba03a114a010c08f135613c42df9181028600144b882b3125e24d43a1814d119a23142838021083215c469f402592f600943f58981203a000c21f89ab0aaa24bc7e883ed12e5009601280318abe26aa012c01d0fd600941f68941126240742aa8002800b168416780050062040c80e8cec80b316fc061403181620b3c0458fe5242a48cc2c181bd1322054c01881190b7e016446f85e11322132c26881f5132d01664988d68806348cc90a8c3105c204941a88059006106f6167813482a702c40459233059e06f408c8351049214ac4cc85c102a506f60458059016226642e092330abe054e2b889a502a61784104898482a713344c8408b800a0b3c09a8d04804b278c0f58972803b26040f589fa800b0b3c0458103203a0b3c0458103075a0e34058898501fe06b41a7842d004a2ddc1e98999132e0a541c48693003624bc49b8fd110d200744d58225131606f4160877d000a07c200ec01b126e21a44978fd101fe))) (q (ReplayFast.packedGroup 6 0x6b40d782928087045c4d240138eba010c28880128323133c4d24101934a0404829819c824b05ec0924179820a041c59c40bf9d460624713405b9fa611fc14180bf00b6069205fc779054202fa08bc117257e386c2108f5482ef0d14136402988ae00a44d2416f8a1e138a053c0a708c21dea0b5c56f129d05860cd8990820304040b08eab08563ab20b0c429084e3af20afcafd066a2c4a0aecac303b62a3a0adc22b053207ba0acd18100ca3c120a9c0531fb204d204fc09f0a2505460c181891d0d04fe2b183f681f703ec09f8b72829f060c6f3414d9e921b747a541418f9e1e9209ec477059605c2015c5b308be00aa09bc061000d04d63219158825b06240c18e8e825737bc0be8e02825327d40f3897a824b05840ad8a8881c7277c08280e28247048c72f86e11cc9048e36c86eb1ccd047e2ac8004823b16c487b411989ca252489241179eae3d8420e8e1e8223172453b410f8a3e0b42079c18f1bb103561ae893c805303cc06a802902ed04262be9088820715042198cca8203377c6f184251bc903fe0f38a6281f704fc0a38aca81e703540798427083238fa079ce3108423dda077c583243503960f0894e81c7277c0848a968007039400180e3142a01dc07740e381de03cc4d580e300060e4407d87cf1e5627b40cf8563141903ee001810b13da03de1c8840281e7156400140ef83b625fa071c9df0392000c07180ef2546428a077c96501c603960f089f881c7000c3f9842d01b628544f680e312ca076c4bf85b51cde14842ac80fd141a26ac2d381c709e2233c08a912309c2230c504884f1405038e2b7800281c34a8c0a740dd89520a0a06cc7d102c5019e3f9806681a30e1c4088244814f17ec05340cd8b6645ba061c0231d0a076205dc2030d261a5c5c640b58d262a0a058c6910d262aa2057c2d9159902865428697152901e60a4814b157500060578363075a0f3c05781b10002149c05d8502800302bc0008689014206c40d6834f00f200340fc8201026e25ac4cd894f133e041496d820c80f302bc0008689014206b40d78079013a033425784b105d60f22057c0b1069e0394050827b01620eb413f80af018606c41b18371036602d400c40c38b1e414482281af036205bc0d789b1130626845b289aa815f02842ac80ae816b1e0461a40b184f602840d88371035e0eb4058834906420c8c0328774816302840d881ad035e05bc05780b10ac604ec2b691832112253a058c7f3055a0aa41b1918e815f06b40d783c881471fd443d409d80f2054404e40a186c60eb49388004813b0dd41b180010d120a7a049c331057e1d0c65c408d811a0012047c0f7031e062c6f3408b831e3db47ad8d7b1ec9021e27c84fb0dd21be47dd40858f7218fc042875f0bee17c4526857a810b18fc48f88d5120e23e48f3857a8007000c509408187160e144b8407f8f9e2d2403040738b9e3fbc320807480af038c06e89ff0876047c1cb82e080971f4456240498ade053a021c4b5050100fe2478fc0804345d423f835d0f9900763ef87d515a9006e001856f1359004e39a84fe800b26b4001c005080e000a002c0051446000a002c01319e2000e00184950035000e001808b003a3f3c00d81b51a69000e002901d000a022c00e801b007e26ac00180210ad626a2002c08b003a006c0da85dd1aea001422a807e800b006c0da808b02be00140ef8999003a00fc4d585a3199e16fc0458214803725ac024801b203a359200dc9a30092006c0028042803700144a780c30b7647a41c884930036040c0d6808b0096078c0028999203602d2025c9ab08be1744087813d059a0214262401b800a006c021c043129d006e002816b0036030c0f18fcd201a024c4c2401b82d6040c0028953010200fc7e680d101e6006c234838512a9012605180490096407405180490096000c0458057128224c42aa810080af022c00289810096007401f89ab044a171a025c08b003a1154045807f003a012c02b897b0556134c05840578096022c4b48005130200741c7803f135604a44b99163055e057c269857112ed012e04580051302007401f89ab0b7e16847e7820702bd012600980a30092022c00e80a300963f3c045801d1f9a04ac01f89ab0b7e001429680571412264404e8a07025225044f38931010e15544ed4057811600747e680050a5a04ac01f89ab0b7e16842688a0d132e13c40d4812901b20282025c08b003a028c7e7808b003a3f3401f89ab0b7e1684002804b1412015c04e404b8116007409580a3007e26ac2df800501c201cc0258a0d141e264c4ee869108d21adc1d380871f7e0d5c4f4830b04d22122025c08b003a04ac0708073014600fc4d585bf0b42178446e8fd1011e29dc02580ae811f022c00e803f1356028c2d08005142a26644f08087242a03bc04740e18116007401f89ab0b7e00141c28117141a283c23489ce814725d4045801d1f9a04ac01f89ab000a27ec4fa89f3002626340d4812913c6028c266861281b315543a180e08147022c00e803f135604ac4fa84f11f9a27cc1cb85bf0b42045c2f089d711ba237c0929215106224c409680a30e7a11e423787ae816b022c4c4894d0216262a057c08b07da0ea2047c00513dd012604584550039010e02480c28037010c4b380058116006c06c8005015e006c04580d90fc6040c0028b3106ce) (q (ReplayFast.packedGroup 6 0x3dc44d792a3129e08f409787d10fe60d3c0538ee7030a3d7a02fc0051ee226bc951894f1cde04cc4808077011a26645058a0f0ab23e5c053856d135608f409781490d22490c7704057800a4a8c4a7805703c2268a02bc98300430084002402f8df60caa010c02f00360084002404f99d2268a010c04f05220e54456805700421564138405b833e080a027c0050092015c046804f203a2a8a028c26104d9013e0f18057000a0084027806500e616d43e681bb00be253c02887a3000a015c04680b7254a1e7419b404f80ae001401085b50b9e075c02782e91f961fe461882e102ea153c64d405180ae0014010805f0b6a253c04680650f9a01cc0dd8cbd00a2016c04c8355259e26ac2b1809e8133386c0c48e9880a3015c002802100ca01cc7a285b50f9a0d7c0e78099129e02340c5856300a1026602b80050042017c4a7808d00d601cc05c818f0ab2158c1388447087a0ed410980991fdd00862da85cf0041016e039800500be015c1ed823900b6021a05cc0b9259e0d5480a9195021a09ec08d40b984e2111c1da83151fde043404cc27b0561016e2da85cf01720f9c242809901e2059c128805a84730cdc3d0825a810f00142b1815e80e7015c046808701d20994039415f9352048609789a6813f26a427889a7133604844cf407f9c363d540de8f5880a3253c0a1832d0ab2057c4d582a10b8a0c8c3a789a909e23fcc02888cf025e169419d405180a22c32039c0050b6a173c7f080f1013e22b41ae807300fe013a109ce0f1c2205dc70a410d9e5a38340de8f30813f22b41b2835d0b9e16d40278fe1035e01d404f8cb480ff017c04688b90ada12bc08f821300fe0a82074c5e9000901ce827851700e5021e0028fe101e222b41b285cf0b6a013c02f8057011a0cdc11c82e72052021c3ce8028810f4b3c0d787650976099404380e91ab622242b08c0280bf043402f828f11fe3f82086c5cf22ea11fc02e835d173102de05b818f0316376a05bce0d03123a5202bc057000902ce0bb8df480af201405980b7072e16d47e58075077a02344d189b10faa3f3400d894f072e0ba44d08805016602dc2da8fcb00ea0ef44d889a701fa0a144d592d122ea12842ab899f00ae26a4097810c850b042c5ff899f0a4226a213fcddd1d36083c74c419b9daa253c0c1819b1c3e3a7403191f284fb151c915420d841a3e3213ccf65041e3d6a13acf0d1c0e083c784426d9f0a3e6c1078e4c84d337ec1078eec84cf3bcc0c18e4c84c309840b481a91c6509867bc81c11c8105760ae81e103ce29a212fcde5032a378212dc25f04b607040df8e2084bf3d5c70f83ef1ed1096e70d81311eb109660c481831d7a3a2c0d485431d69095e77881c11dbd09360c18ef484971e8c16e4249841e3ba2123cedf1dd6083c6fc4245848a05a40d48e3a848b39240e08f8083e307c47ce8e4f041e3e22121cfaf03823952120c1bf07de393211dce4707de3dfa11acf6b1c4607047ad41f183e23df40d48e3683e307040f840b58d0e39ea050c0a112da1a5405a414f829e06240be8dfa829f053c7464233831238ca0bcc17912d908c67cd88891de508be3dc8b7a840b1fcc06d407b80f619ec102422b841e38aa112cf691eae05dc7b0421da1021e9210dc1771c39085605483f284273cec79f820f1c310836729820f1f410826014856307f5081e3d18df08407067457f833115dd07f671c81691c8d07d67c58f9f041e39420f8ce4502d2393a0f5cf0703d507be2d4884104b907ae223832683d3157c1a541e58306253a0f1c56d0009077e272800483431f4455e415b857e0e040ad41198ac615b483d40a9800a15b400287f5022a00147b886cb055e0ab414a80a902310346002856320d502a64cd89b1133a25ac4d3822b074e069c1c380a90b5a1a5c12180d109aa1cf416982bd133e0e341a781a082330abc0028f71018a139436582ad052a266c4d8899d12d6269c11583a7034e0e1c05485ad02321a5c1218e7501a239cc26a82d301fa04c415e899f1b920e341a78c228233269c0028f7112d616b4157899b01520ab44ce822b0fea0a543448705023203444a78107216e449208cc00509ca1fd415791250232322c074855b255d0766130800483a3093c0fc844e839b04bc4c941c98caa48aa0e3c5cb000903268c080c905ca3c140d190e8838710bc4d241c1884e26920dfc425134906f621189a4835310844d24195883e26920bbc41b134905a620c89a4826f10044d2413188562692090c5a5024104b61608176825704b4095405784be015a039c13100e5049609281688163112c05841358f4e04da04ec6b90139014e0298134821f065408741a58dfe49820d1c54908e9067e19a833315d906760d18a2a833705f40c58ed4832f16d47f08033196905366a58828828f158c2f385e30a7902c64a7856520d5029e046855901ee05ca051c9b10eb22682001ce6f1356028c001813301621adc0e889a88007000c05189ab014e1adc7b889de814f07442b189dc8007028c4d582bf0662320c7b886b70005028e4d587590fe602340bd82fd02e6051c1c88077029a065c0518e770006029c3e8810a814f26d43e886931dfe029c77e4197829a26ac4e2819f0ac6273a0a6c7f3069e21ac1d6899c81633dc44d740af816202ba043c729135e021c27d814d09f61b8c3768f4c822f) (ReplayFast.packedGroup 6 0xdec5b38011032d03e607c84af0a8e3c0a025c06d095e012a115c9fb03ce26020e6d227039a3e3a0a2c14500a502f60d08072800b02f400240cd819a001203dc07b0009022e04580048233046400240b181620012053c0a70009065e0cb8004828f051c0024229a192001208ec11d000900ae0158004827f04fc002406780ce001207bc0f7000903be0778004844710f4002407780ee0012110c44d000908461088004842b0cdc002421385d6001209cc139000905b60b68004809b0134002407580ea001208ac11500090836737800484172f7c0024209861e0012102c8ad0009080e480800483e7412400241ef9fc200120f6d12500090786814800483bb179400241d78bc600120e7c54f000907162b280048377156c00241b58b6200120d0c7ef0009067e2e78004833b13a4002419189ba00120bac7f3000905ae2f5800482c3179c00241358b6a0012088c5b3000902d605a81111ca206fc72d411187de07047d940b59f2638e40988f8a814706540de8e5080df09bc002402f800a078c2b78091000a17a42c29125000a01bc017856f0ac604ec2ac81e30bd20db43d38135135612f479583d3129e2e7c3c780a30312060c63880b5193901be00285e906da4664002856d026a00142f48585224900be00285e906da00bc8cc88b9000a15b409a402f800a158c002856d000a16341b68585038a3f2c01c856f21f611fc24887ab06e6001c2ac89ab00de111c829841509ca13742fd8519129e00bc04b89af02223242037c0050b0a071401f80070b1a0db47e580390bd215bc87d847f0922328464d89ab00de253c79583d307aa1e8c01680a9012e26bc12381118dd63252037c111129e058400387a703060a24644824700de0c42088c36d06e61e2c3d1832500b604420b0cbbb178605dc5db409b8b36144c04d415b800a001c3e7820a8223349c5d9820f1a45042e81a8004820b025c4d540e1a246001206cc3790009031676e8ee902ee3bc202dc05b0339012e2a39068803b00740258ac680e701cc02440b9900a001205bc76b05910296829800d2441024e0b48df480f3052c0d08078811b380c0c28e2a8103061470f4073832226ba038c245041900960028563004a01cc04089d513d201c44d78005009202344a7869108d608b2046c02500e602044ea89e900e226bc00287f3009245141a980050d2224ec22489b7125e0e3c1548fd101722f044e389ef0222262a040c01b00e601c40da813b097a001402689af0fe60124795838f018a055c3558e6d1d8e1f442c0407380e600140338071135e00943f9804913160e2c04680052542491c4f783ad03e6271a038c025000a1fcc0549145129e020403380a500e1020604f8005015245144a78025009208544f489d5127626dc0f6807183b6262a012c025000a158c4d4402581ca00140388067004a1fcc05b89af036a14040bd813b020e01242d680810d22024c4f087d11d8e146480e9111138a1adc76440b7800a01c4033804903da267c49d899a80e30014038834f016e006c4a780490ada0bf4002812f012215644d5817302963b44064c18f1be502f62ac836d06d6129c0a34071803600944a780710e860cc415f8383009206d40d382df03b621dc43c8999126a0e940f785ab111605844d78229071e02a4261407183b62622012c2fd036a10b405e80251306140400283b107b2173424b8a9b174215bc038813b023e0a84258856d1d2604fc0804025817a10b400283d90d620ec40d3809f13ba264c24b80cb0192253c8a29271004a02a41c789cf135e056c4df40c9809210b405e8005013e264c0d787f30f4e173406489dd036a05ec082833102761f0c4d785e703f615b40c88e9c813f158c002408d83b6253a024c04913b6027c4f9800312f202344c880bd800a076c0b5409f877e01244ed808d132200140ee81e12546253a024c0e5011a2644002809f1416076c4bc804900ee27ca04fc08d132202f43ea89f303b625e41c8809e817b02344c880bd03c227ca05ec005045a02344c880050216076c4f380f712f1023600280e113e6006c4a7817513b602344f392cf1356158c0268215140e282c06c89ae811b05d44ed801b129e0cc415f80e113e602344bc80050ac6047c50389ab017a204c12e4175800a038403389f281c305d44d5819f13b6038450580050faa006c4a781630ac6281a0bac19f13b64b3c4f381750375067e002819f02d506ee2af894e833f0384505800503ce25e4148852113ce281c3ea8bff045905d60708a0b000a1f54110810b140e153c4d540e181c2039600d894e81c3079c024c00512f203944c88223230203844d78f05067e276c02489bc81cb006c072404982ea0014024897903ce0a744a7832f1ea2279a0bac005073601344f34049809200120b3cf67129e063c0c581851c923aec4fe8eee826702a41ea407f9c3a38840bb807e82373dbc7af81771ecd04367b3822b1ebd02e63f68b52811715b42ac878b024e332c2b682090bc6179c2cd84a708ca0aec352824702461b6404540b7800a02dc2d885610a3e143c28e871e816f15b46af407b81523ffa039c2050009017e223807a8007017c00292a3129e39bc099808d071a01cc2ac87f31e5627a4001899280e70e3400292a3129e017c04f81e300e5027e002808d132215643f98f2b0006279a039c00500be)))) (q (q (ReplayFast.packedGroup 6 0x6bc069406da0ea027c01485430cf623f422380cf219a01b40ad802a80db00a42a181c900da021c00d80730042253c0d0872b015203b2043c0290a86072433d806d0eee02d404f80870036253c0c7825b02be26c43d0848b1f1903b64d181e712d5021e0438e2e80db00a42a1806d033205cc3d0834901c204d4089406d8052150c07680290a86096c03680f10202062c07240ed80360c12069c01b02e50346116825707de04c476e4093812637ca066c21b1c35032e0d481bd1de102c670f8e1d032a3882056c24f033e05aa047c225011e05a40df8f62814b0bd417b83931135023e7ac81951ea901ae088816a80ab08e470f40518312063c74e404b817e062c6f5402780aa01ac0258051004e41ac43f803d00dd009e05681b500aa023c0d4804b00a201ac0e280e123463afc6c0802703ba02940f790cb1ce502b6047806b0096015402880271ad6468c2878eb7031200ac05840a5807a488443f816f2381023e035808f0f3a3992047c08f009601545e3806b00a2009c05287cf011e044402a858b02d5029601e887f02de00aa047c04b00aa0144068806b80aa012c0358e411c9a065472a406b80d604c40d48fa280d73ebc0de8f9a80ab012c02a806b047a023c0724031805e05840eb90dd0082147c24784810062076c2ff80a501ea06ec27f408f82c2075c013817b0312023c86e851f091e120405281da811f3b040de8eb680d7006c035804b00aa253c0c787a304f10096012896880d7468c00d87a3011e253a02cc62303220fd202acbc7004e075c0b0801b129e03b472a8055094e1e8c2cd82450bfe0c6a02ace5f00aa064400d894f01da39540668e3303be03a473281d7178e009c4d78049025e1e8c711808f078a144c4fa805904dd0156025801b129e03b472a80cd1c66015413481850159015600d894f01da39542548dd50096390406580f1023a372404a80551c1601ac08f8f0280ab015413980d3105e21841ad411d81da39540748e6508ce12a400d894f1baa012c065811d0dce385c07880cd1c66206c01c907104ea006411b806b028a382a08ec1df135d03b60c8801b129e077c0748bc70096009c330823d21ba053c07c84a701d903e60b081d70b36098411385ff07e903368d180cb8f46023a052c04101ea32d4073404b8096029406580cd1caa03a40ef84ad01db048c4d740df82c2037a066c161004e0fbc6ca80cd01bf01b411981ab02f603e2066c3ef049a0f6c02984af0092253c8a781c50399032e052804b0482090a052c0a5019603a40668e648197032c07480a481970294065864f01be033605284ad019a012c1ed8053009204bc04f876500361e8c3c58a0f129e07fc15d40df804e001c13e801b03ca3bf2066c78b0421032e0b080a580960f6c0298083036a029402587651bf6032c6ea811f00d1032e06581cb229e04844c940a5809607043b2826701c9020e3ce80e080a704440c8916e8097009c041805300960644066845f038e044406f8281047d012e041804b00a736546a686231121012e041802701da1294025820b004e08ec81984af095a111c1a580a50462014a025c04b01db03b40a980831f1e1d94770801b129e061c3d1823481db071c0a98083004e03b40e7811d20e641ac12c81e8839f009c1a581b5054503b68198083096a12cc0e784470696029428e90dd00a73c6c7408fbb1e523ef476080531fb603b20e7c1530106104444481cf21ba07a48358ec102fe3bd2041c08302a7054c719423b87f2071c25285148463071c252881c82a7054c2a1823121ba053c0f4423182a614dc5e380270055054e5e3802704ba111c7058bc7004e40cc86e834b1c0e379c0da851d0a1e071c3ae8e610b36375407684b3109a054c72f4083804e04c411d826b04e2111c12f903321ba0d2c0da851d0a1e06ac75f817f010506ae0e384a503b5020e09883ff004e360479380831f6e08c43ae80ed0caa39fc4268fb51fb206aa12fc02704bd09c613581310a8609c40c8826684e343740a7426b8262009c0f481911b0209ac29b802a84d7009c0f4825f8322360412ec23f0a1e00aa11fc06f005600f41fd85ff0bf6121c27f41e9929e07140f4423b82623e14025c04b01c908ce0b081d711fa12940ed894f038a4332025c1611a9a009c0bd823b0466012c757423d847a3e3c71981bd1ef108f612e83ef02ee390211dcee1030638ca0dbc1e3129e063c0c280911bad028e12f8de2801321c413880a3001208ec0bb81bd1c71028e0518e4702623e7a004c09f01d20c2400481b71c8e3eb40c486eb135e3ae40ce90dc836f0c240048287007e03a40de8bd317a239a46e58e090dd608fc13d80411bda07bc0be81b71c0225b411e826b003d08f602081d702c212040ce859b0a76038c11e836109cd09ee0c883f684e305ec7d388711cb6083c0d48f931f6605840c181891dee3b0c087851f008203c401f8cb484df1f4450741fd86d60d8c1e9811683eb07d40fe81c103523dfa136c1bd032a378a132c1b502223f02130c1b503ae143c0ed425d9f46083c72a4251a19a076a084c1091f523e041f78e48847b16542c9823c821304240bb81bd1c75091604f811f0b2a164c0a390cd03ed08f6288905683b7166c017c365005d042672e820f1f2902be084894e814302bc0ed80a08473062c6f1422d9bee37cc0df8df8832f) (q (ReplayFast.packedGroup 6 0x93c1fd83f70bfe120415c4007800600bc0b081d701d200140f1811f013e001c1da847f1e02002c00784810201003e01784a901f1002e0f1809f00b1001e00181e3013e016400d81e30006075c00380050062047c00582a103ee253a005c00302c203a40f1811f0036027c1fd8fdd07ee1e942408127008e46040ac8318800f00dc176400383c6001c0cf800f0006033c8c04003813e006c08f81e3000a001c009800b033e003c00182870002005c01b82a1010e11fc1b3835d05e2016a00bc09f0036047c0f180070016056c00183fb07ee05b41108111033e122414183b9220a084a009c19f02b60a1c02088b720e60fec83d85ff002612ac8e040138222118c03a835d1056081409d400b800e067c00781e30015003e0f1809f0f3a01ac835400b833e0ed402a847e800f027c0f1800700160fec2ff822302b6001408f801b001e077400980150112088400181e3013e002c43f8fdd0036047c002815b04460fec2ff8013002e005409a8489018e026c037894e8027002c09a8cb509fe4702007c0d9000d002e01e804103dd001e000801b0225000e0028003023e027c0f1834b000e00348bd887f20f61e941bb823e800f000c08f809f03c60d2c0889053082a488c30185fb0412114427b875d000e002c0a04005803606b40d780010225000e08f809f03c60d2c3c381148003078c08f801b013e05d40028cc3006a00ec00182870696011410680010f4a0bdc0158103097a3694006907b0072311c11f4001869604448bd8fdd0c5a488c008800b0412004c000800e800700ec01680050006078c01c80d0808b00ec01a817503c6047c00d809f050e13dc45b804a807700d40f980a902ea00b400280030036047c4a781e3013e1e2c03490530076011406c8686808b08340aa804500e500e60028cc30036047c4a789ab012e00ae0f1811f006a111c0f980a9005a0014001801b129e027c1d580f700be0c9c190890502760dcc163815523aa00ac039403583e602a40ba802d000a330c001801b023e253c0f1809f006a01c4014878b007607d44d5803900a201e407b85ec80a3014476e82491bed014604981a903823b6a01cc04302aa00e4029818d012500e60c38038806b07cc0548175005a001466180030036047c4a781e3013e0a1c028878b2346092c01d820d02aa00d44d584bd00a601e41d5858680a73a1c0d48dd680a3078c04f828702ea00b400280030036047c4a7806f008222dc1fd804b8f4a012c07b8077024d012e09d90d7071a2b5a022c00d10fe0884104805303f20a3429440398a5e06046f0402d83c60762002c01b03c60244002401f93521d0c4cf40058036029c001817503c6047c04f80ef00f6001409d8051022205ac0cf81731e560e3c0e881e1015a127a001c17500f60f5c01c838f056a407408f8003003605cc127803906c60d741af80a7013e001409d81e3012205840eb894f005a0c8c3c581a303b6007c0588481027d00b601c838f0006001408f801b049e080403d817507ae0ad405381d102e626ac04f813b03c60244051894f063e4a6410c8f1702e203ac016879710fe1a14013804504fe03cc0c78dcd009637a46f08dc71bda377c397863f0cfa04dc04a8216808b038c3498178805b000c08f801b02e60c7c053809f000a04ec0f181750122028c4a787a5013a00b201cc00302ea047c00d83d31e560ebc0b9402d83c6006c058818b03120334055400582ea047c00d806701b605ca001c01b03c602440ba809f0036078c4a7811507ae01ec0fb8005040600e44d780030092326c0168691004d00160f18175013e006c08f894f022a07dc839807b005e030409d838d085a0f4c1b3836906d6022c022814d0f2e0bbc3a38005028e0aec25284650012042435287b904c602ec013404582ea006c4a781f7013e04ec1c683d306ce078c08a83d700f617f461a804501a7009c05bc9af0d220122045c1750036047c4a781f7013e04ec1c683d306d60d9c4d5842d01b61a1c0f1811520e6330c03d802f02c21e2c3c08c3501ce06ac084807901162a92058c1f7014609fc0c78de51bbe05dc6f040a3805e15f406f4079829201e2037c06f00d902761278173063e3f743d240878162021c7b081311ec5021e0de81a91ed101be037815502fe06340d48ed280fb37e40ca8df680df01b40588155030237e40ca8df480ab047c02a406d8146034c75a81a91d79015600d894f013e01b4043807d00aa07bc037834901d9015603680550392027c0ad809c80df056c04f8055039201b4037809d9f8209940e3813900ca031a037c09f003601540e4806d010e01f48de81ef016e027403740b7929e357c00f80a301a6063c74f409d834203bc088816d093e093c08c406f80da46f4043809f00fa015400d815b0392014408e81dd027201bc1108065013a09dc12781d5076a02dc866411d822a0142063c03d09120fec96e85ff0571015600d809f00da031c043807d237a04743d081a1042601464a7807300a2015208ec09f00da031c077810e815b046481f80ac821f071c25f407d850e043c03e8395025904062cd80f1a0ae068c3d240d3814609b40988eb2818f136447e834b018e0824866811102b61d72067c04d010f047c043806d013e006c15083f720f601ba043c06d013e00f47e083fb0bfe43340ad811f010e47040cf80d2810f) (ReplayFast.packedGroup 6 0xd244d5802b0027004c0a8801702fa3782015c17324aa0ebc06e40239bca05dc6ef401d8002047c00d81af035a044c4a7834902e64222005c0010036027c4a7800b035a045c1a7813a801700043c787a303c6006c08f800b129e00244d580230026007400b40238002047c00d809f00460d14442819300421a1a011c13b09220084883401d8036047c00087a30f42078c0058109129e26ac04f8183029238fc7168023069201341a2813b004200744c9819d0065008e00087a30f42078c00d800b0212047c4d5809f029600ac1a7815f033a008c03081fb022500ae08f80011356052c0a4814303c6006c04f83550276330c4c98023025e03ea011c02f03c6047c0ce8fcd13da1bac013848308c2051a00bceeb1bea0fbc76d40138a5e091c0de81771be5002e1298030800705840eb82a102e60fec1fb81af0bfe120412840018002064400080030f3a0452001c00303c6002c02a80d1002e0392005c00b00c6000402e81388017006c0f18b670002044400190828003000c0f1801b129e002c015801300020584011801700c647c40c2894f02fa066c74f81bf1d31005e0c2825a800300dc01580130016006c4a7800103c6047c04f80390076045c01a80168077253c4d5814b0292018c0f58197095e453c07f80d6802f00e4015800b0036005c4a7403980721e1c0704033825e00ca01cc039010600ec0f1802b0006006c4a7801304b6061c03980808077078c08f800b088e00ac19380370026006c4a7809f020a0ca430181c7035e074c3ae8417226900e60d081ec806700cc55f403783c600bc0ad402b83c6002c00d80a30eca0152009c00b0036253c0f1811f013e004c015884b20a6008c01c8037035a1a1c0614039805e32340e08ba28047078c08f800b088e1e2c19390531096006c4a78001013e04d4343804f004500de015879d038e05ac01ac00b03c6047c425801b129e07dc25281df007500ae005801b129e000c0f1802d01a2005e07481f703fa00bc0b081d701d2047c04f84a50356051c07a91d50439004e0f1811f0016111c00d894f00063b4476780131dbe0324783806303d63b9491183031dc6005c76e86e3010a3b9c0d089ec802f328401b4013823e006c4a7884b0191002e00d81e30006004c00580170122014200bc02b0016004c00d894f0002047c00b8035007201040ae879d0f16000c0f18149029600f40f38a63009a0c9c535828b0faa01c2020c039006a00ac3c580130036253c001809f008600f4020851b0275010e08f89aa8073047c4d580390083078c00080030036253c005802d009e010a01cc01b129e052401a801700260f1c00d894f03c6027c4c9812f03ce299a01ac01700561e743c587970016004c00d894f0006078c08f809f042a26ac0a48993006a04bc07d8033064e059403881630516424c559403580561e740058215013e006c4a7811f135605244c9878b0026000c0f1803901f6169c01a403980061e2c08f89ab007a03f43ce8215013e05244c984f10cc2078c00d85a50a12231c4598091007100f601e852f1eaa0604754403d9eba0604758403589e219841938165006a142446388b300720a2c0854039808607d40c3852f038500d607e810a802f00ac3ce800b0036253c000811f002e08544d581491319005e00d81e30006253c009800b005600d400b8797000600040f1801b013e03f40c08125008602941b38808802f253c0cf818503a6010c00b805d23e100d6005801b129e000c00081e3013e00d40a480d71326299455f804d09e2041c0d385ad025e2b1c28485c51182232c1c58831108a06140dc846d1ead00d600d894f0002047c0ae403381f601343ea8ace8057000c00580290036004c0f1808f006e00cc4a78185018a02f401480ef226a08a2005c0130036253c00181e30056002c0168034806f253c0c581b6806b091c01a818f016637ca01aced3037a37c2005c02b0002006c4a7811703be004c00181e30f2e00b40fb803700163b4c768820f040d002e074818f1bfe002c046402b83be000408f89ab01d2004c00d894f03c605f40c2818300561e2c01a803d0a5e059c01c8e9a807b03a40008f7300723a9201ace1d0a5e38a2015c01b129e060c0c2817d03be03a400980030002078c015803500fe00e608f89ab0292328401c805d229e013400e4035806a3a6a01cc11f1356052c650805d229e27b43ef80d6806b3a7c0bb8e988057253c08d8167030a3b9c0bb8ef880270004009801b129e045c01a811f013e00f401c802a807b078c00980350002006c4a7811703be00bc08f809f007200ee2858146807312a4834868700ae124201bc02f023e187c51086a50d06051a01ac013005a0004074801b129e000c0f1809f006a1e5c3c580370316063c6f78deb1bbe37b41e2800b034a01241088de9025e08ba005c1e3001500de009802d0036253c0f18003006a1e5c05f80e9021a09fc3c5809f013206242828037034a002a01bce29042238943dc8a0e806b02c40c4818b00fd00ae017816103ae03a408f809f01e2076a009c01b03c6024400940179d3a3a640b48e9a8027004c00180290f3a03bc0d2810e8027078c00180290f3a01c43cb81f100171eb4013400780fa37d2002c0cb1dd604c47744003800a078c08f801b013e000c0188007001606444a7821f03ed002e017816103ae))) (q (ReplayFast.packedGroup 4 0x4001918302c206440ef800b001a003c12a8a210a3202e420a8687002a02bc004400f8002078c0c881df2306034a006c00103c606440ef91830d56055c013400b823e078c0018191001600048c18015082a077c28c80d28017078c0b08003013e006c08f8001230606440eb800b001a06ac0ef84ff0bfe181435280d2801b06cc0d681b1015e1a1c00c400b83be12940c88011001a344420a81db0bf6180469685270d51002627f81aa8007078c00d80910036002c004894f0026005c00081fb013e078c01f81ef0f3600740eb87a1023e006c010800306260d147e984bd001e0674030801f1d95008609581df00c1005e00081e3023e006c04f83490006330a009c09f03c600fc0f78309004e000414387a10036044c4a78013071e005c06a8132802f078c04f8309004e064405b40138322077c0504009801600740b081d700021e6c3c787a303c6047c00d809f002e26ac24d81ef0216253c1af80090042004c127907103b6433409e8065027230c200bc01b129e002c000879b0f1e1e8c0f1811f0036027c0048017022607ec0178345097a008c01589a8805f26ac094802b0046041c4c0875912e5008e011820f037a3ab2015c02b1d6a37841f78ea88057062472285051c59005e000878f0f46078c004800b005e05840eb811f0036) (q (ReplayFast.packedGroup 2 0x43c780030f4602d401487a1023e006c04f800701a2002c07281c701c2045409a89ab02920034089804903f6074c25d8129025e38ec71a87b9045500366618024801700043d1800303c6001c068801b03c9001e00180010f46078c02a4005800a001a004c111000600043d080e08007027c00d811f03c6) (ReplayFast.packedGroup 1 0x1b129e002c00180010f46078c08f809f005a00241a59073000e01b40be80048017078c00d809103c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41259 : (runProg 6 (evenMask 217) (s41259,get4 s41259 0) p41259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [12, 60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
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
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h62 h72 h80 h84 h103 h108 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z3985 u8 8) u20 20) u72 72) u84 84)
  have u81 := (R (R (R (R Z3986 u8 8) u20 20) u72 72) u84 84)
  have u33 := (R (R (R (R Z3987 u8 8) u20 20) u72 72) u84 84)
  have u97 := (R (R (R (R Z3988 u8 8) u20 20) u72 72) u84 84)
  have good : Claims4 f s41259 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3321,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z4862 u8 8) u72 72),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1774,Z6080,Z1774,Z1774⟩,⟨(R u113 Z2511 113),Z6777,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3578,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1186,Z5092,Z1186,Z1186⟩,⟨Z1951,Z6252,Z1951,Z1951⟩,⟨(R u113 Z2708 113),Z7158,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z465,Z3813,Z465,Z465⟩,⟨Z1368,(R (R Z5353 u20 20) u84 84),Z1368,Z1368⟩,⟨Z2136,Z6458,Z2136,Z2136⟩,⟨Z2868,Z7493,Z2868,Z2868⟩⟩,⟨⟨Z568,(R (R Z4767 u8 8) u72 72),Z568,Z568⟩,⟨(R u29 Z1505 29),Z5760,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2314 109),Z6612,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7740,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3372,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z984 u81 81) u84 84),Z4925,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1825,Z6120,Z1825,Z1825⟩,⟨(R u113 Z2550 113),Z6833,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z244,Z3641,Z244,Z244⟩,⟨(R Z1223 u20 20),(R (R Z5199 u20 20) u84 84),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1975,Z6350,Z1975,Z1975⟩,⟨Z2773,Z7243,Z2773,Z2773⟩⟩,⟨⟨Z495,Z3854,Z495,Z495⟩,⟨Z1407,(R (R Z5383 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u108 Z2178 108),Z6494,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2885,Z7570,Z2885,Z2885⟩⟩,⟨⟨(R u108 Z611 108),(R (R (R (R Z4787 u8 8) u20 20) u72 72) u84 84),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1564 29),Z5966,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6668,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7775,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3454,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1116,Z4979,Z1116,Z1116⟩,⟨(R u108 Z1853 108),Z6162,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2587 49),Z6851,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3707,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1281 93),Z5261,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2025 103),Z6386,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2816 103),Z7278,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z511,Z3882,Z511,Z511⟩,⟨Z1440,Z5464,Z1440,Z1440⟩,⟨(R u108 Z2223 108),Z6536,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u62 Z2953 62),Z7661,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4809 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u16 Z1623 16),Z6006,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2385 45),Z6704,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3237 u61 61),Z7844,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3505,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1145,Z5058,Z1145,Z1145⟩,⟨(R u109 Z1905 109),Z6204,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2628,Z6875,Z2628,Z2628⟩⟩,⟨⟨Z343,Z3761,Z343,Z343⟩,⟨Z1335,(R (R Z5328 u20 20) u84 84),Z1335,Z1335⟩,⟨(R u103 Z2061 103),Z6426,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2845,Z7357,Z2845,Z2845⟩⟩,⟨⟨Z545,(R (R Z4745 u8 8) u72 72),Z545,Z545⟩,⟨(R u93 Z1486 93),Z5597,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 Z2279 108),Z6572,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R Z3022 u60 60),Z7697,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4837 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1730,Z6040,Z1730,Z1730⟩,⟨(R Z2456 u44 44),Z6755,(R Z2456 u44 44),(R Z2456 u44 44)⟩,(R u62 Z3280 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3326,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z934 u81 81),(R (R Z4872 u8 8) u72 72),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u103 Z1796 103),Z6088,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2522,Z6804,Z2522,Z2522⟩⟩,⟨⟨(R Z189 u72 72),Z3586,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1193,Z5116,Z1193,Z1193⟩,⟨Z1957,Z6260,Z1957,Z1957⟩,⟨Z2734,Z7180,Z2734,Z2734⟩⟩,⟨⟨Z475,Z3823,Z475,Z475⟩,⟨Z1380,(R (R Z5359 u20 20) u84 84),Z1380,Z1380⟩,⟨(R Z2158 u44 44),Z6470,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2872,Z7526,Z2872,Z2872⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4771 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5801,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2318 109),Z6620,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3085 124),Z7745,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3382,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,(R (R Z4940 u20 20) u84 84),Z1042,Z1042⟩,⟨Z1834,Z6130,Z1834,Z1834⟩,⟨(R u113 Z2554 113),Z6837,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z267,Z3647,Z267,Z267⟩,⟨Z1229,Z5213,Z1229,Z1229⟩,⟨(R u103 Z2007 103),Z6358,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2783,Z7248,Z2783,Z2783⟩⟩,⟨⟨Z499,Z3861,Z499,Z499⟩,⟨Z1411,(R (R Z5404 u20 20) u84 84),Z1411,Z1411⟩,⟨Z2187,Z6502,Z2187,Z2187⟩,⟨Z2889,Z7618,Z2889,Z2889⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R (R Z4792 u8 8) u20 20) u72 72) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1569 29),Z5978,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2336 45),Z6678,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7786,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1124,Z4985,Z1124,Z1124⟩,⟨Z1857,Z6178,Z1857,Z1857⟩,⟨(R u49 Z2591 49),Z6855,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3713,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1293 93),Z5273,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2029 103),Z6396,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2821 103),Z7289,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z519,Z3886,Z519,Z519⟩,⟨(R u124 Z1446 124),Z5476,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2231,Z6548,Z2231,Z2231⟩,⟨(R u124 Z2987 124),Z7673,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z724,(R (R Z4815 u8 8) u72 72),Z724,Z724⟩,⟨Z1628,Z6014,Z1628,Z1628⟩,⟨(R u45 Z2398 45),Z6726,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3531,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1154,Z5067,Z1154,Z1154⟩,⟨Z1924,Z6216,Z1924,Z1924⟩,⟨(R (R Z2652 u20 20) u60 60),Z6883,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z347 u72 72),Z3767,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1348,(R (R Z5336 u20 20) u84 84),Z1348,Z1348⟩,⟨Z2070,Z6434,Z2070,Z2070⟩,⟨Z2850,Z7362,Z2850,Z2850⟩⟩,⟨⟨Z555,(R (R Z4751 u8 8) u72 72),Z555,Z555⟩,⟨(R u93 Z1490 93),Z5618,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2283 108),Z6582,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u124 Z3028 124),Z7706,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4842 u8 8) u72 72),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1736 u33 33),Z6052,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u108 Z2478 108),Z6760,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z4890 u8 8) u72 72),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u103 Z1808 103),Z6096,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2526 49),Z6820,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3596,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1198,Z5148,Z1198,Z1198⟩,⟨Z1966,Z6272,Z1966,Z1966⟩,⟨(R u62 Z2748 62),Z7203,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z482,Z3830,Z482,Z482⟩,⟨Z1391,(R (R Z5369 u20 20) u84 84),Z1391,Z1391⟩,⟨(R u108 Z2165 108),Z6478,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2876,Z7541,Z2876,Z2876⟩⟩,⟨⟨Z593,(R (R Z4775 u8 8) u72 72),Z593,Z593⟩,⟨(R u93 Z1529 93),Z5865,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2322 109),Z6628,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3089 124),Z7755,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3403,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),(R (R Z4947 u20 20) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1845,Z6138,Z1845,Z1845⟩,⟨(R u113 Z2558 113),Z6842,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3653,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5236,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u103 Z2013 103),Z6366,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2787,Z7255,Z2787,Z2787⟩⟩,⟨⟨Z503,Z3874,Z503,Z503⟩,⟨Z1416,Z5418,Z1416,Z1416⟩,⟨(R Z2210 u44 44),Z6514,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u49 Z2907 49),Z7637,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R (R Z4798 u8 8) u20 20) u72 72) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1583 93),Z5986,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2356 109),Z6684,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u62 (R Z3181 u61 61) 62),Z7804,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3491,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1134,Z5005,Z1134,Z1134⟩,⟨(R u108 Z1862 108),Z6186,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2605 113),Z6861,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3719,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1309,Z5298,Z1309,Z1309⟩,⟨Z2044,Z6404,Z2044,Z2044⟩,⟨(R u103 Z2830 103),Z7343,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z528,(R (R Z4736 u8 8) u72 72),Z528,Z528⟩,⟨(R u124 Z1455 124),Z5521,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u108 Z2270 108),Z6556,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3011,Z7680,Z3011,Z3011⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4822 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1654,Z6022,Z1654,Z1654⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6739,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R u62 Z3266 62)⟩⟩,⟨⟨⟨Z139,Z3546,Z139,Z139⟩,⟨Z1165,(R (R Z5078 u20 20) u84 84),Z1165,Z1165⟩,⟨Z1936,Z6228,Z1936,Z1936⟩,⟨Z2660,Z6974,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z434 65),Z3774,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1354,(R (R Z5342 u20 20) u84 84),Z1354,Z1354⟩,⟨(R u45 Z2084 45),Z6442,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2855,Z7371,Z2855,Z2855⟩⟩,⟨⟨Z560,(R (R Z4755 u8 8) u72 72),Z560,Z560⟩,⟨(R u93 Z1494 93),Z5654,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6590,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R u124 Z3032 124),Z7725,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z883,(R (R Z4849 u8 8) u72 72),Z883,Z883⟩,⟨Z1755,Z6060,Z1755,Z1755⟩,⟨(R u49 Z2492 49),Z6768,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3353,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z979,Z4908,Z979,Z979⟩,⟨Z1819,Z6106,Z1819,Z1819⟩,⟨(R u49 Z2530 49),Z6828,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3632,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1205,(R (R Z5193 u20 20) u84 84),Z1205,Z1205⟩,⟨Z1971,Z6280,Z1971,Z1971⟩,⟨Z2757,Z7238,Z2757,Z2757⟩⟩,⟨⟨Z488,Z3848,Z488,Z488⟩,⟨Z1396,(R (R Z5376 u20 20) u84 84),Z1396,Z1396⟩,⟨(R u108 Z2173 108),Z6486,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2880,Z7545,Z2880,Z2880⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4783 u8 8) u72 72),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1552 u126 126),Z5958,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2326 109),Z6660,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3093 124),Z7770,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3424,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1107,Z4955,Z1107,Z1107⟩,⟨(R u108 Z1849 108),Z6150,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2577 49),Z6846,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z291,Z3677,Z291,Z291⟩,⟨(R (R Z1252 u72 72) u84 84),Z5249,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u103 Z2021 103),Z6378,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2808 u39 39),Z7263,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z507,Z3878,Z507,Z507⟩,⟨(R Z1436 u60 60),Z5436,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u108 Z2218 108),Z6524,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u113 Z2934 113),Z7646,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z696,(R (R Z4802 u8 8) u72 72),Z696,Z696⟩,⟨(R u93 Z1593 93),Z5994,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2362 109),Z6694,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3216,Z7810,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3498,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1140,Z5042,Z1140,Z1140⟩,⟨Z1871,Z6196,Z1871,Z1871⟩,⟨(R u113 Z2615 113),Z6871,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3738,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1322,(R (R Z5314 u20 20) u84 84),Z1322,Z1322⟩,⟨(R (R Z2055 u8 8) u39 39),Z6414,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2841,Z7352,Z2841,Z2841⟩⟩,⟨⟨Z537,(R (R Z4740 u8 8) u72 72),Z537,Z537⟩,⟨(R u29 Z1474 29),Z5583,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6564,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3018,Z7691,Z3018,Z3018⟩⟩,⟨⟨Z776,(R (R Z4828 u8 8) u72 72),Z776,Z776⟩,⟨(R Z1658 u80 80),Z6030,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6750,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3273⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3566,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1179,(R (R Z5084 u20 20) u84 84),Z1179,Z1179⟩,⟨Z1946,Z6242,Z1946,Z1946⟩,⟨(R Z2677 u84 84),Z7087,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z447 65),Z3797,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1358,(R (R Z5347 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u109 Z2121 109),Z6450,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2859,Z7387,Z2859,Z2859⟩⟩,⟨⟨Z564,(R (R Z4759 u8 8) u72 72),Z564,Z564⟩,⟨(R u93 Z1498 93),Z5724,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2306 45),Z6600,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3038,Z7736,Z3038,Z3038⟩⟩,⟨⟨Z926,(R (R Z4855 u8 8) u72 72),Z926,Z926⟩,⟨(R Z1761 u97 97),Z6068,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6773,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3323,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z4864 u8 8) u72 72),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6082,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2512 113),Z6778,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z176,Z3581,Z176,Z176⟩,⟨Z1187,Z5093,Z1187,Z1187⟩,⟨Z1953,Z6254,Z1953,Z1953⟩,⟨(R u113 Z2713 113),Z7165,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z466,Z3818,Z466,Z466⟩,⟨Z1369,(R (R Z5354 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2144,Z6460,Z2144,Z2144⟩,⟨Z2869,Z7504,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z570 16),(R (R (R (R Z4768 u8 8) u20 20) u72 72) u84 84),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1506 29),Z5775,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2315 109),Z6614,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3082 124),Z7742,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3373,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z985 u81 81) u84 84),Z4926,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1828,Z6122,Z1828,Z1828⟩,⟨(R u113 Z2551 113),Z6834,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,Z3642,Z247,Z247⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z5203 u20 20) u84 84),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z1976,Z6352,Z1976,Z1976⟩,⟨Z2776,Z7245,Z2776,Z2776⟩⟩,⟨⟨Z496,Z3855,Z496,Z496⟩,⟨Z1408,(R (R Z5384 u20 20) u84 84),Z1408,Z1408⟩,⟨Z2179,Z6496,Z2179,Z2179⟩,⟨Z2886,Z7573,Z2886,Z2886⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R (R Z4788 u8 8) u20 20) u72 72) u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1565 29),Z5968,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2333 45),Z6672,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7782,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3456,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1117,Z4980,Z1117,Z1117⟩,⟨Z1854,Z6164,Z1854,Z1854⟩,⟨(R u49 Z2588 49),Z6852,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3708,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1286 93),Z5262,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2026 103),Z6390,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2817,Z7281,Z2817,Z2817⟩⟩,⟨⟨Z512,Z3883,Z512,Z512⟩,⟨Z1442,Z5466,Z1442,Z1442⟩,⟨(R u108 Z2224 108),Z6538,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u62 Z2965 62),Z7662,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4812 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1624,Z6008,Z1624,Z1624⟩,⟨(R u45 Z2386 45),Z6708,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3242,Z7846,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3506,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1146,Z5061,Z1146,Z1146⟩,⟨(R u109 Z1906 109),Z6210,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2649 u60 60),Z6876,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u103 Z344 103),Z3762,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1341,(R (R Z5330 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u103 Z2062 103),Z6428,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2846,Z7358,Z2846,Z2846⟩⟩,⟨⟨Z548,(R (R Z4746 u8 8) u72 72),Z548,Z548⟩,⟨(R u93 Z1487 93),Z5601,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6577,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R Z3023 u60 60),Z7699,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4838 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1733 u33 33),Z6046,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u108 Z2466 108),Z6756,(R u108 Z2466 108),(R u108 Z2466 108)⟩,(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3327,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z936,(R (R Z4875 u8 8) u72 72),Z936,Z936⟩,⟨(R u103 Z1797 103),Z6090,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2523 49),Z6813,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3589,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1194,Z5118,Z1194,Z1194⟩,⟨Z1961,Z6262,Z1961,Z1961⟩,⟨(R u62 Z2736 62),Z7182,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z476,Z3825,Z476,Z476⟩,⟨Z1383,(R (R Z5363 u20 20) u84 84),Z1383,Z1383⟩,⟨(R Z2159 u44 44),Z6472,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2873,Z7531,Z2873,Z2873⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4772 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5806,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2319 109),Z6622,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7746,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3384,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1044 29),(R (R Z4941 u20 20) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,Z6132,Z1837,Z1837⟩,⟨(R u113 Z2555 113),Z6838,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3649,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1231,Z5218,Z1231,Z1231⟩,⟨(R u103 Z2008 103),Z6360,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2784 u126 126),Z7249,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z500,Z3866,Z500,Z500⟩,⟨Z1412,(R (R Z5408 u20 20) u84 84),Z1412,Z1412⟩,⟨Z2189,Z6504,Z2189,Z2189⟩,⟨Z2891,Z7625,Z2891,Z2891⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R (R Z4793 u8 8) u20 20) u72 72) u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1580 93),Z5980,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6680,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7789,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3471,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1127,Z4992,Z1127,Z1127⟩,⟨(R u108 Z1858 108),Z6180,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2602 113),Z6857,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,Z3715,Z300,Z300⟩,⟨(R u93 Z1299 93),Z5279,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2030,Z6398,Z2030,Z2030⟩,⟨Z2822,Z7291,Z2822,Z2822⟩⟩,⟨⟨Z522,(R (R Z4733 u8 8) u72 72),Z522,Z522⟩,⟨(R u124 Z1449 124),Z5480,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2235,Z6550,Z2235,Z2235⟩,⟨(R u124 Z2988 124),Z7674,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4816 u8 8) u72 72),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1641,Z6016,Z1641,Z1641⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6729,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3533,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1155,Z5072,Z1155,Z1155⟩,⟨Z1925,Z6218,Z1925,Z1925⟩,⟨(R (R Z2653 u20 20) u60 60),Z6905,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z406,Z3769,Z406,Z406⟩,⟨Z1349,(R (R Z5339 u20 20) u84 84),Z1349,Z1349⟩,⟨Z2073,Z6436,Z2073,Z2073⟩,⟨Z2851,Z7364,Z2851,Z2851⟩⟩,⟨⟨Z556,(R (R (R (R Z4752 u8 8) u20 20) u72 72) u84 84),Z556,Z556⟩,⟨(R u93 Z1491 93),Z5624,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6584,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 Z3029 124),Z7707,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4843 u8 8) u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1749,Z6054,Z1749,Z1749⟩,⟨(R Z2485 u80 80),Z6761,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z4894 u8 8) u72 72),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u103 Z1809 103),Z6098,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2527 49),Z6821,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z194,Z3613,Z194,Z194⟩,⟨Z1200,Z5158,Z1200,Z1200⟩,⟨Z1967,Z6274,Z1967,Z1967⟩,⟨(R u62 Z2749 62),Z7207,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z483,Z3842,Z483,Z483⟩,⟨Z1392,(R (R Z5372 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u108 Z2166 108),Z6480,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2877,Z7542,Z2877,Z2877⟩⟩,⟨⟨Z594,(R (R Z4777 u8 8) u72 72),Z594,Z594⟩,⟨(R u93 Z1531 93),Z5934,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2323 109),Z6654,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z7757,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3417,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),(R (R Z4948 u20 20) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1846 108),Z6140,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2574,Z6843,Z2574,Z2574⟩⟩,⟨⟨Z281,Z3656,Z281,Z281⟩,⟨(R Z1249 u84 84),Z5238,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u103 Z2015 103),Z6368,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2789,Z7257,Z2789,Z2789⟩⟩,⟨⟨Z504,Z3875,Z504,Z504⟩,⟨Z1419,Z5421,Z1419,Z1419⟩,⟨(R Z2211 u44 44),Z6516,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2921 113),Z7638,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4799 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1590 93),Z5988,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2357 109),Z6688,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u62 (R Z3182 u61 61) 62),Z7806,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3493,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1135,Z5008,Z1135,Z1135⟩,⟨Z1863,Z6188,Z1863,Z1863⟩,⟨(R u113 Z2612 113),Z6862,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3722,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1317,Z5302,Z1317,Z1317⟩,⟨Z2047,Z6408,Z2047,Z2047⟩,⟨(R u103 Z2833 103),Z7344,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z531,(R (R Z4737 u8 8) u72 72),Z531,Z531⟩,⟨(R u124 Z1458 124),Z5523,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6558,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3012,Z7681,Z3012,Z3012⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4825 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1655 u80 80),Z6024,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2420 109),Z6742,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u62 Z3267 62)⟩⟩,⟨⟨⟨Z141,Z3547,Z141,Z141⟩,⟨Z1167,(R (R Z5079 u20 20) u84 84),Z1167,Z1167⟩,⟨Z1937,Z6232,Z1937,Z1937⟩,⟨(R u124 Z2662 124),Z7011,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3793,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,(R (R Z5343 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u109 Z2110 109),Z6444,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2856,Z7372,Z2856,Z2856⟩⟩,⟨⟨Z561,(R (R Z4756 u8 8) u72 72),Z561,Z561⟩,⟨(R u93 Z1495 93),Z5674,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u108 Z2290 108),Z6592,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u124 Z3034 124),Z7732,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z4850 u8 8) u72 72),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1756,Z6062,Z1756,Z1756⟩,⟨(R u49 Z2495 49),Z6769,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3355,Z35,Z35⟩,⟨Z980,Z4910,Z980,Z980⟩,⟨Z1821,Z6108,Z1821,Z1821⟩,⟨(R u49 Z2531 49),Z6829,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3633,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1210,(R (R Z5194 u20 20) u84 84),Z1210,Z1210⟩,⟨Z1972,Z6286,Z1972,Z1972⟩,⟨Z2763,Z7239,Z2763,Z2763⟩⟩,⟨⟨Z489,Z3850,Z489,Z489⟩,⟨Z1400,(R (R Z5377 u20 20) u84 84),Z1400,Z1400⟩,⟨(R u108 Z2175 108),Z6488,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2881,Z7552,Z2881,Z2881⟩⟩,⟨⟨Z605,(R (R (R (R Z4784 u8 8) u20 20) u72 72) u84 84),Z605,Z605⟩,⟨(R u29 Z1554 29),Z5960,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2328 109),Z6662,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7771,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3427,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,Z4956,Z1108,Z1108⟩,⟨Z1850,Z6152,Z1850,Z1850⟩,⟨(R u49 Z2578 49),Z6847,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z292,Z3689,Z292,Z292⟩,⟨(R (R Z1253 u72 72) u84 84),Z5254,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u103 Z2022 103),Z6380,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2810 u39 39),Z7264,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z508,Z3879,Z508,Z508⟩,⟨(R (R Z1437 u20 20) u60 60),Z5438,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u108 Z2219 108),Z6528,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2942,Z7651,Z2942,Z2942⟩⟩,⟨⟨Z714,(R (R Z4803 u8 8) u72 72),Z714,Z714⟩,⟨(R u93 Z1594 93),Z5996,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2364 109),Z6696,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3228,Z7833,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3500,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1142,Z5046,Z1142,Z1142⟩,⟨(R u45 Z1879 45),Z6198,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2616 113),Z6872,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z340,Z3756,Z340,Z340⟩,⟨Z1323,(R (R Z5317 u20 20) u84 84),Z1323,Z1323⟩,⟨(R u103 Z2057 103),Z6416,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2842,Z7353,Z2842,Z2842⟩⟩,⟨⟨Z539,(R (R Z4741 u8 8) u72 72),Z539,Z539⟩,⟨(R (R u29 Z1483 29) u61 61),Z5591,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u108 Z2275 108),Z6566,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3019,Z7692,Z3019,Z3019⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4829 u8 8) u72 72),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1712,Z6034,Z1712,Z1712⟩,⟨(R u109 Z2424 109),Z6752,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3274⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3569,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1180,(R (R Z5087 u20 20) u84 84),Z1180,Z1180⟩,⟨Z1947,Z6244,Z1947,Z1947⟩,⟨Z2681,Z7128,Z2681,Z2681⟩⟩,⟨⟨Z455,Z3799,Z455,Z455⟩,⟨Z1359,(R (R Z5348 u20 20) u84 84),Z1359,Z1359⟩,⟨(R u109 Z2122 109),Z6452,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2860,Z7390,Z2860,Z2860⟩⟩,⟨⟨Z565,(R (R Z4761 u8 8) u72 72),Z565,Z565⟩,⟨(R u93 Z1499 93),Z5737,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2308 45),Z6606,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3051,Z7737,Z3051,Z3051⟩⟩,⟨⟨Z927,(R (R Z4858 u8 8) u72 72),Z927,Z927⟩,⟨(R Z1762 u97 97),Z6070,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2506 113),Z6774,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3324,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z4867 u8 8) u72 72),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1789 u33 33),Z6084,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2515 113),Z6798,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z182,Z3582,Z182,Z182⟩,⟨Z1190,Z5098,Z1190,Z1190⟩,⟨Z1954,Z6256,Z1954,Z1954⟩,⟨(R u113 Z2720 113),Z7177,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z471,Z3820,Z471,Z471⟩,⟨Z1370,(R (R Z5357 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2156,Z6462,Z2156,Z2156⟩,⟨Z2870,Z7514,Z2870,Z2870⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4769 u8 8) u72 72),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5779,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2316 109),Z6616,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3083 124),Z7743,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3375,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z986 u81 81) u84 84),Z4932,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1830,Z6124,Z1830,Z1830⟩,⟨(R u113 Z2552 113),Z6835,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z255,Z3644,Z255,Z255⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z5204 u20 20) u84 84),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u103 Z2004 103),Z6354,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2781 u126 126),Z7246,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z497,Z3856,Z497,Z497⟩,⟨Z1409,(R (R Z5386 u20 20) u84 84),Z1409,Z1409⟩,⟨Z2180,Z6498,Z2180,Z2180⟩,⟨Z2887,Z7587,Z2887,Z2887⟩⟩,⟨⟨Z618,(R (R (R (R Z4789 u8 8) u20 20) u72 72) u84 84),Z618,Z618⟩,⟨(R u29 Z1566 29),Z5974,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2334 45),Z6674,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3100 124),Z7784,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨Z87,Z3458,Z87,Z87⟩,⟨Z1119,Z4981,Z1119,Z1119⟩,⟨(R u108 Z1855 108),Z6168,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2589 49),Z6853,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3710,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1287 93),Z5264,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2027 103),Z6392,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2819 103),Z7285,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z513,Z3884,Z513,Z513⟩,⟨(R u124 Z1443 124),Z5469,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2225 108),Z6540,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z2970 u60 60),Z7663,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4813 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u16 Z1625 16),Z6010,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u45 Z2394 45),Z6712,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3258,Z7848,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3527,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1147,Z5062,Z1147,Z1147⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6212,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6877,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z345 103),Z3763,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1344,(R (R Z5331 u20 20) u84 84),Z1344,Z1344⟩,⟨(R u103 Z2064 103),Z6430,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2847,Z7360,Z2847,Z2847⟩⟩,⟨⟨Z550,(R (R Z4747 u8 8) u72 72),Z550,Z550⟩,⟨(R u93 Z1488 93),Z5608,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 Z2281 108),Z6578,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R Z3024 u60 60),Z7700,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4839 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1734 u33 33),Z6048,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u108 Z2467 108),Z6758,(R u108 Z2467 108),(R u108 Z2467 108)⟩,(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z954,(R (R Z4885 u8 8) u72 72),Z954,Z954⟩,⟨(R u103 Z1798 103),Z6092,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2524 49),Z6818,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3591,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1195,Z5141,Z1195,Z1195⟩,⟨Z1962,Z6264,Z1962,Z1962⟩,⟨(R u62 Z2742 62),Z7183,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z478,Z3826,Z478,Z478⟩,⟨Z1386,(R (R Z5364 u20 20) u84 84),Z1386,Z1386⟩,⟨(R Z2162 u44 44),Z6474,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2874,Z7534,Z2874,Z2874⟩⟩,⟨⟨Z579,(R (R Z4773 u8 8) u72 72),Z579,Z579⟩,⟨(R u93 Z1527 93),Z5813,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2320 109),Z6624,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3087 124),Z7747,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3385,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),(R (R Z4942 u20 20) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1840 u44 44),Z6134,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2556 113),Z6839,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3651,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1236,Z5223,Z1236,Z1236⟩,⟨(R u103 Z2009 103),Z6362,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2785 u126 126),Z7251,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z501,Z3868,Z501,Z501⟩,⟨Z1413,(R (R Z5411 u20 20) u84 84),Z1413,Z1413⟩,⟨Z2203,Z6510,Z2203,Z2203⟩,⟨Z2892,Z7634,Z2892,Z2892⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R (R Z4794 u8 8) u20 20) u72 72) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1581 93),Z5982,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2338 45),Z6681,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u62 Z3169 62),Z7796,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1132,Z5001,Z1132,Z1132⟩,⟨(R u108 Z1859 108),Z6182,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2603 113),Z6858,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z314,Z3716,Z314,Z314⟩,⟨(R Z1304 u81 81),Z5281,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2041,Z6400,Z2041,Z2041⟩,⟨(R u103 Z2823 103),Z7312,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z524,(R (R Z4734 u8 8) u72 72),Z524,Z524⟩,⟨Z1451,Z5505,Z1451,Z1451⟩,⟨Z2241,Z6552,Z2241,Z2241⟩,⟨(R Z2997 u126 126),Z7678,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z750,(R (R Z4817 u8 8) u72 72),Z750,Z750⟩,⟨Z1650,Z6018,Z1650,Z1650⟩,⟨(R u109 Z2411 109),Z6731,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3540,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1158,(R (R Z5075 u20 20) u84 84),Z1158,Z1158⟩,⟨Z1928,Z6220,Z1928,Z1928⟩,⟨(R (R Z2654 u20 20) u60 60),Z6912,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z3771,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1350,(R (R Z5340 u20 20) u84 84),Z1350,Z1350⟩,⟨(R Z2082 u72 72),Z6438,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2852,Z7365,Z2852,Z2852⟩⟩,⟨⟨Z557,(R (R Z4753 u8 8) u72 72),Z557,Z557⟩,⟨(R u93 Z1492 93),Z5637,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6586,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 Z3030 124),Z7718,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4845 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1750,Z6056,Z1750,Z1750⟩,⟨(R u49 Z2490 49),Z6762,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z4900 u8 8) u72 72),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1815 u97 97),Z6100,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2528 49),Z6823,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3615,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1201,Z5161,Z1201,Z1201⟩,⟨Z1968,Z6276,Z1968,Z1968⟩,⟨Z2750,Z7227,Z2750,Z2750⟩⟩,⟨⟨Z485,Z3843,Z485,Z485⟩,⟨Z1394,(R (R Z5373 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2170,Z6482,Z2170,Z2170⟩,⟨Z2878,Z7543,Z2878,Z2878⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4779 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1532 93),Z5954,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2324 109),Z6656,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3091 124),Z7758,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3418,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1091 u81 81),(R (R Z4951 u20 20) u84 84),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1847,Z6146,Z1847,Z1847⟩,⟨Z2575,Z6844,Z2575,Z2575⟩⟩,⟨⟨Z282,Z3672,Z282,Z282⟩,⟨(R (R Z1250 u72 72) u84 84),Z5247,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u103 Z2016 103),Z6370,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2792,Z7259,Z2792,Z2792⟩⟩,⟨⟨Z505,Z3876,Z505,Z505⟩,⟨Z1425,Z5432,Z1425,Z1425⟩,⟨(R Z2212 u44 44),Z6518,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2927 113),Z7643,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z671,(R (R Z4800 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1591 93),Z5990,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2359 109),Z6690,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7808,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3495,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1137,Z5011,Z1137,Z1137⟩,⟨(R u108 Z1864 108),Z6192,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2613 113),Z6869,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3733,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1318,Z5309,Z1318,Z1318⟩,⟨(R (R Z2052 u8 8) u39 39),Z6410,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2835,Z7345,Z2835,Z2835⟩⟩,⟨⟨Z533,(R (R Z4738 u8 8) u72 72),Z533,Z533⟩,⟨(R Z1460 u84 84),Z5526,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u108 Z2272 108),Z6560,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3015,Z7688,Z3015,Z3015⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4826 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1656 u80 80),Z6026,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 Z2421 109),Z6743,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u62 Z3268 62)⟩⟩,⟨⟨⟨Z150,Z3550,Z150,Z150⟩,⟨Z1172,(R (R Z5081 u20 20) u84 84),Z1172,Z1172⟩,⟨Z1940,Z6238,Z1940,Z1940⟩,⟨(R u124 Z2665 124),Z7022,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3794,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,(R (R Z5345 u20 20) u84 84),Z1356,Z1356⟩,⟨(R u109 Z2115 109),Z6446,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2857,Z7383,Z2857,Z2857⟩⟩,⟨⟨Z562,(R (R Z4757 u8 8) u72 72),Z562,Z562⟩,⟨(R u93 Z1496 93),Z5713,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2299 45),Z6594,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3035 124),Z7733,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z4852 u8 8) u72 72),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1759 u97 97),Z6064,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2496 49),Z6770,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3357,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z982,Z4920,Z982,Z982⟩,⟨Z1822,Z6114,Z1822,Z1822⟩,⟨(R u49 Z2532 49),Z6830,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3635,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1216,(R (R Z5196 u20 20) u84 84),Z1216,Z1216⟩,⟨Z1973,Z6288,Z1973,Z1973⟩,⟨Z2764,Z7240,Z2764,Z2764⟩⟩,⟨⟨Z491,Z3852,Z491,Z491⟩,⟨Z1402,(R (R Z5378 u20 20) u84 84),Z1402,Z1402⟩,⟨(R u108 Z2176 108),Z6490,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2882,Z7553,Z2882,Z2882⟩⟩,⟨⟨(R u108 Z606 108),(R (R (R (R Z4785 u8 8) u20 20) u72 72) u84 84),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1555 29),Z5962,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2330 45),Z6664,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7773,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3428,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1111,Z4957,Z1111,Z1111⟩,⟨Z1851,Z6154,Z1851,Z1851⟩,⟨(R u49 Z2579 49),Z6848,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z293,Z3690,Z293,Z293⟩,⟨Z1254,Z5257,Z1254,Z1254⟩,⟨(R u103 Z2023 103),Z6382,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2811 u39 39),Z7266,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z509,Z3880,Z509,Z509⟩,⟨(R (R Z1438 u20 20) u60 60),Z5443,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u108 Z2220 108),Z6532,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2946,Z7654,Z2946,Z2946⟩⟩,⟨⟨Z715,(R (R Z4804 u8 8) u72 72),Z715,Z715⟩,⟨(R u93 Z1595 93),Z5998,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2381 u126 126),Z6698,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨(R Z3234 u61 61),Z7834,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3501,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1143,Z5053,Z1143,Z1143⟩,⟨(R u45 Z1880 45),Z6200,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2617 113),Z6873,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3758,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1327,(R (R Z5318 u20 20) u84 84),Z1327,Z1327⟩,⟨(R u103 Z2058 103),Z6418,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2843,Z7354,Z2843,Z2843⟩⟩,⟨⟨Z543,(R (R Z4742 u8 8) u72 72),Z543,Z543⟩,⟨(R u93 Z1484 93),Z5592,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6568,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R Z3020 u60 60),Z7695,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4831 u8 8) u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1723,Z6036,Z1723,Z1723⟩,⟨Z2435,Z6753,Z2435,Z2435⟩,(R u62 Z3278 62)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3570,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1181,Z5089,Z1181,Z1181⟩,⟨Z1948,Z6246,Z1948,Z1948⟩,⟨(R u49 Z2682 49),Z7131,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z459,Z3800,Z459,Z459⟩,⟨Z1360,(R (R Z5351 u20 20) u84 84),Z1360,Z1360⟩,⟨(R u109 Z2128 109),Z6454,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2864,Z7391,Z2864,Z2864⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4763 u8 8) u72 72),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1502 29),Z5742,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6608,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u124 Z3079 124),Z7738,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z928,(R (R Z4859 u8 8) u72 72),Z928,Z928⟩,⟨(R Z1763 u97 97),Z6072,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2507 113),Z6775,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3325,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z4869 u8 8) u72 72),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6086,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6801,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3585,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1192,Z5115,Z1192,Z1192⟩,⟨Z1956,Z6258,Z1956,Z1956⟩,⟨Z2731,Z7179,Z2731,Z2731⟩⟩,⟨⟨Z472,Z3821,Z472,Z472⟩,⟨Z1374,(R (R Z5358 u20 20) u84 84),Z1374,Z1374⟩,⟨(R Z2157 u44 44),Z6464,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2871,Z7523,Z2871,Z2871⟩⟩,⟨⟨Z573,(R (R Z4770 u8 8) u72 72),Z573,Z573⟩,⟨(R u29 Z1508 29),Z5785,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2317 109),Z6618,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7744,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3376,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z988 u81 81),(R (R Z4939 u20 20) u84 84),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1831,Z6126,Z1831,Z1831⟩,⟨(R u113 Z2553 113),Z6836,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z256,Z3645,Z256,Z256⟩,⟨(R (R Z1227 u8 8) u20 20),Z5211,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u103 Z2006 103),Z6356,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2782 u126 126),Z7247,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z498,Z3857,Z498,Z498⟩,⟨Z1410,(R (R Z5389 u20 20) u84 84),Z1410,Z1410⟩,⟨Z2182,Z6500,Z2182,Z2182⟩,⟨Z2888,Z7607,Z2888,Z2888⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R (R Z4790 u8 8) u20 20) u72 72) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1568 29),Z5976,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6676,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7785,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3460,Z88,Z88⟩,⟨Z1122,Z4984,Z1122,Z1122⟩,⟨Z1856,Z6170,Z1856,Z1856⟩,⟨(R u49 Z2590 49),Z6854,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z298,Z3712,Z298,Z298⟩,⟨(R u93 Z1292 93),Z5267,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2028 103),Z6394,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2820,Z7286,Z2820,Z2820⟩⟩,⟨⟨Z518,Z3885,Z518,Z518⟩,⟨Z1445,Z5472,Z1445,Z1445⟩,⟨Z2230,Z6546,Z2230,Z2230⟩,⟨(R u124 Z2976 124),Z7665,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z722,(R (R Z4814 u8 8) u72 72),Z722,Z722⟩,⟨(R u16 Z1626 16),Z6012,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u45 Z2395 45),Z6714,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3528,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,Z5064,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6214,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2651 u20 20),Z6880,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u103 Z346 103),Z3765,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1347,(R (R Z5334 u20 20) u84 84),Z1347,Z1347⟩,⟨Z2068,Z6432,Z2068,Z2068⟩,⟨Z2849,Z7361,Z2849,Z2849⟩⟩,⟨⟨Z551,(R (R Z4750 u8 8) u72 72),Z551,Z551⟩,⟨(R u93 Z1489 93),Z5611,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6580,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 Z3026 124),Z7704,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4840 u8 8) u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1735 u33 33),Z6050,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u108 Z2472 108),Z6759,(R u108 Z2472 108),(R u108 Z2472 108)⟩,(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3333,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z4888 u8 8) u72 72),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1799,Z6094,Z1799,Z1799⟩,⟨(R u49 Z2525 49),Z6819,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3594,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1196,Z5142,Z1196,Z1196⟩,⟨Z1963,Z6270,Z1963,Z1963⟩,⟨(R u62 Z2743 62),Z7187,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z480,Z3827,Z480,Z480⟩,⟨Z1388,(R (R Z5368 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u108 Z2164 108),Z6476,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2875,Z7540,Z2875,Z2875⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4774 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1528 93),Z5849,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2321 109),Z6626,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7754,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3388,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),(R (R Z4943 u20 20) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1842 u44 44),Z6136,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2557 113),Z6840,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3652,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1242,Z5235,Z1242,Z1242⟩,⟨(R u103 Z2010 103),Z6364,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2786 u126 126),Z7252,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z502,Z3873,Z502,Z502⟩,⟨Z1414,(R (R Z5414 u20 20) u84 84),Z1414,Z1414⟩,⟨Z2209,Z6512,Z2209,Z2209⟩,⟨(R u49 Z2895 49),Z7635,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R (R Z4795 u8 8) u20 20) u72 72) u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1582 93),Z5984,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6682,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨(R u62 (R Z3179 u61 61) 62),Z7803,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3489,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1133,Z5003,Z1133,Z1133⟩,⟨(R u108 Z1861 108),Z6184,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2604 113),Z6860,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3718,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1307,Z5284,Z1307,Z1307⟩,⟨Z2042,Z6402,Z2042,Z2042⟩,⟨(R u103 Z2827 103),Z7322,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z525,(R (R (R (R Z4735 u8 8) u20 20) u72 72) u84 84),Z525,Z525⟩,⟨(R u124 Z1452 124),Z5512,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u108 Z2269 108),Z6554,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2999,Z7679,Z2999,Z2999⟩⟩,⟨⟨Z767,(R (R Z4819 u8 8) u72 72),Z767,Z767⟩,⟨(R Z1653 u80 80),Z6020,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2412 109),Z6738,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3545,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1160,(R (R Z5077 u20 20) u84 84),Z1160,Z1160⟩,⟨Z1930,Z6224,Z1930,Z1930⟩,⟨(R u124 Z2659 124),Z6951,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z429,Z3773,Z429,Z429⟩,⟨Z1353,(R (R Z5341 u20 20) u84 84),Z1353,Z1353⟩,⟨Z2083,Z6440,Z2083,Z2083⟩,⟨Z2853,Z7369,Z2853,Z2853⟩⟩,⟨⟨Z559,(R (R Z4754 u8 8) u72 72),Z559,Z559⟩,⟨(R u93 Z1493 93),Z5649,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6588,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R u124 Z3031 124),Z7722,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z4848 u8 8) u72 72),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1751,Z6058,Z1751,Z1751⟩,⟨(R u49 Z2491 49),Z6763,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3352,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z962 u17 17),Z4904,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1818,Z6102,Z1818,Z1818⟩,⟨(R u49 Z2529 49),Z6824,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3620,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1203,Z5174,Z1203,Z1203⟩,⟨Z1969,Z6278,Z1969,Z1969⟩,⟨(R u62 Z2754 62),Z7233,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z486,Z3847,Z486,Z486⟩,⟨Z1395,(R (R Z5375 u20 20) u84 84),Z1395,Z1395⟩,⟨Z2171,Z6484,Z2171,Z2171⟩,⟨Z2879,Z7544,Z2879,Z2879⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4780 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1534 93),Z5956,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2325 109),Z6658,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7761,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3422,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,Z4953,Z1095,Z1095⟩,⟨Z1848,Z6148,Z1848,Z1848⟩,⟨(R u49 Z2576 49),Z6845,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z290,Z3675,Z290,Z290⟩,⟨(R Z1251 u72 72),Z5248,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 Z2019 103),Z6372,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2796,Z7260,Z2796,Z2796⟩⟩,⟨⟨Z506,Z3877,Z506,Z506⟩,⟨(R (R Z1435 u20 20) u60 60),Z5434,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u108 Z2217 108),Z6520,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u113 Z2933 113),Z7644,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4801 u8 8) u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1592 93),Z5992,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2360 109),Z6692,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3211,Z7809,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3496,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1138,Z5028,Z1138,Z1138⟩,⟨Z1867,Z6194,Z1867,Z1867⟩,⟨(R u113 Z2614 113),Z6870,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3737,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1321,(R (R Z5313 u20 20) u84 84),Z1321,Z1321⟩,⟨(R (R Z2053 u8 8) u39 39),Z6412,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2840,Z7349,Z2840,Z2840⟩⟩,⟨⟨Z536,(R (R Z4739 u8 8) u72 72),Z536,Z536⟩,⟨(R u29 Z1469 29),Z5547,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2273 108),Z6562,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3017,Z7689,Z3017,Z3017⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4827 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1657 u80 80),Z6028,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6748,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3272⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3563,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1175,(R (R Z5083 u20 20) u84 84),Z1175,Z1175⟩,⟨Z1943,Z6240,Z1943,Z1943⟩,⟨(R u124 Z2671 124),Z7029,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3795,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1357,(R (R Z5346 u20 20) u84 84),Z1357,Z1357⟩,⟨(R u109 Z2116 109),Z6448,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2858,Z7386,Z2858,Z2858⟩⟩,⟨⟨Z563,(R (R Z4758 u8 8) u72 72),Z563,Z563⟩,⟨(R u93 Z1497 93),Z5718,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2303 45),Z6596,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3037,Z7735,Z3037,Z3037⟩⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z4854 u8 8) u72 72),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1760 u97 97),Z6066,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2499 49),Z6771,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3359,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z4921 u20 20) u84 84),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1824,Z6118,Z1824,Z1824⟩,⟨(R u113 Z2549 113),Z6831,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3639,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z5197 u20 20) u84 84),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1974,Z6292,Z1974,Z1974⟩,⟨Z2772,Z7242,Z2772,Z2772⟩⟩,⟨⟨Z492,Z3853,Z492,Z492⟩,⟨Z1406,(R (R Z5381 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u108 Z2177 108),Z6492,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2883,Z7559,Z2883,Z2883⟩⟩,⟨⟨(R u108 Z607 108),(R (R (R (R Z4786 u8 8) u20 20) u72 72) u84 84),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u29 Z1557 29),Z5964,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2331 45),Z6666,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3096 124),Z7774,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3430,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,Z4959,Z1114,Z1114⟩,⟨(R u108 Z1852 108),Z6156,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2586 49),Z6850,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3691,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1255 29),Z5259,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2024 103),Z6384,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2812 u39 39),Z7267,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z510,Z3881,Z510,Z510⟩,⟨(R (R Z1439 u20 20) u60 60),Z5455,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u108 Z2222 108),Z6534,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u62 Z2952 62),Z7659,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4806 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1606,Z6000,Z1606,Z1606⟩,⟨(R u45 Z2383 45),Z6700,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3235 u61 61),Z7835,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3503,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1144,(R (R Z5057 u20 20) u84 84),Z1144,Z1144⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6202,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2626,Z6874,Z2626,Z2626⟩⟩,⟨⟨(R u103 Z342 103),Z3759,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1330,(R (R Z5327 u20 20) u84 84),Z1330,Z1330⟩,⟨(R u103 Z2059 103),Z6420,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2844,Z7356,Z2844,Z2844⟩⟩,⟨⟨Z544,(R (R Z4744 u8 8) u72 72),Z544,Z544⟩,⟨(R u93 Z1485 93),Z5594,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6570,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R Z3021 u60 60),Z7696,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4834 u8 8) u72 72),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1729,Z6038,Z1729,Z1729⟩,⟨(R u16 Z2455 16),Z6754,(R u16 Z2455 16),(R u16 Z2455 16)⟩,(R u62 Z3279 62)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3575,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1184,Z5091,Z1184,Z1184⟩,⟨Z1950,Z6248,Z1950,Z1950⟩,⟨(R u49 Z2693 49),Z7147,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z460,Z3811,Z460,Z460⟩,⟨Z1363,(R (R Z5352 u20 20) u84 84),Z1363,Z1363⟩,⟨(R Z2133 u97 97),Z6456,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2867,Z7397,Z2867,Z2867⟩⟩,⟨⟨Z567,(R (R Z4764 u8 8) u72 72),Z567,Z567⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5749,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2313 109),Z6610,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3080 124),Z7739,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z929,(R (R Z4861 u8 8) u72 72),Z929,Z929⟩,⟨Z1765,Z6078,Z1765,Z1765⟩,⟨(R u113 Z2508 113),Z6776,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3320⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41259 ok41259)
