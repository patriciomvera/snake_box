import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s17629 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15033958464) (lf 90117) (lf 90117)) (lf 101716168319113) (lf 1108007568553951430) (lf 3309933)) (node (node (lf 110512261111941) (lf 1071941932861472780) (lf 110512261111941) (lf 110512261111941)) (lf 8781442908838841073806) (lf 6778560549) (lf 918841537910636588)) (node (node (lf 1187977) (lf 882802294390292528) (lf 1187977) (lf 1187977)) (lf 7010591510958326464662) (lf 9224480056519836713138) (lf 1135017066924834832)) (node (node (lf 12953313437) (lf 828759097989267470) (lf 12953313437) (lf 12953313437)) (lf 1614019) (lf 3457297) (lf 1135030262674980904))) (node (node (node (lf 7158066364012550996100) (lf 123159531061324) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 15772016811) (lf 2056395) (lf 810737552788455440)) (node (node (lf 42334217707533) (lf 738675560972320788) (lf 42334217707533) (lf 42334217707533)) (lf 97318524526737) (lf 15638257863) (lf 116560447692854)) (node (node (lf 954848892909928580) (lf 130854233006190) (lf 954848892909928580) (lf 954848892909928580)) (lf 417835) (lf 140204310323415) (lf 116561655595036)) (node (node (lf 319523) (lf 1107976777864888342) (lf 319523) (lf 319523)) (lf 14430052551) (lf 3227941) (lf 954875282731925548))) (node (node (node (lf 13221601413) (lf 698134917183275016) (lf 13221601413) (lf 13221601413)) (lf 130303739125925) (lf 1826911) (lf 864780749122306076)) (node (node (lf 7527046286980775231620) (lf 1071941933532561430) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1482805) (lf 15906726059) (lf 1736867)) (node (node (lf 963857191810515078) (lf 16846323944) (lf 963857191810515078) (lf 963857191810515078)) (lf 8389107765) (lf 14020088513050138345532) (lf 1008906382692761630)) (node (node (lf 6641602578041397330052) (lf 135252279607334) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15906480331) (lf 3375413) (lf 14362722350))) (node (node (node (lf 10134560903) (lf 698139315498287116) (lf 10134560903) (lf 10134560903)) (lf 25841409253391) (lf 1990885) (lf 878296496611885096)) (node (node (lf 26939175854093) (lf 792724804284579878) (lf 26939175854093) (lf 26939175854093)) (lf 1098977826827436180) (lf 1957999) (lf 6420241635954756255760)) (node (node (lf 10478164980977407000588) (lf 828753600028393480) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12953575583) (lf 3162371) (lf 900814494748737576)) (node (lf 8486285992611741450374) (lf 1646737) (lf 3178821) (lf 117661167435830)))) (node (node (node (node (lf 1204357) (lf 117661436018764) (lf 1204357) (lf 1204357)) (lf 128104984289417) (lf 1108007568553853078) (lf 3482023)) (node (node (lf 7379454313395251101828) (lf 698140415144149006) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1450033) (lf 15638241445) (lf 1144008874291871788)) (node (node (lf 10134659219) (lf 1062946279485440048) (lf 10134659219) (lf 10134659219)) (lf 106115288719541) (lf 139104664461525) (lf 1144037460319125520)) (node (node (lf 15101075615) (lf 1107982274886238222) (lf 15101075615) (lf 15101075615)) (lf 1613893) (lf 3391773) (lf 1008901985585709100))) (node (node (node (lf 2483101701) (lf 138552156323916) (lf 2483101701) (lf 2483101701)) (lf 26941055082509) (lf 8389369933) (lf 109962102702096)) (node (node (lf 95117487743115) (lf 127553751908372) (lf 95117487743115) (lf 95117487743115)) (lf 106114751766673) (lf 16577781927) (lf 1144014371850010678)) (node (node (lf 1237015) (lf 127556503429188) (lf 1237015) (lf 1237015)) (lf 1564827) (lf 1144050111280365782) (lf 123159530668060)) (node (node (lf 1466531) (lf 135252279476246) (lf 1466531) (lf 1466531)) (lf 128106595147973) (lf 3227943) (lf 1135030262943416364))) (node (node (node (lf 7231862348606289805445) (lf 792718755695558664) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 130303739076749) (lf 1827031) (lf 10940022812)) (node (node (lf 25840603750407) (lf 101166076878884) (lf 25840603750407) (lf 25840603750407)) (lf 1387141674136125460) (lf 68726792233005) (lf 1835203)) (node (node (lf 188437) (lf 135255769178220) (lf 188437) (lf 188437)) (lf 1564735) (lf 1139548161054703836) (lf 117661167239198)) (node (node (lf 8412526040113556504708) (lf 1098987172541284400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 130305886822541) (lf 3408183) (lf 1008906384169156660))) (node (node (node (lf 11208351879) (lf 738675560435449868) (lf 11208351879) (lf 11208351879)) (lf 91277957943850287122169894) (lf 1990887) (lf 109964250382376)) (node (node (lf 1225005488064806924) (lf 138001058676774) (lf 1225005488064806924) (lf 1225005488064806924)) (lf 1396149973036711958) (lf 16040943791) (lf 963864887921311760)) (node (node (lf 14832345237) (lf 127555697967112) (lf 14832345237) (lf 14832345237)) (lf 17114325175) (lf 3293443) (lf 900815594260381736)) (node (lf 26940786663461) (lf 15101173905) (lf 3342661) (lf 123159665098806)))) (node (node (node (node (lf 1204359) (lf 1736904) (lf 1204359) (lf 1204359)) (lf 8560118005452542083208) (lf 2056413) (lf 3219847)) (node (node (lf 9597722763) (lf 101165472792590) (lf 9597722763) (lf 9597722763)) (lf 35737416622121) (lf 16443547845) (lf 116559910821934)) (node (node (lf 1946329107) (lf 135251742646320) (lf 1946329107) (lf 1946329107)) (lf 105565532897460) (lf 1135041812513980628) (lf 92369446043676)) (node (node (lf 15101075601) (lf 1098968478964285460) (lf 15101075601) (lf 15101075601)) (lf 117111478853765) (lf 3522845) (lf 1008906383632285740))) (node (node (node (lf 4630683653) (lf 139653010849918) (lf 4630683653) (lf 4630683653)) (lf 90671650296583557193433100) (lf 15101305037) (lf 123156242235408)) (node (node (lf 112711552868493) (lf 134150821675028) (lf 112711552868493) (lf 112711552868493)) (lf 864788446912512144) (lf 128108541542568) (lf 117660630409280)) (node (node (lf 100615985488019) (lf 127556637646918) (lf 100615985488019) (lf 100615985488019)) (lf 1400987) (lf 1144050110474928310) (lf 1144037461124431900)) (node (node (lf 88255274414891845003001860) (lf 135252279590948) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 13490495625) (lf 3391789) (lf 1008906383766503470))) (node (node (node (lf 2617319431) (lf 891797947497889800) (lf 2617319431) (lf 2617319431)) (lf 1062944631225090188) (lf 1826975) (lf 774708756708950046)) (node (node (lf 9731956871) (lf 127554355945508) (lf 9731956871) (lf 9731956871)) (lf 134702591025331) (lf 139104127590605) (lf 17046986878)) (node (node (lf 237595) (lf 828740405888663560) (lf 237595) (lf 237595)) (lf 4228309039) (lf 1148555360443678910) (lf 1008918477320847390)) (node (lf 88859811084653856798556166) (lf 1958031) (lf 3391803) (lf 13423247412))) (node (node (node (lf 13356032135) (lf 792710508485935116) (lf 13356032135) (lf 13356032135)) (lf 131403519221931) (lf 1925315) (lf 1144006675268616232)) (node (node (lf 9731956877) (lf 138004279902246) (lf 9731956877) (lf 9731956877)) (lf 135802102669491) (lf 17114718383) (lf 963865987432955920)) (node (node (lf 10551960982613777399830) (lf 7305577262904345001996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1581121) (lf 3227913) (lf 1008906383363850280)) (node (lf 101716168335525) (lf 16309215443) (lf 3293511) (lf 1144037462869262390)))) (node (node (node (node (lf 1335435) (lf 138553499123836) (lf 1335435) (lf 1335435)) (lf 3154485291) (lf 1826971) (lf 3383707)) (node (node (lf 1155085) (lf 138004279705614) (lf 1155085) (lf 1155085)) (lf 35737416605713) (lf 7449927719) (lf 1144009973803499566)) (node (node (lf 99516339626117) (lf 138001998348358) (lf 99516339626117) (lf 99516339626117)) (lf 499763) (lf 1135041811574325428) (lf 954858788983521308)) (node (node (lf 1008911880251736208) (lf 1107975678353244182) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 8412670172895966150788) (lf 3473695) (lf 117661167353900))) (node (node (node (lf 11074084997) (lf 17047404670) (lf 11074084997) (lf 11074084997)) (lf 90673421238059478307602444) (lf 14832803997) (lf 1144003925214478352)) (node (node (lf 6346382602072256233604) (lf 891797948437413910) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12148170899) (lf 128108407095464) (lf 1135012670153392192)) (node (node (lf 118208171532423) (lf 129757942603884) (lf 118208171532423) (lf 118208171532423)) (lf 4362575917) (lf 2089211) (lf 900814494077648926)) (node (node (lf 125905692598437) (lf 1107982276496850982) (lf 125905692598437) (lf 125905692598437)) (lf 1925323) (lf 3457327) (lf 123158725509166))) (node (node (node (lf 2617434119) (lf 1071941932593037320) (lf 2617434119) (lf 2617434119)) (lf 26941189349391) (lf 843811) (lf 1134996726899245086)) (node (node (lf 11745353871) (lf 1071946881670430756) (lf 11745353871) (lf 11745353871)) (lf 134702322458773) (lf 1135037413930598572) (lf 6420223621556246741008)) (node (node (lf 1269907) (lf 7305586267904576503816) (lf 1269907) (lf 1269907)) (lf 8523341871) (lf 1040509) (lf 15033679902)) (node (lf 127004935774343) (lf 1679561) (lf 3375425) (lf 14362771508))) (node (node (node (lf 9740061023700435124228) (lf 891797947766325260) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 131403384971407) (lf 8929278100447367282850) (lf 819749701120606252)) (node (node (lf 97316510998665) (lf 135251071557670) (lf 97316510998665) (lf 97316510998665)) (lf 135802102669463) (lf 16443662547) (lf 1008906381753237520)) (node (node (lf 12819095703) (lf 828744804337893390) (lf 12819095703) (lf 12819095703)) (lf 12953526449) (lf 3244301) (lf 112161460944936)) (node (lf 128105521160359) (lf 990909030104334484) (lf 3162467) (lf 1144024269400817728))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135030264285593664) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 128105521160357) (lf 999917328870719638) (lf 3162479)) (node (node (lf 110512261177481) (lf 134150821609484) (lf 110512261177481) (lf 110512261177481)) (lf 8781505959783715651726) (lf 15906709733) (lf 11544059948)) (node (node (lf 11879456905) (lf 891809493645049904) (lf 11879456905) (lf 11879456905)) (lf 9076653869361651925158) (lf 139104664576213) (lf 14228258832)) (node (node (lf 15100797085) (lf 1044931880103051278) (lf 15100797085) (lf 15100797085)) (lf 1630403) (lf 3408153) (lf 1144037461929738280))) (node (node (node (lf 1089541) (lf 14362968140) (lf 1089541) (lf 1089541)) (lf 8633859947400709554314) (lf 1663131) (lf 819744752043212816)) (node (node (lf 42334217805837) (lf 747682760227078164) (lf 42334217805837) (lf 42334217805837)) (lf 106114751783081) (lf 15638257831) (lf 123157517459510)) (node (node (lf 954862087519248530) (lf 138004682702958) (lf 954862087519248530) (lf 954862087519248530)) (lf 94905178124558540946620442) (lf 140204310323383) (lf 13423050780)) (node (node (lf 1351843) (lf 828759098526138390) (lf 1351843) (lf 1351843)) (lf 13490512007) (lf 3309861) (lf 1008918478260371500))) (node (node (node (lf 11074183301) (lf 698136016694919176) (lf 11074183301) (lf 11074183301)) (lf 97318390243469) (lf 8523603999) (lf 918841536836894748)) (node (node (lf 7527046286980976582788) (lf 747687708499165220) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 29140480991253) (lf 16040943787) (lf 139652205142142)) (node (node (lf 963870386419851410) (lf 16510681243) (lf 963870386419851410) (lf 963870386419851410)) (lf 4094009373) (lf 139105000128748) (lf 1008911880250982430)) (node (node (lf 8412526040113757855906) (lf 127555698294832) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 15906480325) (lf 3391797) (lf 15033810990))) (node (node (node (lf 11208302727) (lf 666609718919331852) (lf 11208302727) (lf 11208302727)) (lf 34637770711055) (lf 1876163) (lf 783718697226534947)) (node (node (lf 26939175854089) (lf 1130500274633703462) (lf 26939175854089) (lf 26939175854089)) (lf 1098979476296204436) (lf 1648378493627318318) (lf 900814493138124816)) (node (node (lf 10478164998020038606868) (lf 7305658325498614562824) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 17114341567) (lf 3187075) (lf 7527046293573482151976)) (node (lf 8486322021408760414342) (lf 1843345) (lf 3195205) (lf 13423263798)))) (node (node (node (node (lf 1335429) (lf 13691846732) (lf 1335429) (lf 1335429)) (lf 6789194545579406164104) (lf 9076798001593970114710) (lf 3252619)) (node (node (lf 900812294115631238) (lf 738675560569667598) (lf 900812294115631238) (lf 900812294115631238)) (lf 26941189365801) (lf 16443613413) (lf 810743601377476654)) (node (node (lf 12013723795) (lf 1130533260654116912) (lf 12013723795) (lf 12013723795)) (lf 101717107974313) (lf 139104664461493) (lf 963857192145109020)) (node (node (lf 12953297041) (lf 127555698016270) (lf 12953297041) (lf 12953297041)) (lf 11953940561512599404548) (lf 3440925) (lf 95669054717996))) (node (node (node (lf 4630585349) (lf 139651667968076) (lf 4630585349) (lf 4630585349)) (lf 59926672416805) (lf 6241755165) (lf 109964250185744)) (node (node (lf 95118293049483) (lf 138004279754772) (lf 95118293049483) (lf 95118293049483)) (lf 106114751733905) (lf 15503777959) (lf 109964049014848)) (node (node (lf 2080563219) (lf 1062957274601717828) (lf 2080563219) (lf 2080563219)) (lf 1466539) (lf 1144050111280365750) (lf 14362574876)) (node (node (lf 1351717) (lf 6494001601647080685604) (lf 1351717) (lf 1351717)) (lf 110514274869385) (lf 3309863) (lf 1144037462198173740))) (node (node (node (lf 1105927) (lf 1130500272620437512) (lf 1105927) (lf 1105927)) (lf 792728653582860428) (lf 17114587351) (lf 1134996726765027356)) (node (node (lf 81604190059559036492267526) (lf 882795697320525860) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 1387141674136010772) (lf 13429720636300764741676) (lf 138553498820732)) (node (node (lf 188425) (lf 135255903395950) (lf 188425) (lf 188425)) (lf 4362592311) (lf 2089087) (lf 13423067166)) (node (lf 1368103) (lf 8707854107422429315212) (lf 3424567) (lf 918844287226576948))) (node (node (node (lf 13355835527) (lf 1130493675819008012) (lf 13355835527) (lf 13355835527)) (lf 91277957880799342247591950) (lf 1892547) (lf 123156577935400)) (node (node (lf 1225005488064806920) (lf 882796796832153638) (lf 1225005488064806920) (lf 1225005488064806920)) (lf 1396146124410372118) (lf 17114718439) (lf 94567664025616)) (node (node (lf 990878240020267148) (lf 6124985642184786214924) (lf 990878240020267148) (lf 990878240020267148)) (lf 12819226783) (lf 3350935) (lf 954858789788827688)) (node (lf 22542605918217) (lf 15101141137) (lf 3162439) (lf 14362787894)))) (node (node (node (node (lf 1335431) (lf 15034138824) (lf 1335431) (lf 1335431)) (lf 8560118009301034123400) (lf 1810587) (lf 3416479)) (node (node (lf 11476770955) (lf 882790748645785614) (lf 11476770955) (lf 11476770955)) (lf 26941189333009) (lf 16443547813) (lf 123156980588590)) (node (node (lf 3557007381) (lf 138005219508272) (lf 3557007381) (lf 3557007381)) (lf 101717040857256) (lf 1135041812513980596) (lf 900814493943431196)) (node (node (lf 105563720745104) (lf 6494001592850987663380) (lf 105563720745104) (lf 105563720745104)) (lf 7822338331541218279556) (lf 3359007) (lf 1008911881190506540))) (node (node (node (lf 4630814725) (lf 1835222) (lf 4630814725) (lf 4630814725)) (lf 90673421238059478307651620) (lf 16980386013) (lf 10939924496)) (node (node (lf 95118293049477) (lf 738675561106538518) (lf 95118293049477) (lf 95118293049477)) (lf 1466419) (lf 1049465172316979368) (lf 123158188548160)) (node (node (lf 118208171532435) (lf 138004280164422) (lf 118208171532435) (lf 118208171532435)) (lf 2056363) (lf 1024123) (lf 6346436652957855711262)) (node (node (lf 88255274414894044026257412) (lf 828759099599880230) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 15638012041) (lf 3440941) (lf 1008911881324724270))) (node (node (node (lf 4764803079) (lf 127553751810056) (lf 4764803079) (lf 4764803079)) (lf 1062946280693858444) (lf 17114587295) (lf 783715955963707422)) (node (node (lf 96217938927759) (lf 138004279885860) (lf 96217938927759) (lf 96217938927759)) (lf 101716973625493) (lf 139104127590573) (lf 900806796556615696)) (node (node (lf 253979) (lf 6124994647185017716744) (lf 253979) (lf 253979)) (lf 4228309023) (lf 1148555360443547838) (lf 112160789856286)) (node (lf 88859811120682653817520134) (lf 16040681615) (lf 3473723) (lf 1135017069340753972))) (node (node (node (lf 7305658333200028598407) (lf 1130500272888872972) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524477583) (lf 1925283) (lf 783720904101576748)) (node (node (lf 9731956873) (lf 1062940781927301158) (lf 9731956873) (lf 9731956873)) (lf 135802505339063) (lf 1144045712696983726) (lf 900818891184701456)) (node (node (lf 10551960982613777399822) (lf 6494001588452941152268) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1441187619047702576) (lf 3293449) (lf 1008911880922071080)) (node (lf 128104447402149) (lf 8929188018558074372242) (lf 3342663) (lf 123158725656640)))) (node (node (node (node (lf 1597579) (lf 16913072252) (lf 1597579) (lf 1597579)) (lf 11745468587) (lf 1728715) (lf 3506559)) (node (node (lf 15944059559941) (lf 1062934733740933134) (lf 15944059559941) (lf 15944059559941)) (lf 11215908654132681343016) (lf 6912794663) (lf 116560313475124)) (node (node (lf 117108525670533) (lf 15570763931) (lf 117108525670533) (lf 117108525670533)) (lf 499755) (lf 140204310421719) (lf 963865988238262300)) (node (node (lf 123158188507280) (lf 6494001593950499291158) (lf 123158188507280) (lf 123158188507280)) (lf 1630279) (lf 3490079) (lf 123158725492780))) (node (node (node (lf 13221568645) (lf 16913268860) (lf 13221568645) (lf 13221568645)) (lf 97318390292645) (lf 16980353229) (lf 734173611149213724)) (node (node (lf 7526974222789667537028) (lf 127553751924758) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 16308936883) (lf 7449976939) (lf 112163609403468)) (node (node (lf 118209782210711) (lf 130857454231662) (lf 118209782210711) (lf 118209782210711)) (lf 4362575901) (lf 2056435) (lf 963865988372480030)) (node (node (lf 99517145063557) (lf 127555698212902) (lf 99517145063557) (lf 99517145063557)) (lf 1663115) (lf 3178801) (lf 13423198254))) (node (node (node (lf 4764917767) (lf 134150821576712) (lf 4764917767) (lf 4764917767)) (lf 26941189316623) (lf 106994141370981130044981282) (lf 1144003926154002462)) (node (node (lf 6420178585566483398790) (lf 134151425712164) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 828761849185206420) (lf 1067481769849749676) (lf 900812294114836496)) (node (node (lf 1269899) (lf 6493992579054663139336) (lf 1269899) (lf 1269899)) (lf 8523341855) (lf 8523849793) (lf 1135030262003892254)) (node (lf 127005875364007) (lf 1843405) (lf 3408193) (lf 15033860148))) (node (node (node (lf 92918464454791) (lf 127553751842828) (lf 92918464454791) (lf 92918464454791)) (lf 131403384938639) (lf 1876069) (lf 864785697394393132)) (node (node (lf 9731940489) (lf 138005219426342) (lf 9731940489) (lf 9731940489)) (lf 135801968418967) (lf 16443662515) (lf 117661167124496)) (node (node (lf 14966579351) (lf 1107967981234864142) (lf 14966579351) (lf 14966579351)) (lf 106115624272048) (lf 3162383) (lf 123159530766376)) (node (lf 128104447402121) (lf 1098999269653364884) (lf 3178861) (lf 112163071557696))))) (node (node (node (node (node (lf 1106053) (lf 1144037463540351040) (lf 1106053) (lf 1106053)) (lf 128104447385737) (lf 1108007568553951382) (lf 3309935)) (node (node (lf 756683911430455428) (lf 135250333237260) (lf 756683911430455428) (lf 756683911430455428)) (lf 8781505959783715618958) (lf 16443580645) (lf 13087637548)) (node (node (lf 1450129) (lf 127555161251888) (lf 1450129) (lf 1450129)) (lf 9076653869361651925142) (lf 139104664576181) (lf 14362476560)) (node (node (lf 12953313425) (lf 8707655914397899292686) (lf 12953313425) (lf 12953313425)) (lf 1663171) (lf 3424537) (lf 7527055302971760164908))) (node (node (node (lf 872488965) (lf 15034056780) (lf 872488965) (lf 872488965)) (lf 1417261) (lf 9224371956932425629850) (lf 864780748316999696)) (node (node (lf 80999653353768227677749252) (lf 792718756500865044) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 106114751766697) (lf 16577847527) (lf 12215148598)) (node (node (lf 954862087049461892) (lf 16846340280) (lf 954862087049461892) (lf 954862087049461892)) (lf 1564851) (lf 140204310192311) (lf 1008918477186629660)) (node (node (lf 1368227) (lf 1098975076168368150) (lf 1368227) (lf 1368227)) (lf 15503909063) (lf 3326245) (lf 112161729380396))) (node (node (node (lf 13221666949) (lf 738675560167014408) (lf 13221666949) (lf 13221666949)) (lf 130304007577765) (lf 15101321431) (lf 116559172567068)) (node (node (lf 1171471) (lf 792723704772952100) (lf 1171471) (lf 1171471)) (lf 11363464594523139899412) (lf 9224444023324234301610) (lf 1753251)) (node (node (lf 963870386419851398) (lf 1071986464089030764) (lf 963870386419851398) (lf 963870386419851398)) (lf 8389107757) (lf 139105000128732) (lf 918844285750181918)) (node (node (lf 8412490009117514285188) (lf 134152768061488) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13758931085) (lf 3424565) (lf 1135030263077634094))) (node (node (node (lf 13355786375) (lf 1130484879725854732) (lf 13355786375) (lf 13355786375)) (lf 61026049777679) (lf 1876131) (lf 783718705078321192)) (node (node (lf 26939175837705) (lf 101166210138139) (lf 26939175837705) (lf 26939175837705)) (lf 11437260579116744491030) (lf 17114718443) (lf 7527046280379342618640)) (node (node (lf 10478164998020038606860) (lf 1098975075228844040) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 12819292335) (lf 3195139) (lf 1008900885805629480)) (node (lf 8486322024707295297670) (lf 15101173961) (lf 3227973) (lf 112162400469046)))) (node (node (node (node (lf 1597573) (lf 1135019269706186828) (lf 1597573) (lf 1597573)) (lf 8560118009301034123428) (lf 778333) (lf 3449251)) (node (node (lf 900812294115631236) (lf 747682759824424974) (lf 900812294115631236) (lf 900812294115631236)) (lf 35737416622125) (lf 15906676933) (lf 819750800632234030)) (node (node (lf 14161207443) (lf 1071953478740197424) (lf 14161207443) (lf 14161207443)) (lf 106115288719529) (lf 139104664330421) (lf 6346436651858344083484)) (node (node (lf 15100780689) (lf 134152767782926) (lf 15100780689) (lf 15100780689)) (lf 1459221259480481796) (lf 3473693) (lf 7527082324569524437036))) (node (node (node (lf 2483134469) (lf 15034138836) (lf 2483134469) (lf 2483134469)) (lf 59926672416781) (lf 8389369885) (lf 918841536031588368)) (node (node (lf 95117487743109) (lf 1062934734143586324) (lf 95117487743109) (lf 95117487743109)) (lf 797232803100295312) (lf 128108474212521) (lf 918839888039215168)) (node (node (lf 3691241495) (lf 1071964473856475204) (lf 3691241495) (lf 3691241495)) (lf 1466523) (lf 1144050111280234678) (lf 15033663516)) (node (node (lf 29140078370853) (lf 1098975077107892260) (lf 29140078370853) (lf 29140078370853)) (lf 15638012103) (lf 3326247) (lf 1008905284254859310))) (node (node (node (lf 1006706695) (lf 101165472743432) (lf 1006706695) (lf 1006706695)) (lf 1062946280693907620) (lf 14967038111) (lf 1144003926019784732)) (node (node (lf 9961448974183116652550) (lf 891802896575283236) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 101716973740197) (lf 139104127639757) (lf 139653010448510)) (node (node (lf 172041) (lf 16846340340) (lf 172041) (lf 172041)) (lf 4362592303) (lf 14093884496544365527102) (lf 1135017067864358942)) (node (lf 30239724216359) (lf 1958087) (lf 3473719) (lf 116561655791668))) (node (node (node (lf 11208417415) (lf 747682759690207244) (lf 11208417415) (lf 11208417415)) (lf 91277957943850287122169870) (lf 1892515) (lf 11275624488)) (node (node (lf 1225005488064790536) (lf 891803996086911014) (lf 1225005488064790536) (lf 1225005488064790536)) (lf 1396149973036613654) (lf 140203773452463) (lf 900815592649768976)) (node (node (lf 1302559) (lf 6493920523659648335884) (lf 1302559) (lf 1302559)) (lf 17114325167) (lf 3178761) (lf 1008901985317273640)) (node (lf 26940786663433) (lf 123158994157712) (lf 3211591) (lf 15033876534)))) (node (node (node (node (lf 1597575) (lf 1753288) (lf 1597575) (lf 1597575)) (lf 8560118009301034107016) (lf 1827027) (lf 3473789)) (node (node (lf 11476787339) (lf 891797947900542990) (lf 11476787339) (lf 11476787339)) (lf 35737416622097) (lf 15369543845) (lf 11678277678)) (node (node (lf 99516339626131) (lf 107764488822852) (lf 99516339626131) (lf 99516339626131)) (lf 105565532897448) (lf 1135041812513849524) (lf 7527046286976412385308)) (node (node (lf 123155906789520) (lf 127555698065428) (lf 123155906789520) (lf 123155906789520)) (lf 8412634141899923931268) (lf 3408159) (lf 918844286689706028))) (node (node (node (lf 9463472261) (lf 138553499238524) (lf 9463472261) (lf 9463472261)) (lf 90673421184014633310388236) (lf 14832804045) (lf 13087408144)) (node (node (lf 112711552835717) (lf 747682760361295894) (lf 112711552835717) (lf 112711552835717)) (lf 3691421747) (lf 1049465172316979368) (lf 123158390112320)) (node (node (lf 118209782145171) (lf 1062958374113345606) (lf 118209782145171) (lf 118209782145171)) (lf 1126004372394033306) (lf 1040507) (lf 900812295054360606)) (node (node (lf 99517413531813) (lf 7231916401692590342182) (lf 99517413531813) (lf 99517413531813)) (lf 1044945627757707400) (lf 3457325) (lf 918844286823923758))) (node (node (node (lf 2617368583) (lf 138004279656456) (lf 2617368583) (lf 2617368583)) (lf 1433647) (lf 843877) (lf 116559172583454)) (node (node (lf 11745239183) (lf 1062939682415673380) (lf 11745239183) (lf 11745239183)) (lf 134702591025317) (lf 139104127393965) (lf 1008893187613507600)) (node (node (lf 1286299) (lf 6493929528659879837704) (lf 1286299) (lf 1286299)) (lf 8523341879) (lf 1148555359906676926) (lf 123159664902174)) (node (lf 127005338443943) (lf 16040648847) (lf 3506491) (lf 1144024268595511348))) (node (node (node (lf 1122313) (lf 101165472776204) (lf 1122313) (lf 1122313)) (lf 131403519221927) (lf 1990851) (lf 878297596391964716)) (node (node (lf 1187983) (lf 1071947981182058534) (lf 1187983) (lf 1187983)) (lf 101717107859607) (lf 1990771) (lf 1008905282241593360)) (node (node (lf 86441664369572064459407374) (lf 828743704826249230) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 12953575609) (lf 3326217) (lf 123158725460008)) (node (lf 128104984289447) (lf 134705007206549) (lf 3318163) (lf 13423345728)))) (node (node (node (node (lf 1335443) (lf 17047289982) (lf 1335443) (lf 1335443)) (lf 11611234443) (lf 2056403) (lf 756694357259911184)) (node (node (lf 24740957921293) (lf 1071941932995690510) (lf 24740957921293) (lf 24740957921293)) (lf 11215841098488869093392) (lf 16040927463) (lf 12080930868)) (node (node (lf 117110136348821) (lf 16846225592) (lf 117110136348821) (lf 117110136348821)) (lf 516147) (lf 140204310421687) (lf 1008901984511967260)) (node (node (lf 123158188490896) (lf 828753600967917590) (lf 123158188490896) (lf 123158188490896)) (lf 179225160597510) (lf 3178789) (lf 13423181868))) (node (node (node (lf 10000375941) (lf 17047486590) (lf 10000375941) (lf 10000375941)) (lf 130304007577771) (lf 14832738461) (lf 774708756574732316)) (node (node (lf 7527046280383705464964) (lf 138004279771158) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12282388627) (lf 16040960235) (lf 1638595)) (node (node (lf 118209782145159) (lf 138004683096174) (lf 118209782145159) (lf 118209782145159)) (lf 4094074925) (lf 2056427) (lf 1008901984646184990)) (node (node (lf 99517413499013) (lf 1062950678270148646) (lf 99517413499013) (lf 99517413499013)) (lf 1679437) (lf 3211569) (lf 112161863598126))) (node (node (node (lf 4765048839) (lf 135250333204488) (lf 4765048839) (lf 4765048839)) (lf 61026184060967) (lf 1892581) (lf 774711505823563816)) (node (node (lf 1187857) (lf 135250937339940) (lf 1187857) (lf 1187857)) (lf 1098979476296319140) (lf 1135037413930401964) (lf 963862688898023440)) (node (node (lf 1286173) (lf 828752500516749320) (lf 1286173) (lf 1286173)) (lf 12953575607) (lf 1040449) (lf 1144037461258649630)) (node (lf 6715398561535624495238) (lf 1679505) (lf 3473729) (lf 1135030263480287284))) (node (node (node (lf 110512261111943) (lf 1062934733606715404) (lf 110512261111943) (lf 110512261111943)) (lf 7010555477762724118670) (lf 7315693637) (lf 918828887084204067)) (node (node (lf 1187981) (lf 101166882185264) (lf 1187981) (lf 1187981)) (lf 135802505322647) (lf 16577880275) (lf 123158725263376)) (node (node (lf 8191210140077751713934) (lf 6494001589552452780046) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 565315) (lf 3244303) (lf 14362673192)) (node (lf 101716705222821) (lf 9003002017000365523092) (lf 3195245) (lf 123159665180736))))) (node (node (node (node (node (lf 1138821) (lf 116561924390988) (lf 1138821) (lf 1138821)) (lf 128105521225897) (lf 1108003719927611542) (lf 3342703)) (node (node (lf 900799099506311300) (lf 698139315632504846) (lf 900799099506311300) (lf 900799099506311300)) (lf 8781505959233624260750) (lf 15638241477) (lf 1135001675037114412)) (node (node (lf 1543675923) (lf 138004279984176) (lf 1543675923) (lf 1543675923)) (lf 9076653868811560468630) (lf 134706483601589) (lf 15033565200)) (node (node (lf 15100797073) (lf 1098975075631497230) (lf 15100797073) (lf 15100797073)) (lf 1728707) (lf 3375389) (lf 954858790057263148))) (node (node (node (lf 1409359877) (lf 1144037464345657420) (lf 1409359877) (lf 1409359877)) (lf 26941055131685) (lf 1810525) (lf 109960826740752)) (node (node (lf 81000834017446539126980612) (lf 101165472841748) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 97318390276241) (lf 16040911015) (lf 1135007172595253302)) (node (node (lf 954862087519248516) (lf 891820488761327684) (lf 954862087519248516) (lf 954862087519248516)) (lf 1564843) (lf 135805189939383) (lf 112160655638556)) (node (node (lf 1400995) (lf 1107982275423109142) (lf 1400995) (lf 1400995)) (lf 14430036103) (lf 3162407) (lf 15033794604))) (node (node (node (lf 13221798021) (lf 747682759421771784) (lf 13221798021) (lf 13221798021)) (lf 130304007577741) (lf 17114603743) (lf 123158389817372)) (node (node (lf 25840603766799) (lf 1130500274499485732) (lf 25840603766799) (lf 25840603766799)) (lf 1387141674136125476) (lf 1941613) (lf 1835171)) (node (node (lf 1543675913) (lf 134156257550444) (lf 1543675913) (lf 1543675913)) (lf 8389107741) (lf 139105000063196) (lf 116561655611422)) (node (node (lf 8412526037914533249156) (lf 135252279689264) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 15906480269) (lf 3359031) (lf 1144037462332391470))) (node (node (node (lf 10134610055) (lf 698140415009931276) (lf 10134610055) (lf 10134610055)) (lf 91276186993368266130636814) (lf 1925351) (lf 109962438402088)) (node (node (lf 10035244958226898321416) (lf 101166211096614) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 1396149973036711974) (lf 140203773485231) (lf 954857688666570768)) (node (node (lf 10537312397) (lf 1107982274483585032) (lf 10537312397) (lf 10537312397)) (lf 12819292319) (lf 3219847) (lf 94569274638376)) (node (lf 1384489) (lf 13758963857) (lf 3293509) (lf 123159530881078)))) (node (node (node (node (lf 1138823) (lf 1144026468960944204) (lf 1138823) (lf 1138823)) (lf 8560081976655523119240) (lf 1007711) (lf 3187075)) (node (node (lf 1006739467) (lf 792718756098211854) (lf 1006739467) (lf 1006739467)) (lf 26941189365777) (lf 15906676901) (lf 918841538044854318)) (node (node (lf 1220629) (lf 134152231018544) (lf 1220629) (lf 1220629)) (lf 106115288703145) (lf 134705544077493) (lf 1008898685977034780)) (node (node (lf 15101075613) (lf 6493992585651732906004) (lf 15101075613) (lf 15101075613)) (lf 117111747322053) (lf 3490077) (lf 1008905284120641580))) (node (node (node (lf 4630618117) (lf 1835220) (lf 4630618117) (lf 4630618117)) (lf 59926403915789) (lf 15101305045) (lf 116559172468752)) (node (node (lf 95118293082253) (lf 1071941933398343700) (lf 95118293082253) (lf 95118293082253)) (lf 864788446912544912) (lf 128108541542600) (lf 116561118781504)) (node (node (lf 30238650327059) (lf 135253084823620) (lf 30238650327059) (lf 30238650327059)) (lf 2056371) (lf 1112522164304265398) (lf 1135030261869674524)) (node (node (lf 88255274378863047984037892) (lf 127555698196516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15638012101) (lf 3375405) (lf 963870387492798510))) (node (node (node (lf 1543577607) (lf 882790748243132424) (lf 1543577607) (lf 1543577607)) (lf 1062946280693907596) (lf 2089183) (lf 756694358199435294)) (node (node (lf 96216999387271) (lf 1130512369127571492) (lf 96216999387271) (lf 96216999387271)) (lf 101716973740181) (lf 139104127639725) (lf 16912769148)) (node (node (lf 153933104447496) (lf 6493884492663606050824) (lf 153933104447496) (lf 153933104447496)) (lf 4362592287) (lf 1148555360443678942) (lf 963882481047142430)) (node (lf 88858040197222780681601030) (lf 1630351) (lf 3359035) (lf 123158725558324))) (node (node (node (lf 13355901063) (lf 792718755963994124) (lf 13355901063) (lf 13355901063)) (lf 91277957943850287122137102) (lf 1990891) (lf 1134999476013858856)) (node (node (lf 9731956877) (lf 127554490163238) (lf 9731956877) (lf 9731956877)) (lf 101717107957927) (lf 16040911023) (lf 954858788178214928)) (node (node (lf 10551816850382935736334) (lf 828743704692031500) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 17114325151) (lf 3211529) (lf 1008905283852206120)) (node (lf 26940786647049) (lf 14430150867) (lf 3227975) (lf 1135030263614505014)))) (node (node (node (node (lf 1204363) (lf 1835208) (lf 1204363) (lf 1204363)) (lf 1400875) (lf 2056415) (lf 3539325)) (node (node (lf 7453250302387237781643) (lf 127553751859214) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 26941055115281) (lf 7449927751) (lf 13087653934)) (node (node (lf 117108525670547) (lf 108864000450630) (lf 117108525670547) (lf 117108525670547)) (lf 105565532881064) (lf 1103514964915290292) (lf 1008900885000323100)) (node (node (lf 123158188507292) (lf 1098986071150592020) (lf 123158188507292) (lf 123158188507292)) (lf 8412670170696942895236) (lf 3440927) (lf 116561655726124))) (node (node (node (lf 10000343173) (lf 16913186940) (lf 10000343173) (lf 10000343173)) (lf 90673421238059478307651596) (lf 16980353237) (lf 1134996725959720976)) (node (node (lf 112711552966797) (lf 792718756635082774) (lf 112711552966797) (lf 112711552966797)) (lf 12282405043) (lf 128108541313192) (lf 12886237248)) (node (node (lf 100615985488007) (lf 1071965573368102982) (lf 100615985488007) (lf 100615985488007)) (lf 4362575925) (lf 2072827) (lf 1008898686111252510)) (node (node (lf 95119098552453) (lf 1098975077242109990) (lf 95119098552453) (lf 95119098552453)) (lf 1679563) (lf 3359023) (lf 117661167370286))) (node (node (node (lf 4764852231) (lf 1062934733338279944) (lf 4764852231) (lf 4764852231)) (lf 26941189349415) (lf 843843) (lf 10940039198)) (node (node (lf 10671480971) (lf 1130533259848810532) (lf 10671480971) (lf 10671480971)) (lf 134702591025301) (lf 1135037413930598604) (lf 6346436645261274316816)) (node (node (lf 1302683) (lf 828744803935240200) (lf 1302683) (lf 1302683)) (lf 4228243487) (lf 9408965512754617893054) (lf 14362591262)) (node (lf 100616656707719) (lf 1071978770662473870) (lf 3350935) (lf 123159530864692))) (node (node (node (lf 2751602697) (lf 882790748511567884) (lf 2751602697) (lf 2751602697)) (lf 131403519221903) (lf 1990819) (lf 810742501865848876)) (node (node (lf 9731940489) (lf 134151559929894) (lf 9731940489) (lf 9731940489)) (lf 135802102669479) (lf 16577896691) (lf 900819990696345616)) (node (node (lf 10671546511) (lf 6493929531958414721038) (lf 10671546511) (lf 10671546511)) (lf 12953575601) (lf 3178765) (lf 1008918477991936040)) (node (lf 101716168335497) (lf 1098999269653364932) (lf 3514795) (lf 1135017070146060352)))) (node (node (node (node (lf 1597587) (lf 1144052857240010876) (lf 1597587) (lf 1597587)) (lf 15772000427) (lf 1728667) (lf 774708755769425936)) (node (node (lf 42333143965709) (lf 1130534357884059662) (lf 42333143965709) (lf 42333143965709)) (lf 106114751783085) (lf 16577798375) (lf 1135006073083625524)) (node (node (lf 810733704834072708) (lf 129754721378412) (lf 810733704834072708) (lf 810733704834072708)) (lf 516139) (lf 135805995245751) (lf 1008906382558543900)) (node (node (lf 303139) (lf 7305658333195195957270) (lf 303139) (lf 303139)) (lf 1468229558381068294) (lf 3195173) (lf 1135017068803883052))) (node (node (node (lf 11074117765) (lf 1144052858850623612) (lf 11074117765) (lf 11074117765)) (lf 95119232770189) (lf 16980353181) (lf 878297595318222876)) (node (node (lf 7527046286980976582794) (lf 1062934734277804054) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 8929043885775664726162) (lf 15906726091) (lf 139651399835774)) (node (node (lf 819742003734659206) (lf 16376463515) (lf 819742003734659206) (lf 819742003734659206)) (lf 4094074909) (lf 8389501021) (lf 900818892124225566)) (node (node (lf 125906229502117) (lf 134152767979558) (lf 125906229502117) (lf 125906229502117)) (lf 59928551661581) (lf 3244337) (lf 123159530815534))) (node (node (node (lf 9597689991) (lf 698136016963354636) (lf 9597689991) (lf 9597689991)) (lf 61026184060943) (lf 1925349) (lf 774711499381112872)) (node (node (lf 9346855575561) (lf 138005219409956) (lf 9346855575561) (lf 9346855575561)) (lf 1098979476296319124) (lf 1135037413527748780) (lf 92368640737296)) (node (node (lf 10478020865789331144716) (lf 6494001586253917896712) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 12953575599) (lf 1024065) (lf 6420241649148895789096)) (node (lf 8486322024707362447522) (lf 1843401) (lf 3547567) (lf 1008911881861595190))) (node (node (node (lf 92918464454789) (lf 1130533258238197772) (lf 92918464454789) (lf 92918464454789)) (lf 8781505959783715651750) (lf 7315693605) (lf 918828892922937388)) (node (node (lf 11879456905) (lf 138001058758704) (lf 11879456905) (lf 11879456905)) (lf 135801968320663) (lf 16577880243) (lf 13422952464)) (node (node (lf 10671595665) (lf 828753600431046670) (lf 10671595665) (lf 10671595665)) (lf 581699) (lf 3375377) (lf 15033761832)) (node (lf 128104984289445) (lf 118211661586583) (lf 3244397) (lf 14362869824))))))
set_option maxRecDepth 524288 in
private def p17629 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23c017822d014e27a41c54a79893a29de24184b094eb0da419a4a7380c20212538c2d707ed03e601a80f894df287c5334a6d897a175a535c35d06f51f863a4812d0fc1291612d81d09487096c2be4529893e14a251bc455071528660fd84b2919f114c0be4415919a233c21241d394ce10540e94a0180ae27b24fcc61914cd27b6533849b04b618622bec0cd0afa074230cc5f30c2716b40e8427584ea183e25381e0821b0e14086460d895228da304c497148517de0338a008beb06944fc44c58a7a13122f8c3810bed177e0288a448baf0e044f645d58a6e28622a3c5471425058e0a8816282df054c0b7417382a605ca2a0c5330a8106ce0cf81b28363067c0d8416582a205920afc15102bd05860a8816082eb054c0ba417182a605c20e7c1a1039d07460d081d08a9b14d42a645918bbe16422bac5d70ae915a62fa85688ba717d42f845818c1216022e2c60d0b89158630985608b8f18642e340038c1e000a191c5d5064517462e983228ac3174419140038ac2000a2b4c5690005293e02b8a4e94d301842dd41d380ba074a0d7c47f035d299e02e8a2e8acf14dc2b34a0b8946282a280c53b0a01088e0d382228a9f14e42a745538a72154a0f0c1a503c1077e0d281de82d705540b541c9834607220e3c1a3038d070e0d181c2838b068c0e241dd834a07721c9c3810725151629b85448a8714dc2a142bf83520afa0e0c1a3038105f60ab817c8a9314dc2a4439587020e52315c06d0c5528260368a08940b01a45024a1786d2285a061c539018527ae03889ea8bef0f141ca455587de10020b4c16907ea155217ec08f019905e617e8179027d163e2c783230bee17520fbc06303ee13e22d6c5d70b59291e07f808a93ef129425e84788c57069417f89f68837106c20542f7834a0bdc25481de89f3069452343f38c560dca086c4f9084a04341f9438d86fa0e32521c1a1149e09945214a6581be01e20f2c06d034a0bfc0f24001800201e2204c1a10811291e2548a468c230dc40c945fd8c2217f22bdc60f0af5295e116847d077e295a303c4e30b5a175c3034a6382ee05022e7c6190b9e0c8a138c271066929160d081ed148914a627b852894c3296c5274a5f8906292252ec0370109296e06685190bdd296624f84b081f303e404245bb806a03dc04245a78b76169a167c2cf0669295e25d84ca940b09cc502446b88d611b40104415882a17c252ac383090601041d483c90729294e224842494a3125c2714a4f892e0e7a526c4fb0669292e22a8a2283c706940f14a49897a136a523c2f703c5289624d8a228bc728942f141d38342126c0e94a0989462822522c25b03a1290e2f8841503a1290613a8a04947f0de418a446988d214bc2528a12882b17d42d5440984ba07421cec37f0739101e2038415081127b627b849108f1182e1bc81928ae717d42b944b5890a12d22bec5a90a33182c2be45158012001409f44df86da27b20a2c3af090e12ba0a1c1450022050a084c109023d118628c84610a29137626f845f09b9185630a85b58c1216d251ec4f70a251c9608481408bd7028439245318c1e17ac1cf41af833e00b411781ae8123024406d44ff93b20cd427f82be8a5b13dc28b44698a5a11a42984a3b834a079625481e494230d7c50845cb8c1a172a51cc539066928de295852905fe100a51ac091017528ce0ad8155017508760d3821d0041288e0298a229463004c23c4a2f89360e7e1bf839e945b0adc19a4a2b8662092a514c1a5094e11e2513c5630ad9286e02f8a1a8b3f01e42cf8a258c2215ba2dfc60b0b7d16ee30785ba94470dfc1cf80790bd6183c2b64a21893a12c21c5c37d0715287e30785ea943b067c0d744f98a7613e42124a1b8436025406d4a198a1a15122aac1090241030e229836f0aa902fe05f80070185285e29c844b0a4a154a50ac15306a604b40b845098a12140c23c45478a720d8c2238553094a10cc2a384bd024d284e2238a0e9423086c14f8282941f14e41b18554941b156441e45678876151a093c5370a8a151c27b848b08f1048e0918009024d02360d1803909260b5410081c681170234002808a8acb000c2b385648b0b18342c24a0b891207cc2594a09834a0bd40fc81e2940f0da42a84a05834a128c0fa81e08aaf14e42ab439787020e5a501c3810346011c010439987de10921cbc39907b20e5a301c60f0c05227e44f889d0849179e2fa85e6940305dc09f801701b527fe308859e8b4b13dc297456b8ad6169204bc15b012d27ee1e789fa93fb14e42aa49fb879a0a0a4fcc53903ca129c254855693ef12a40f149f5834a07924f9c109027d045e08d8117004127c6237851293df10d41fc49ed8a72113c278855493d7069425581e493d317942bcc60b0af117fe30585fe93cf10cc4f2c5370a8d278e30885e28b63184c2d849e18bce17d42d149df8b8a18342c545518a7215424eec21b04fd276e24f84ae897312142898469095d12de25b845d097127660d381a90669275e10d824e8c57176c2c4c6130b11170e0da824a870f184c2e14385870a0e1c21246298c5618a401049d5856a0b224e9c2cd13a3086c19a49cf82a210b40b145f984da0c8417445638c1e169a22dc5630bf2116a2dcc6090b7116de30c85b6939b0fbc1fd49cb8bb2164e30c85928c37186c2cdc5f70b35131626283310849) (ReplayFast.packedGroup 6 0xefc11687150d0206ec089878c8d031d8c0f6860791ea24ec25181e08757104c211815b02b2280c1e581fb00720cc412784bb0c0e1a0442083ab0d2f21b40f084a310f50eae0f683aa8d0308b4340868f877e1e92340c22d109e1a04342c8eb03c2128c494468184ba07b43af46078072056c0ac8a030046079c303822d0c7e213c072868111d6169e12e849900a20a742d381d08d03056c0ac8a0303e2245231fc3bf08fa295c300c6010c5b179c1c5460783ce12ec01c884107562c1c43643ab84ba1264028860703a107ee198824f02b20ca40ad81fb0c5a068c0d58a0308c60eac01086810c7e08b4584888110da09fc12e86968c7f104c21183cb06620554194887d128a2c2c13f88f304ba1a3c051863e8d030cc412786808c5b0cc4127862d0cfe1a060ac815b0d0919fe33f8b0510f919fe114822d11a919d633a825f04b623d233ac4230832104c20f888d04ba227a321c15b02ae190a316c1fb0662093c21181590652104c0ad8157121221bc48688c50c5a08bc1e583810042069413f88e10cea0994447864387ba036a0fdc331049e108c0ac841302b607ec484886f07562314117862d07960e0401081a511c2190c0f383cd035e240c2ce849b00ba158c0e881570ca20f441ee888f018e187a321c46d08ca2a8c482462d918a08bc0ac815b0cfe0efc48083810042069423288e1072a0ec41d78849041e07ac32e43ab90de2424198824f084605640aa841302b6068c501846300420f2c48081e707060efc23e802f12061a04321809d0c5a1aec1c580830bd221242ba8b0e83f70cc4127842302b20ca4209815b03f60eac1e8827d152a2c640d18a0300420f2c1c18b1b10da217c5008878963708b458e867496330ca4198824f03f60f4413e83ab08460564209815b163608b458c867500420e041e58b1d8cfe0efc475825b11252c6e436885f10d2096c115867496330cc412783ab045a1a0a54ac1fb02b2056c54a822d0d0b1a14341802088c705640ad8462952b079c43681e910d22a5443d4b17944e01e2231c1c50346118c010467f82b2056c33f868100412c5658a81e903de211a58ac8c303da2112588c8d103d223ba1d5c331049e07ec0ac815b11e62c4401081a311aa07a458a892b079a24d424d887d03462354114865d02aa18f40168465075619fc1ca809f0c3e288c0418856875721f40d188d504520f741e8861f01c2226a1d4c3ab0752083a58ac8f3034623540f4887d159e16742b18b1396260f3449a4b13893601745894b118662093c0fd88f310fa0e041c1892b126a00bc24d805d16222354114848103d228742ce8563162729141e8889a962323cc1c1893509360e04495802f08c607140f38939040a215c0728a22961b03cc06d41fb82b2056c0d2802108c62c3443e81fb11aa0714585c1f3127107ee23184a7127207ec0f381ef09660ecc42b41fb870224ac2408229005e0e0c49a866103f62c2c42b4b0f80a601e2586cb0904561a12585c05315952c262318b09045a1a12584c869038a2c1e0f888748ceb05640ad86750ce60082582c22b10d12c0e1e788788bab10dc2ea41c385aa070a09cc0a302c904ce099813900410c6e1f783f884731414285847881db0a5c03b80ec846b08e418d82348837112420d83d696030d0c04e816495ff0edc1e54afd887e2792142c339051a2bf2140c285064e0a0257ec219046d2bee26389e495f30db44fe41df8952077a57bc06903b90b1e2e282c695eb112c5074af3867a06b41654af1813208c2563c54513ca186e2458ac709b5153617a806d13e505d62a6861b02e92bbe2278a0e95db123c0e14aeb8ac217241724ae986420b1a573c493091e1522572cae5059510a626484290a812b962e285b2844f0c8411382c695c302b45704ae3894612ba570c0a900412b7e15381b504152b76219854495b70ba456cc5cb0b2d2b5e25381de95ab092c24781c695a70fbc2014ad1839a0b9a2e6c5b90b99174615a81cd0ba216e413441638226058a4cfc3270499160e2c1814e92c7124c0e145838b12160a4acc24b043e135a0e0c0430381254e2c0859880b7267c4ac805d00b6254a4acc99f12c601644ac499f809e0144029899e959f120454d4acd89360742565ca9b01ca167a544c06915112ace24d8ab28c1f01a43074ac98b9e17041644ac788de145a562c02707192ab60218aac95870cd4560c4fb057d2afe227855283c701b417a81e2957b010c24982d9038d2aee0718a229563038c5584ab98986088a22fc46f08be145a532c025009a299255bc3bd071506c601e816702120b040d8838c956b0b4c08f45318a6216722f8c487075e17c2559c029144517c602085f0956300ac511440989321022557c0fd01712ab6101848915570b4c0e34aa98932177a553c48107152a8624c802501be2a82552c48909612a8e1d784b29543099403c8a2703a12a7e0f384b6895712ac0f04a9d8202022a54dc02d0452287254cc101010d2a5e24981c6952b12240e24a5387de294a0d8c5e90ad606c2549c16703292a4601a8086951f120450e89e107192a3624a81c69517126c02e825d13f12a2613d84a713e9183e13d860e950f016c1cf4a7d82da065a52dc4c114f9015e02b8a4f04be296a542c2b705b52a0e1108478950311440be4a7f898629f6049822294f704ac2b249e988fa)) (q (ReplayFast.packedGroup 6 0x128c258429d81ca07bc56785a30ae60a745878934853b07bc56785a30ae629941e7889a8537023c12f80cc833f032442b41118076215c02280c9829a22b2052c1fb0662093c06480a5033e107c209803b006e0fe421183cb022208b414d83bf0f410a6e20f8413007600dc1fc822d02020f4444980e10dcd067e06480a50222067c1df884f08b6214a0cfc0a5019207ec198824f02220a74116802307220eac0cf85a10af20a6c053c08f01c2029a1c8c42308260e241e58794853b032405281110846104c1c88389077e0f2c14e4391909e0ebc429429d83f603240528331049e044411683d11086038414e884f07221e8214dc3d11085067e0d581af03ce2c542538853096a216a088c84110f6220c24e83b3090a12ba052c0c9014a04441e688788223029406481fb07a2217c43d849d033e008c071805300f215bc4f189ff053621a423f8110853705640ad8a03008617f20cfc87b03ce07bc5528868822319fc50e8868814b03240fd829b097602941e88896814b014c1bf80e5045a008c04784c51252011c02288d11152067c0f781af0b3a1684001857902220292262c0e5053912ee1e68930890f289c532429b853607bc23f8a9b0b4615cc06481fb00460f345658a6500a60f4444a445b893a051214dc0c9045a07ec198824f08460564209815b0536116c2438a03008606ec10183cb09761312265c15502261c52262c1550e2a1e3408988a689770efc48a44878046230c02881e701ca121c24e8145119611f41c585e300f1121e24e83bf028a232a22dc29b045a01d4198824f08b62c543b3445b845a0cc4127842302b2104c0ad8a0309120f2c22d81c30ece07b447b445b845a239c48a81ed0ad10a6e14d81f30dd50a6e064849d154a0a6a14ec3bf13d10a6e4648a09029622ca0fbc32d083e13e424340c983f6002c0068331049e108c20c832908260cb420f84c5019209fc14e81e703ee07bc25d829b11b224ec22d892089770cb420f886910f621d422dc489094613e4265429b8826108c0fd8419083e13141988329019209fc14e81e703ee07bc14d83cb0506008c005800d049e039422d84bb077e169a25dc22d01aa1b9222dc45b0c7e24a222dc49706fe08b425d84a309c6232448a848908fa295c1df84790bf619f427a845a89c7128c196841f09f2237424484cb88f2121e0e185008537011c14d41f7853a079c1988329019209fc20984190846107c26281fb0016003419681f70996214c42684a3090e13e423c8501075e12d2265c1f710820cc40fd8329019209fc27184bb04aa213c52b85fb0c0629442de41f783f600ec1988329019209fc27184cb122a07dc49744cb86620ca406481fb007219fc14e827f0046079c26583bf10f60ecc25184b51105132e23e84bb0c02132a271c859006e22bc49d892114120524460429d819207ec011829d0ae20eac115847f143a167430184e310b200ec49644e384aa0cc419484bb09c6125c2de803b13f6249a2dec331065227ec42845718662093c12a8329050615c42de84bb0b7e210452b85fb13f6180c52888508b7f104c2118389079600e433f868f10d116f642c803911b115c623e8023045628742ce85a10b46180c2ff85e70ae21a0444045718976138c52b849716050eae1d58047007621121d5c84f0072232a14ec3310652032413f825503f6008c2b8867f075611fc50e859d0b42180c2df829d06620ca412a80e5110227ec25d84e3092e21e22b8c33106520324141825503f615c4072888113f612ec43c849700a6138c1cf85d30c0915c60218255004616f42b8460785ea14522b8c15b02b2280c03c856f0ae2278c2df829d045a17f643b886108fa2b122dec15b02b2280c0298b030b7a0f3c49b45bd845a0a742de85fd14ae169e1e78926875719fc43488d901ca0a742de85fd14ae232c14dc045114205640ab8147119222cc17a813e819307ec198824f075619fc064829b0c0e1a1442280e50dae1c342d388c28e1b0eac14d86850dae0cc4127867f0ece2344375c1f911911b5e0f38b1503c2128c468468585360eac34281e7162a07bc0f084a310a51a16303829b0662093c0fd83ab019219fc0ad8157035e16842df86850dae1a5c42146d78c0e0eac072867f0662093c37583e30f4d1a5e07a80da8c0f0a6c198824f03f60eac064867f004621a4420847f03de28742ce85630c0e1a5c436805108111a5e43d81f910e9181e198824f0ecd0a6e198824f03f60eac064867f0c0e21a414d81e703d21a5a14dc47f004605540ab8a1d0b4216fc32f885f04be0a7414d86bb81ba184232fc15b02ae2c32303c413084607ec01d83cb0662093c1d580c90cfe056c0ab86070cbe06bc2d085ff0b7e295c3428b0d11251a1612f80e10539197e01d815b02ae232c1df87850ec6097c03f80db1115181e01d86070d1e232a303c1e7007607a43d283bf0d09032633f84230826220446c86bb0192216401d83cb125a0efc3b181e90c0d032635d819f1102008c21181550826055c07281ef0dae06bc32f875f0e1a1ccc2d180c9115e01141e5892d0ad30efc3b140c9910203d444e808f019204442b446bb88fe22040f381af0b46179c35d803b008a21640a688ae8d772204011892d0d030efc1c543ab83f60cc4127842302b20554209815b140600e402183cb075624b44408859115e) (ReplayFast.packedGroup 6 0x138c588891b011a24fa271c1010db1131602280a508460cc420c832909060ecc259849d0946128413f865f07ad11f60ac815b070200ec010429b82b2056c32e8661004107de0f68a24833301e42b789e314960e2a07ac8d912422ab4457405b83f229e2024c079144e1022022c02d03ee016c43d893b10a603d4024804511de07b402884090b5214640cc4045870624ec0ac815b034a00840228043125223440f78acf0b3a15ec0ccc19903870f3c44b419981ca013414d404981ea016c429802d10f603940fb893b066205640aa832902b6055c1e78283112e097c0cc80491406092c46882290ebe1b84107821513d60c341f18196809300b402d885301ea0cc40fb8329079e0a0c0cc887b112e24ec1c1815902b611f40e188ef034a008402481f11235070e047804d01ca070a23ec02d00b6214c07a833103ee0ca41e78283033221ec44b808f1276013407284ab11de070e24c8a428333079c0f684ab11dd03d602d8853005a21ec0fb833102b20ca40ad8931033209fc14181a501ea0e040108045029a22a207ac93b1262125c42980e5004a0ed40ac815b02ae03d43148a2303de234448d80431152051c0dbc6071175066602d81f7127621ec016815b02ae015c34b889680b706640fb84230832016c25083d680b7066419881f700b6092c0528483036e070a238c86d11ea23b402b888c836f068c0ac815b07060eb401081b709651006012802b10ed06660ad833100b6092c0fb81550652055c07a80db04fe11f4505405b80b6066418d43cb83f20dea18dc15502ae0f6c0ca41c3884610641eb419987ba016a0a2c9f109b1016e052841309ba1514052848309b6119c0fb833102aa0ca40ab84e300b6051413f81bb01ea0dec0cc41bb83f212c20a2c15b02ae0f8406d405b814a120c26d84670a9a029424184db08ce12c427183ad03ee0ca420c80a513fa056c0ac848309b611c4239802108ce11bc0a28413083e016c29585290c1a100c17c820b008606ec18d851680b70ca427183ad014a056c0ac848309b611c42398021028a070c016815502ae0f2c1f5805b06f6065a02dc41f08321004262802302b2055c0fc82030282016c03c856f13fe221449784f511b90f2e27183ad083e106420081f7005a070c262833106520a0c1e581f90cea1bc21e5c1550652055c1e544e3814a120c26d8467095d051624183c309b6119c0a241c3805a07dc05288410906138c42682030386216a271c4f909c515360f384b089f321340fc84f910b9138e422822910b20cc4194884704fe09743c541f7814a138c2a681f68ad300a401288688a9b120c524849d07b212ba27ac1ef159d07de05284e3097600b443d88531252009407281f709ea234456784810b4615cc5658a6500a6153227ac85309ea014c026854d92620f5444b44f5891e29241de81f7097624a403c856f13c60e2c22a83cd144624c20fbc4bd03ce07b40f788ef11a2246c0d284a7091e118c0fb800d08f1138e01684e309ea21ec2a681e703da23bc48d84a703c6052c45d454d81ca0f34498802500a601e42b68a1f07391406198832909e60f4413e44f5893a138c01680a50662092c247815b02b2068c25884af036e00841e883e1098a18d2271c0a50662092c429849d091e12c4101884c8997127425744c581c6039442f4057811e038402b44bb897a12341e184da896b12d425384a511f112d64a584a911e911ae25e8a2887970dec0c9402d805a24121dfc15902aa104c20f812114e2047a1c4c48d03f70f0c1ca402d90de056c0ac81fb005a00841c08901005e0e0c4818471071202942418331077e092c46284db09020ef41c585e1143e23f425881f914ce23821dfc3bf096106661ef8198877f080c47e402d90de068c462802d0662092c23981fb0712029424183bf09b60ef40d188c5075e0eb4480890309020f2c2f0838a8797069453788e0871305640ad846a83f70294241886f06620e240f383cb109207ec53b846709b6092c02181ae88fb0f7c0ca41fb890607ec1ec84b283f70cc4194849d0946128448688e104fe240c02881fb0c86223c047826514c10f2e1c481e7014a120c1d984b3093e24421c4c389093a0294241800b001a12f423c83ab921e13dc4884389875624041e58849004621bc1c48043118a120423e847f8ade278c1c6447d82b2106420f815714ca223c0a583cf11fa22dc53189f305f210021c4c38907970eac052848310de0cc4209841f007200dc12583f907660f2c2518a188797243419881550652238413f865f111e09943b587870e3201fc04e86ee877f120c25741fb82b6055c06e80df01b6223a088c483096502960fd80a5022224041d5c045114a00ec0a6884882230294437890903f6044411788c50072010c1c4c849035f053445241118826108c1c483cb014a21bc48483bf03f60cc41278111008623f448788a505aa132c3c641118826108c1c483cb014a21bc48483bf08fa07ec0118331049e23140888849009223f41df815708fa0e2c2f4856b035e07ac470854d053b052c45b4111918a055438a8023006e229408981b30c5a168a052c1fb0662093c2118413014a21f408883cb053a215c01c867f0756116e1d9893887570eac44d815501e61b8c389809f0f290eae07081010dc50a7605281fb022224ac43e8023053a235402180c88723))) (q (q (ReplayFast.packedGroup 6 0x23540f588f31412247a064c089125604ac46a8481006606c40644209825e24d4029812b11aa281447981eb093608220cfc12b00060cc40aa824d005a0f6405f412f80060eb449c412b927204ac556891e8257000c49c83b3033d022600183af1271000e044829b0636215c001806900e2226c49a812b01fa21f4532856d143e012c1ce412b8112000c038893506fe01b445f806911360c6c42b829b025624ac0258157040e21f401280df14ca023c36986270db615bc0eb8565025e1bda001c31b10ae0224001889b00ce052e0a588be800723cc18d8857053604ac4958089000622fc037893509360e8c103887d004a037c51143a3820a03f4484887d090e177a001c0c511e60c6c42b829b0112012c09480730746037408280fd121221f412d802514ca023c001856c87470c6c42b829b025624ac044804b040e21f455083cd12890c6e14d81570112012c20c841f00be018c03280610202226c4798935117e100c24d8a870e921bec2f980c70c250a6e54f89388257022414d89090636018c0368857117e0e8c0f7893911aa04ac48f43a381120c6c031885700560a6c48480691136038c0258005066205540ad80790ade278c4ff83a308aa0e2c49c83bd141623541268a1d018219fa1d1c089063601c449a806911360a6c48480631562215a18dc29b01120c6c42b802b076224244798857074624d21d8c29b121223cc18d885703da00ac044804b06620ca4035806f113609f445f825b01c601e4376856d01fa000c047887c874707b4025849b029622fc033889b01c62c5c2ef431b91e60a6c484808906621064194841f00be0194030889b04fa100c12d87b68537247c139c157020a05543054089811224e2104c15b02ae036c12a8273073e1864479420780820f1451940a5866205540ad80bb017e00fc1264089814a081c42b82090111081e05285f11256055c0158207063623cc02883a3053624d424d8a670e6a288c2f980dd0b5a074412a80c70122226a14dc4a105350e8e0f681eb1212235401f824308c50c6e10384a3053712cc2428946840f081c47981f9123d081e0528207053622b418d88d51212079c02883a30bc2158c2048b1312890e8e2f8892b09022b1218dc203123d0a6e103833102b2055401e829b049a06d408f429b82aa056c5574207840e247a079c5f1125600ac0aa80bf077a2a9a052c87d014a0a6c49a83cf079a226c4a2808f0636215c06f804d096e079c0fa80f311e50c6e18d80a48537029443e815b02ae0e6c14d88f300ba126c53385f3020a16b42ba8a9f03a2095406d889b14ca215c104808a86370824523429b884610645028a4107ad022607d803501110826198815502b60814104802d049a03ec01a80b8839f05640ad81a500e200820d0c4810066167c50e412b955a051c45640f384ca12642be4003834215ec2b181d1039e032c22b812f00050396221817281c301c425540d18b6a1772066c15502ae064a053c8ef03da241204dc48303ce296442e402f805a00bc421806700d6011420c841f08060344382407f8906132a017c849005a00bc4288071108e096c19480c5066209f4420807f005e214401683a310a6120c0178851094212ba040c15502ae065203fc24f10ae08b43c5402f805a01fc423806d0832107c1cd84031082212402283310102097c42c802f049e215c11686e907c21e62017c02d00da2104424804b0662026c42981f304962114114802e813729e44294081805a210404780450096033428c85ef073900be25d8419083e0e6c2018799005e297c1da402f877a0f0c427802f014e15dc2bc8a1f0bca28dc1cf407f909200b400281cb00fe079c58a8853109a12240e382d510b501fe01688490936210404780450096290a022c04500fe020407080e31081020603f802d0102210442f80670296219a013c15902aa009c2b48ab510c1020603f8045005a012c072884300d601a4428884701e617cc2d6809b01022172079ca2f108d026e20483d110b1020603f804503ce2c54429848914b101fe022802d00c2017c03f886701c2222203fc15501ba055c0c9832906f600b40aa80dd02ae064c0318005010201fc0a488a280ff00b400280dd02aa055c0c984190102011402f8061083e019420183290662018c13e807f0292221a040c15902aa0efc08f83b1061e022a03fc15902aa055c070825b0e76052409688610f5e0c2408f404581ba00b4025833102aa1064194841f02ae21bc022888f01be2124030806300ca22dc470827d1206100c0d0849b032a01fc385809f07b61d3a03fc37f011e031c1cf871b0bda04ac04d8564808b017c033829d109100b6022807f014a0234016808301020cc40aa83290826107c0ab8193032a0f941bd8201077e0c3c12583f9053501fe022807f02020c6a03fc0a506620114079803904960234016807f006e05541948413083e055c0c983f906f60c3c14dcac709b907ee02a8a4281e72a64022408d891a00ec1d881fa805b0114016847d011900b6262887b005a0cc40d1800b034a092c4688b1104520a6a046c4c5011a21ec016804507a2225c0708413083e040452e83f90e050236262887b008a00b404680f306620ca414184e281e70114079815502ae06541ef808a89c7011421184190cbe12ac1eb408d92760cc419488ef04fe097432f889701c2) (ReplayFast.packedGroup 6 0x1d41e3808b018203741128249038901d6015890300a6106420f802d008a01e42b683ab1222287c24f8a67096223840eb806d080614ba02dc3af07110106020806f0539010601e8025000600b452a804080af0ef402b404191fa0efc0d7403d807a0104053890280830014016803d0006009404d805311fa03fc4708041093a01d412a80f28083238448680b50c12223a01ec0050046009404d83310652029c01e84a30082016c14181e103f2245c4908891092e2aea02dc003004a00f42518005005a0554194815701de06540c983df07960442020c003004a00f4002802d00b6010448a8003004a00f42518005005a01d413d80a7001a120c1e38a49015a051c11284e1007e008c04d814b01c606ea0a5c09b02960684466414b8136000c03c8a230ade11544ff8a1d033d00f601e80a70006009404d814b000a23b401188f5016a125c55d888c807b029c00280250136000c0e58051029602d433a803d0ada158c20481d1093624da01ec005005a00f40118079029a06c20a5c005005a12f424e850109e201d2079c49b13f102d6198832904fe00b40ad815701e2036a053c025009e000a03ac00b001a120c20984bd09e6029c26b80b509b101ae089815e809f128424183ad095d012607e808a804b026c198832902b6055c482804f11de01ac4988025000a012406e80e3112e0f4413f80da8093126c0244025809e23bc0288025120a01d400181e311a2123c04682490392084c16a893e80d7013c4778051004a241407989290056026c001815502b60664002806b0296078c44b807911a215bc2b6824913c6158c0608a45077a28da0ccc383004a05640ad819911a2068c01f80208333009402788ef120a026c02880f3125200ac0e180790ade278c240838c809f0094482815703320e0c0e781c303da246c02781b68387038c0e141ed804a2414079892903320e0c0e7803f11a212040f6419981e624a4015809b000605540ad893100a607bc4688249007e03040a583bd033107be02980f3125200ac04d800302aa12040f780dd01c6225c1e383d1017e24ec11284970a6228720f7c48100a607b6015809b08fe01e20f1c0f312521204015809b000605540ad814b00f206842b7822513c62adc06040f38136000c0ac815502b60e0402083c9018228cc112824901ba234401481e311de06940e780211262012c0348079112e15b450f8a4f1276250c25a80f283c700a406e805100f215bc2b689ff0ac6287422a85df01e2225a0e2c1a1118906ee547888a836322940718886833f236446e88db097a13dc2458a2882970374045414782b6055c0298051009a23b444a827b01b5015e11280c0804f092401340498046288a013c3c70181009604d802d004e01a402b802d00960114482887b11de24ec012804880af0f44013c02700ae24c2095c4bd0026005420980a7824e1064194855280af00b402580450136241443d8897004a01e42b6856300ae22ec03688ef0936177a02bc003120a225c43d802d00ae24ec25e8045014e123c0138013002a01d4209812900e6250c2538a290256095409384bd09e6135c1ec851b07ba1bea095c04b0136009403c856d0af60bf2053c0271262029c0168075041e0764022804b013615a400180790ade27fc009890511a221ec44b8acf00ae24a449d894301e729b449f40cd9116293c46c40a7813628ac02281550dbe21ec3b3871101460f743bc4071893210240e88265111d009e016806b00e2012c002804500ea029c10983cd120a026c44b80270ada158c4778aa91275009e03c8a65004d029e482802d00d601c404d80a7079a19d2053c329005a01ac198807104fa011436c83e10ed1026e00181e70136033409580a7028e0234016807103ce03340958147011a00b4053806901e5051e48281ef11a103ce0958423083203cc1eb412b819a022442940f3819a079c05384a71236078c07981ef11762344247808d005a00140e382d3028e22a2079c905019b03cc09581e7019a023453c802d00de108c20c806707ad04be23888e0825702240f380cd011a00bc016812b116e219c0f688b514f201c403488c11172015c444412b8826107c066808903ce0234017812b094604bc241802d000a071c16a832d06520c1c20c84a10816055c2a287e108ce120c0aa815709ae0f941f38194825f239c0f688fc8257079c53b408d807e0232066c089019a032207fc4a3090606ea064cb1511c223140f588488137000c064809b019a03cc07f88f903d6237207fc1e70906091453b846709b60f6425b40f38906079c52c40cd83ce120c1c8409b8112026a064c27312350236247824903890226044891b03ce0ecc54e408b878e28ca044c1e708461064044808b00be019403088bb14f20f5a045c08b03ce16ec016408b82aa055c07f860a8113022c0448035000a03341bc802c81170224002803501fe00b2044c101011a079c04583b3077e052445440038006022422d885681130224495812b11aa1204019847f01920374097893500a60224495812b11aa00cc03c81ef020a2422064c14b000601d40978089076a24d4029892b0256235401981b101922acc03c81a111e625242b7822500da18ac4f181f501e600b2064c00300ea04bc04483b50192226c0338209033d03260018075025e02241da81b101be032443e41b18256)) (q (ReplayFast.packedGroup 6 0x1bc03682ff04ea281c5064169865200340b48285941a20ea0b4c05b018618ac066c60f008901be194800d02b62bdc066877f0f861d64063806e819b0034194817680df01dc4a8400d850a0adc00680dd065220ec0ca815504120e2418081370606283429c85230a4a147419a80cd13b208ec11e81b7025e0b6c0b485d70a221c94242806f076a2bfc1f64285801a0a143f687c301ba07343ac80c712fe17dc096899c82f712c4510849f0aa1003641d8157001a0adc180817b141a0adc10483030a72148c28e89d9066a08ec16d82dd05760b8e287882e8577144423c83f50709003600687c281f30d1c2c189ce801b1fb400683290efe03ce03b832c801b0a14194837f10761fb406e81cd02ae23a450689d908a603e409b806114e629a415d8a5d001a06f4079808d09160b8a07cc1570a72114c02d804513b2017c04280f914ba00340de80f305c6122c27b808c850b0ca43bf413780c20a140424131826e025e098809703390a160de828482ef077457b80ab80da2a0204bc157071208740108335015610840bb8096871306f408c82da86ff0ca406e82b086fb20142ac883a865b07344b0432984f60a94400431d89c227f20b3c0b302cd06be56b81df0aa1059e0b380ab035e0b6a18dc2db1526170a183c0dd03350bf62cc80c70b72099a0e8c2e70642099c06281d102f90bb609682e885d7170c166c32b05b504be21c812e8573017c540429d8886285214dc0dd03390a1601b82da84f7157c41d41bb88a60dbc0dd42738f8a1d6c02a87ee844f089c3f742658b6a1662066c155019a0cd2079c0f305b5097e225852e81a301d4068828481af0cd402284c301ad07161c28126837707140dd8138848b1efc0e687e6847f0cec02542278f0207343e242138eda031c39b42098a7a087c19a419988860662103c5330b62158407882b3040e20920e7c1cf0f85081e16d843d03562bc40b541f98566173a0fbc35702e505660ac82b913a107d64c08af7136507be2da858c83db073438740d781ae088a066c23f0199078e08a811900410746094802e839f031c3ac41c583ca17d4034804483870a543e141bb951217d4036817c836f0cac16e41b18d8e1b2423c41af85720082088c523022106864ec8a830669067e15d83348333031c0b941658e52012c4104163818a04a4540415b80c607720a5c21b004a274c1254147849a0b3419a413988a60dbc2ab412f823a05aa095c4ed08f1044628e847881e313240784055818e0152083c367066903fe2168b0081e70cac12840f1814208da066c16705b5022e21d808a81970cf411340b5867e058a018c031071902c61a1807c80af0d1c02b40a7868a10a2038c45100e1023e21f8544811b0d8c50789f70aa5022e1e189e480ff2ba4118407d885604e203cc42b07e604e203ac33905320dca025c42b009501c61b580d902f901961a9812d02de16642cb85b90b9617e202ec17312a603aa02dc45306de154a02bc42d02c90156096816e80a701a451d404f89aa159a025c09f02c9012616d8115043901161b788ce80670d2c1b9402f85da0c741754027886a0edc5294025804a009c4298003008a0cc41948049050609f40128027005e0f1c04d808d0be2297c422884f044a00cc547404980920094013804b009e128c0f081f91099013e012802710a5012e012802700060114421884700aa012c4288849013627b2025c04f10a501260138025005e000c0028048808b01140128027005e026c0018155078e022c10380bf004600fc4278225151e2112022c025004e03bc01740278202009a015c15902b619a43338020804f012c0018027005600b2013c0450096026c0018419083e019403e80610806009c36e404580a600b402280650832107c03084030df500f6240803c80a7012c0158002809b02c426b404b800a00d4016404180ba03ca01ec03300e900ae07d808a804f03740458044804b010401e802506620ca40138383039e0eb41e7827d079a19d43dd40278006009401e802700b600ac020809b124e01340168045009601e42b6856300a601a4476840907a224da029c4190056104c211841f0006009401e805b124e013443c8041004e011404d802d009601e42b789ff09ea10542b6857b0ac60df41988329112a014c0478937050601c412f88ed019607cc036866314f622e2026c09b000605540ad83c7011603c406080dd112a092402688cd005201e42b789e302aa056c0d08057154d014e05a807e8057000c012803d00a6009e014802b02aa056c02d8401004e232a029c053007a009404d800302aa056c05380ff00b60f1c04580f101820374112824900f215b450f80cd0342224c527892c811b07cc04640ff814e000c0128483097a03fc1e384d681ff00f4053800301fa05540ad80bb09aa02e207ac0151461029e001802501fe029c1e880b5805a120c24e84bd06620ca405a827d09e60f6409584d6816b29e40f98a2b07b2297a053c0530136011403c856d0ac615bc016837f0082009421184190826107c05380b500da288c22a8459092e220444f88c11596023c2b2810701e903fe001802500fe014c04d804500f215b42b180410906029c57180b5873604bc33a8acc814f0114016806903ee288c24b88f480eb0e2c4f08a1c8083000c01e80411206014c0128483013605540ad805b1202) (ReplayFast.packedGroup 6 0x1dc0ad81d0804703b40118181006a09ec40140358abe03b401181811001008e0768165001a03740cd830f06120dd40f08049035e1f0c0118219006a1d6c1ab8272806b0864006816501ba066c18781e106ea0c2401a87410ee2031c03b81730afe039c04c812f0fcd00d61a285330432059406e819b06ea0c3c18481af0a7200340f0815506a200d4109873702e6054c02a85af0b2a166403080f10ac216e43bb82b304da10f419a84e102d6024c1118a0f0aa211bc233825e806b086406e819b06f2073402f807712be297401a808502d61454053843d133604b43a8402381ba066c1bc8309061e0b043c8876500ee017c0114049801a059406e80ed03360c3c0f0837906ea0c243bf87a70f86086410a827300921fb403b80dd039a017c0708a5d006a05ac4b9843d014207e2076c16501ba0654076819d061e0c241bc87c30fda016c061836f035e00340b2822702321dfa113c4a503c2055c29c836f13b2037416884f7066a29fc2618223000e003c00d8095010a11e4037850f039a1dea01dc2c10f121e443b280770076008e08c82d5004507464af82f712cd03b6006816501ba06540ce830f06121e9c1b087c30fda03b4506883e81db07842ac82090f02089c22881d10afe03b2103c1cb060105960b28155040e14e417e843f15fa0ac41b780c313b212f40eb42fd9076157c17e42df85b6124c16f4207840e0bfc0ef880485ff157417ec20710010ac6183820782c205940c0828506c60dec14482070f8a1d6c063844f141e138403287ef142e20d2103c16503020a1415887c30eb20d8c1bd828904320d5c0a9834505fa1654103811d105d0bf61ab80550fda0bd650b883285d7166c19142b98b2e16140a742738eb609cc11382fc83f3156441341ef94b60cd20b2c72d001a1f0c0fc82b90baa150c2a284c708761e9c1a1809d051e08640b281ef046d09260e5830283f307e439641d186b216dc2e381d083f320ec00687c304ea0ae4158809d043207e415b824880cf019c09f424986860b7416f81ab021e09220fcc219013a0d0c006827502a214cc07f85870b1a16d411881ab0fda0b741a881f8849309240af42e383be200216cc00d0f2615743d542b985360ae4018828502ae0d8429c89d90186016c36484a509ee13941718478814f0d14053861501e104ee226813b02f90aee1a883590fe105ce1ab85930b6e05cc136844106390ae6286882e82cb0d0c0b242b1801a1e9a13ac28f0f4d09260f78230812f164404b421586ae0d643ae42098f52027439741f5883a10441fc41e183c20a3c149876483c31db414b878883bf157441e41d78a6e016c0618453094a07120dec2d9049205aa0ddc99f06f506de29b8147049a104c16a854883670f44022416985ae05aa0b3c35f053e0dea006c00d02c31754417413986c20dea088c44f13fa154c2728110826f142c269854280c7027c0b0400d801a018c1af836b060d03361a3804a80c70034031836306de0c1a055c347139d018e13d837d001a0dd4006806306c20c9c19280dd019a02aa098c4a3042902ae006835d026227ac0e5806315ae077c57b81dd02b601b41ae836101561ec43b88741018e04da055c0ab04261cdc096897a815702ac09b80c708361d52055c73d01561db209bc29303e904c6031800d06c20c9c19280dd019a00341b0835d02621ec43b887410fe20a4c06384430ee20d2403b805c8263018c0068361064a1dfc098816901ba1cf403b812d133a04dc4b04131839a1f0a066c1b50635018e1bb800c806f112c57c403181ba0652006c00d1076005626f8a0c801b20ec006803700620124183827b1076003401b80310092018c18581bb0029018e02482f700c60bd42ac8805019a04e2024c30f0612056c17b8ad703ba01b40bb80490ab215443e340498ab215443c187f10eba0a4c03b812d12a900c613d8801006e00341878309006201243bf87ed0f86017e03b8293039a038402f81cf12f9046614981cd136d018608e877a80930c2418787ed0efe1f0c01dc07700c20382018c00d006e0c2418780490efe1fb411282c100ee1f0c011c0dd0526073407089ab14ba02144c98023007626d424081b30b46179c01840e1852607344af40978c2e1502024c0dd037a0b54042877f009201a614987c2809301dc4b24035806a021201bc00d04f603740b386b50d6604c403481b5006e0adc0eb82db033a0464024403782ce03740cd827b02ce00340988069036a00dc070406981ba06dc0cd8069056e1acc35a80dd03c212a404b8304836f1ecc3b9829303ba2bdc0368981018e2a043a1413184f6059c0db87df01ba066c15b83010d661ad406e8130836f059c00680dd036e06d4105819b006f00dc13d86b30d6a03740ce8061009306d402441b784f6059c3d9800d0ee607340b4c2931365059e006837a8093059c2e1832b0091038610a84a300d227d2055c077025a255a034c0690155037e149877e80df257c4be80df12e5018603082b8806f06d401b803505d5018e0ee806d15ee0374540819a802b1564402400d802a0374006830906160ac200ac00d065228fa006c83b065200340d280e100de0adc0b48275060a12a40f0801500d2018c50681b7057605ea0dbc1b7039e225a0dbc539056e082419a8111047606dc24883b5102d0aee0df848505b909d641d8329001a)))) (q (q (q (ReplayFast.packedGroup 6 0x1f6c3ac833d04320854072815305d5077601d818105c5056e2ca85990ac216e4159824904cd04ae41d815b0f4d03ce27d812a81b3006400980da80e30dbc038406b86420acc103826680770a6c06e819500d603cc01d81d7086e1dec396800d0fb60a940e980d883af0d8c038c53902ae27644f284cf03ad01ae3bf80710e5a003403587da8397277c05a406b80d6162c2e281ca835f0cfc08981af0169072e19f826a803f11d400f82be8387005c00480ba82ef0cfc113406b867e01ac41d415193fe2872079c0f3053504360d181a50419042e0e1880081ff0d84189837a81e71dfc079872d007601c414280d9809e044c19f87ed104a0ad40bb804a80e300ec15281d280d7044c4e740498396077201dc7a705361cb406e81950686012407f800d007601ac144808103a61f6c41287ed04be01f2035c00d0fb6037407f8049007602fc3bf84df0546027443881d306861fb40358355107901ae0a8835f0546074c3f6807101b20ad409482130b8e173c1728217039609f201dc35f0a6e055c4ec809d0686003401d806b051202040e987db107a1fb429a835504f6044c06589df02bd01ae00687db013a0d0c035843b0a8a159c26884cd098e0d7c29b815713b202741a1800d01ba16342da8237042e0cd427d81570a6e114403880d9021a0e140858509014e2b040ed828683a70d741374049809200c2074c4a108f1012614d82b10e2e00343c7833f01fe09cc0ab853706c2276401d87a3009616342c0858702a21e2406e80bf0092030c02d84a508a609d407480c5008a079427281c5022610dc091896b10c6098413183cd0b9e25c415a81d285631f0c00680ff04e6055c29b836113b200ec3ed82b10e5a0864147800d00921f6c06e80bf06f20aea158c7c306c203fc13981570a6e2764061805b094a0ac432384e5024e10dc39442b184320d841bd828901ba055c29b89d9007602fc024800d067a044c0af82b112dd09ce13987a68577044c1a1815f12da0ac62c681230b6a10dc57d823684e71cb43bf82730f860ac404e800d0fb608641a1883d0a6a09ea158c2bb0f620d543e3427b82a21fb408982b50b1e057a139c0ff06c20c341bd8273107a0d643e14273851200343ed883d061a1f0c29a809d0686054400680dd043201ac2c3858d0b9e16d411b8231098e0b0c2b389e5017e10dc091896e84e30a8c1af826f861a0dea136c3530b8e164c172816f0396031413e4075869601d201ac279006903fe07f883a8427161c03540ff841200343ed872d04260d1407f858b0b8a09ae08989d50fd9051624581448427003438b879104261e3a12fc113056a05da122c2b5044f044c16440239076008c104c2f514190776137831f04d503ae21680b48047008c3b887810e1e10b4006876f056a0d040ee402381ba0674011800d06be0dec14f80eb0fba1cbc3f787a904120ad419f81ad022606bc0af40eb80460d7c1bd829f01d61fb2011c0dd004606720f7c0471519008e011883a835f162c2e282c480471fb4011800d044e0a4c0e689c5137e0ddc0d78a0c80471dfc3f6802303dd08f60d687a683df03ac41d40f98b8a165a075c72d01e60d0415a87a7035a03ac07f40f3801a1f6a075c2c70b15008e06e8023033901b624285128047059c00681ef06f60a24018806d042e08f4011876f0eda1e043b8870f06820ad41a8853302a2044c564402381e606bc06184e11076003412287c90e3e008c2168113016a03e42c681290b02011406280ea848b14cc006822706a207343ed834111ca1742113c7ad0e3a084e1a082b5085a077608980b502ef277c16440f3907600343e182bb0fda05dc29981cd0fb60d0415a88e5137a173c29f8587016a1cb2036c157001a01b43bf800d0f8603cc3f6406d82ae2bdc0ee806d02fa004420b8ac281e7073406e88e9066a2b0407981f98012004404241ef86c200c204bc42d068e025c02b40df81be01a43b641ed8032002c05d41d1853a20f2095c4e70255043606c807108a20e1405381d109b612fc08683d707420fb20f0c00f000a02f20e8c07108a20edc1eb842507fe0432006c1610019067e221835b02e103961ad80e482cb055c29c82710185056e2648824801b20ec00a800c827701dc3bf4119825a1d52078c38f13dd03b61dc8a5281c32b6417240d188860172053c4e909de11e204ac53b033d02063bf82970f4d01be13d880080bf10d41cc404980921c5c04f87a2806b025455c402380ee1dc2006c0dd004614dc01a805f02aa066c006836f00c32764037400d81ba00d40cd802300be0554006853702ca018415b836701020cd2049c0e7018a04ea040c43f15fa023c52d816880c3018404082bb006a008c02f843f02ca2bf404784c705ae05ac04c80d11001020601a82d880c3037401a819b0046017c349806100df10fc0aa8afd03ae12f40614061806a1ecc2ae87c680bf0a6c01ac0230a6e059400680dd06ea020401a843f15fa023c16b82d103de05aa01dc43b0ace13340eb4035801a059418780230baa1efc01a80770ef500d606e8195006a175418781e101020de41ba83090a6e00ec21d85670a8a133416883350446296c003800f012a0774042806f129e1fb404e81ec8077078406e80bf009200ec3bd4049813a17aa01dc94f02b609144b94035861e07841bc837506121e443b2803b039a) (ReplayFast.packedGroup 6 0x5e00b8027030a008c41e872d0efe1d6402987ec802f005c3ed403b88262bec04d401780ce0d740138185004620f4396875906b6110c1428017009e209421580b50b0e164c07281711066031409480730a6e06ac01d803f011a06bc0028241056600b419a407386ba0dec29b80230efe1b243638073043e20bc22480d107de149c1d2840a80e7092c12680f7098e026c19a82bd05de01cc570401786ba0dec29b872d02260cfc011877f0d921b1c04087a700fa01fc3e180d5011a131c04d80170442024c41780d1886e14242a2409383b613bc140408d82260cfc4f2842703960b2a03fc28b0432263c091843713ca131c572823280cf04140134053856a044c033805303d601fa033c2b5067e044c14e80f90589014e1ad812d00cd008e013818b0fb6009c0c282ab0046137c029406d83ba0ad410385c880a71cb43ac87c306ae074c3f682b503ba00d62e4838702ed008e3ed8023006a0c34013818500da1d74029818b0e61014e3f882b5041a054c096833f00a6164c2e38a1502de0b9420785cf042e09843e3835f04d901b601a830d004e06140a0405986aa084a029c5c102ed00d601a8053030a0162035c5931429019e070829c80c3164c2e385cf02de09841724059828220f2029c0350046003c38486f50df20d5409c82130da900d601181d2804f003c3834023801e0aac383400f81ba01ac007819a802f0cd4177827c801f003c00b84df0046113c50784e101be01ac3e181cf0eb201943f6402385ea003a00bc035002e0a24035802302aa003c29c84df089e042c507836306f6139427589d90aa60c3c01387c30eb21fb43ed805304ae0d4402a82b515b20b9a029c7c30eb220ec3f687db06a2054c299834102b6015201ac00f06d2005c144826f00c1005e0358307001e0d8c00b8abe805304643f4401f803e03ca00bc00f0a72008c0aa836313b2113c50784a509ca005c013c43f0389005e035800f09be073c03580930046074c007836306f60c3c26f844f141e13942528027044a079c0aa853901ba00d4419851b130e005c02983d500ce006c06b89b71392269423d81b9066a016424d89ad14360e7c4b285ed0052054201ac15509ee039c230806d07de10e421283d31305009e011800f06c614e40aa89d9004e10fc0478afd09ee122c04640278126003c1b1837b061e074c007802300d6055406e84df089e00d4507802708c2073c4c34027801e137c035802302aa14e40e784a5130e16940a2802702562612049c09301a2003c1b18abf001e008c0aa843f15fa023c245853906c6276427b808d889e14e41c2808c81a301bc068800f06c62afa068c0d109be003a073c4f70a2611742d240d180d603740cd837901a2003407380f5131612b451e898c81eb01ac0e740e7801a034403580e70972073c4c640e780d6073c4c540d180d60374068819a81af0c3418782be8037036400d847881a3003c22783d1141d024e06e806b0335019e00b8066806b0d8c29c8017089e283c2a9803509fd01ae011800f00ba0604037406189be042a02ec36f02aa14e4030403b952e071c2478542804703740ce80dd032a008c007836306f600ec0f3800d00b6030c07f82f90365008e06e819d06f2008a00bc0170022036a018c52d0aa5008e0118030803703d400d80da80470a6c007803b03ce0034035802303ae10dc0498123132a01743eb406b80d60a6a049c36302f61214241854280d700c406e800f001a00ec0f3806b01fe037400781e709be0ab2035c0c300b6055c1b180d106f6024c03540d188a6030c02d82ad04ee059417d817c812714e417882f9066a09e4022406b8a720bc417c80d6801f20f400687db03be003a034c16b157a092a02ec1130e51003e035800f001a1dfc40086c70d92024c0aa82850a6e023c57e848b01a20174034821b06be0cd41bd84fb01ce0c4a02ec0d115fa023c24585370302055403586c90d8e003c006813b02820d741bd805d04360cd427d80e785de079202ec75908860d6c0e7805c81a301ac0078289053e1f0c0c0835902761d640e780d0812701ac007877f0e5a0cfc1428537009e209404f804b0b1a162c2c085c501ce00c40ab8361012601a410d8113066a0acc1644093801a0d8407f813b012620ca073c72d067e01ac142804f104a012c2c585850b1a16042c38593013e003c144829f0f860d640cc875906c2044c09d814f02c6039a040c23d0efd01f64b18aed0a8501ae03e8285011e2bf4245843f0a6e0554419806b105d01fe1aa8443025a0ae40b8407d801a1f6c142800f010200ec39687a7067e02740d68235104a01f42c6858b0b6a171403f423580761e9c0d6872d013a159c26382350b6617140898af2801f079c0074247848e0aba039c3a700e5089e21c8a5284470784548421584ae0b92109c29d0b2e172c0ee420d86a60d6c3f8420784320cf42b041dd856a0bb20adc2b505d5003e14281dd060e00ec00782a503a6056a007c00f02b7056c41e41e5814e09fa0e8c40f1429056e00681418fb61d643f681d1056a0d6c0968ada801f2bf4047815506ba0c340e982a3107a14dc007406b94a6009c1dc84da801f14d4144848b001a1e9c3e181cf0fb61d640f2833d043208540728153056616640ad83350b7213dc260822300d6145c26d800f002e009c0a041e58a6a00343d387c3039e)) (q (ReplayFast.packedGroup 6 0xb406e8193018206cc073c55f0d9d036e2af865881830374009801905e60da41b280db1312030406380e6821b044c4b640fb8aba18e2033c06701070434236846501f6020c25740fb80ce0434005801303dd039e2ae869881af157435440cb887e05aa060c55d0cb501b635b81cb0c6500b6060806d005a0d7c1ae836306c211b4009801d08ee14ac06586890cb61a6406b813f034a271c18780fb0ce1035e145828f0ce218e4187806701061afa065c477005a0d8c1ae846d0a560304036835f06c20d240d28013003a032c187813f01ae048c22180e70cca04b44d0825b04ba05d2073c1a5034604b44cc81e91341035e07380d681f70734096899a81cf06944dc89a7039a04b432940d78c9e04b44d340cb88ee00b41b1835d08da14ac4e381a3005a01b40d482db05ba11dc1b1835d08da14ac060835f034a032c07d80d701ce197207dc1a5034619944e081e91361035e005801d05160a3c30e81af0a1a035a065c06d08ca019c0fa846d076612ba060c02d06ba1a92036c02d06c2195c036802d06c61b42036c02d06be032c060802d06ba004c1b0835f0032036c1b1834908da11dc295806d0cf2188c14780c706ea2602036c06d018e262414782130ced01b629a81530c4201b430f40cb8ce60d741af868d0d1614d40a983610026007409f812d019616540cf40cb86ba0d7c34682b5067a0d241c3856101960dd44d140c1805a0d7406081910d45030600e835d00260d8409f847706c611b4295812d06ea26a2016c0c1005a14e407d81198ab21b3207dc02d018214dc36540c1818203ec0168539001600640e38191031e02e408c84c703e607dc2ac863883ef192404e809683e714dc34f86370c9602740898864818300b429b80c081f703ec1bd802d061207cc01684770a7211b429581a50346244c46f81e911f507d6187810c83e714dc29c81f18cde156433841af8ab219ba095c907034a068c09588d2818314e434385590d1100b600581a7002606a400c81af03660cd4012802d098e159c06041af835e069c00981a9066a0554016800b003203dc05c41af83e211940d281a708ee06a40d1833506f607ac06481910cd60c3c289801d02aa002c08f81a3121e22c446d822b035d07c601289d883df0ecc04341eb8016004c00c8155017200b203fc1a70352020403f833483cb135404041e388e611940d381a303da135c12841d7822619120e0c1c10d9d073e26b808083970a6434141c7801600740c7811e838b18cc06386948383156c3684047885e11cc236846508ee0fbc1fc83e907d6011a0dcc00b003202e402781ec8367055429b89d8835f19dc089863c8357157434441a1856a0ba20c0c52103010546141815104f9067600686fc8337031c10c816f04ca08da0ccc17b0fd9049e0938552832b148428d813a81bf111c06f41818896153a0bdc3df0fc505de22384330aa6049c4fe417189d6139409d4165801e18c2093c4a513ca12f40934073888a1552023c04700e5058e02381e2814f011c0534111808e04420adc04703410546023846a8267011c099414f808e08e208bc047022d05360238ae08293011c10e4145808e14220a0c0470a8d049e02381268277011c23c4021808e008208cc0010232231c439822f121504e610385da825707a447841238c9e194c145865082330004091811911ad048e115822910fd0466116886a8217000447188c703d6212a023c0470d91040e1af829f13b90406057824a81ff26bc4e181e9137503f619980fc806b0de401a40fd8002093207dc30f06f503e62c980c481eb25741bc895a81e710fc07e816a81d30c2453540e7839a2702072c43707f1038e15b830906ba0c02028c29f13ad011e1ef86bc8073117423384da8003000401c81ef008e0b5402884b71239014601c8047000207bc16a80e2808f000401c8051092a03cc208841d07f6011c1cb40e3875e2472028c91d007203a4072404182ba065a01cc0e7000200e442a804101ce250201cc0e301ce104420e83f7123a01444558039029222f2028c00101e60b4c07a848f00a2070201cc0390002040453940e38926038a07ac03905a607e409240f380862aaa073c489000212c424f80e312990146199805081c7000429d8537157a07d4288405181f6040c1274041957a03ca000c00103e607c448e40018082080c073885511e207f448381e700a203d449983cd079e24f444c84990812038c2d581fb0ae6000207aca8b140224f41e8889881e7053445540e9893e2492020c91d01d2246447481e703fe23fc020849d01e5010647f88e903ce0104079ca8b124501060f3853d0a7213cc12a804081d314f429d81a30706247424480e881cf0804102891c81cb14f429d81a30702125423c40e189220352011c34f066e0ad41b980230bb1037e1b185528127024c1bd40d78316048206ac42f1399018e215806281a30cc401284c7049d01e61a18078818b031c0fb4093864a0b72040c1a30101023621f85488103069c126407f898e009203ec1a3034a0842033c1a300cd01ce1ca800b08f1019e0d2820a80c314e415b8a74806b26bc4dd81eb12d1008e1ab815300c1005e3ed8027002e062c3964017802e137c3e18023004e06143ac83570efe019c3f682b5006a2b42029c28b00a5019e17a8017802e062c0134017802e1f6a029c21904d1) (ReplayFast.packedGroup 6 0x35c50984e110460d8c06681890b0e162c2c985b70b8a1d5c3e08357018e05bc094812d0fd601243ec811305920c840b982890526074c3be404981d2038c144804881cf0864147823681b703240c787fe81af156441c40c9801e1c12060c5950b2e15842e582148177139403640b9855203a201ac44d006a05f205bc43f1399029e08682e8805f0734017409b888a0472044c33b07e602d2042c36d00a9020e1b48054810306743e7407f8f9a044c3904075891612fc00c4003800603c2036c00301e5019e001817080c3000c0ca4055800605da026c00302c5011e00180a6807b000c07d4035800604ca016c003029d00ae00181168043000c0a6401d8006051200dc00302810066001813a8027000c010400b949a1512001c01306e2002c00c81e7000611b423281a5034e068c25880ff062e0c54033803500c210cc4f280890191004e35b800b0a6e00640f3800308da11940d281a300fe0dd4009400b800602e401680190016015400c8003009a1a5414986328017000c00c81e708da11940d281a30016004e25880fe8017000c05c8019034a002c085837500fd002e00180b9005a006404084c70136036c0f3800b002602140c880d6803300d400c802b00360634319401b800619b4023801903ca068c0d3824b03da11b423281a501ee01d41074019800619b4023822508ca0694005801d08ee068c03680b70032082c0418513023e02e40c883750102078c03f801b07920ef401e4083834a068c33680030032082c02380e7061e01340604019800619b4023806d016e039c04180f700320c3c06040b7800611cc23280b7039d006623284770a26000c336806d01ee020c02382250016007400c80bb01ce047c1de843101820dd4040807f079200f620e83fd0079020e00180830cd901b603680b881af046436540c18c4a00ac05c403d88ca11dc289800b003a047c0d18123132200f44cb406d80da000e0828002806b1194239846d08ee06c2001c03509be000a01ac1110182000c088846d08ca002c00982a3010a12c401a81f0800711b4232800b0026000c06b82a5010a12c401a866c81af044405cc0e70d6d000e08880030d9d006e208841313b1000e00185590da1000e34a82af01b611dc232847308da035c00d800b0032048405c863302221a0c23984650346049c31d80c71116217c11784d90005049e04e885f018e195a090c15501b504761f78404822300ac319410d863200ca00fc1a9003d041e1a981dc81f70da408840f3889606542a940f188960d8c0938a0e81b7069c0d4853906c60cd206cc537066903060e086b6809b11cc23281a70346092c026808080ff01fc016402b805603740b2407d867e012a015c07d005606cc060836d00cd03060158183005606cc06d836900fa2bf40608433003a004c09f80dd01b20dc40bd86570d2a04b40e2829512f225dc188824702d1036e033807c8183023c015407d80fa1ada043c2d7062101f60c7802a80eb0f7c257402b81821adc06e81b90a6e002c0d38013035201b406d8377066a00ec03a83df005501d623684650016004c03a83e5095e021c03e40db86f201b2060c06701ae1aea03ac47308ca279c15284da80db069c0d1824b0059019e2ae86d080ab079c0d28103053e0d7c040807f14f204aa01ac1a5034600d2023c055008e06340368067005a119423b80c10a260c440d9836900ea1aca060c055008e063401686b300aa011c0c6817500aa019c036804705ae03ca04bc28d06e5011e02a806d00ce00b423284770182144c28882d701b605b40cb8097008e1ac204bc46508ee144404b851281b71adc06d818702e9035e0ab81c681831b14060805500da00b40cb80d70a1a1b0206bc4650016007423b8517023e011a060c055005a061c3598157038e01540c380758aba1b3202ac055005a1894060805500ea01b4286862e80eb0154016862500da019c232847700ea144c18881b306d203ea03ac06d00ce00b40f58465034e11dc0d481930a260c4429b810680db01d403640c18abe18da03ac10d00aa01d4086808f02e901d60c6855f011e18da036c10d00da01d404bc55f0baa1b3a03ac00b003a06a40d1812105c101b6033802d06221b14086855d142e1b4202ac0dd00ce00b406081af012e01b416b80d7032601542af808f0d0d015601680dd01ae064c08e82d703d6069c097834b00ea17642c980f10a720b3c1b6865500aa1a42097c55f011e1a9a06bc00d01ba07ac0e381ab01ae0ce40c181c7021e01d42ed85890aba193405ec09d02bd01b605e81af0352068c170850d01821a8406e81eb017a14dc0d789d90352068c170850d012e00b4097843f02d6026403683490aba2bf400684c70d061b440c1833906da195c34a812d033504be06e81eb005a064c0e380f18aba1b0a05ec0e7012f019c0d780c101ba07ac016800b003219ec35986af0d621aac1f7817901aa03c428680bd0d5a1ae409780a10992025c320417987de1114217846d034a069c009801d08ee06a40d182d707ee0ea403984030a5605e451c41c78a72069c0d4836f066906be0608067005a0c420bac55f0d950306060810d805a1ada060c0670616030408686828247075c34d410d82460374239846d08ca002c00e847700321a740d881830172047c324809d0219048e06e802d00d9030606e802d00da))) (q (q (ReplayFast.packedGroup 6 0x14dc217844507de026c293851f13ce2b7403a80a910f61092009c0030b2a009c2a5802e8007162405887230ab200c400183bd0b1202c439185590062089401a80810dfa0b042ae80a1007e1fcc02c87e30026032c11181e1003a1dd414b81ad00ee03d200ec16d01020cf437e85b1044a0d6c29a8153061a09c43dc80390122031c10c820704620b0c4ba40138b1202c43918559006200d404080590fc6204c08d8537003a00ac22483bb00262b4a01ac58901621c8c0c780338aba1fd2018c54b103200be0c78040804f000c0cf8129019211140158ad280070634001401f83221bca00ac0c706ae05bc024812d0029005e0c7807e801f063c391400d8abe1574007881b103a01541b68369001a1eea00aca170fc5003600f87e280170e540708392800f003c37e4005800a00341608016800b0b8c0288801000e00143ac4007801a0cdc02187ed06960ad40058295000e00442998030800b20040028295006d0016400802700861fb41a5800d00620014019400d8052016c00a800d002200c4155830f06f60d8c5064015801a004401880150efe20cc3e180430fda0034008803103161cb40228003141a0d8c2258af5008e154c3d3851b020a00bc2e485890156015c087809900ce0f740df8034808f2bd427080470099011602187ed025a011202dc029001a00da028c4df0f85010e00780110006010a022c1850eb1010e104883a808301043fb85590ff101062af855d103d00e63cd828f0f7100de0378003002100d612980b30495008e01187fb104a062441280230ff6063c393801b10521d4c01b802901d6161c2e38107006a1f9201bc82500461fec01b8191002100de01b87530072031c41280230ff6111c50784e1006a01943f2403980461fec1b1828905260dec1878778806b285c4114023904600d40118a170fc9008e011872700720044412855f10521574415808500ba1ef400f87528047157441580230ea60dbc412855f00aa20a2011c15d004600e61f18824806f137c3de40358aba20aa019c17f0e5900c6001883a804705b430840118e0e0f7c37f400b825a00440058022805b0a8c1ef87ba80030cbc00082da80531f6c1ef87d080430d0c05e401f852a029a00ec0d10191004619b8032800f054c09680c102de096c12c8aea800b10b404440038006061417180110baa001c09b800301c620b2001c011000e14dc00282a90006086c0b3835f0041000e008801d000a000c003801f0baa1d643f6877f025a20c414e8597012e1f0a001c0070baa000c416401f855206d4187837b012606ec19385050b86006407b813115bd00160038011000a086c1508197015e10fc04785c300d100160cb8005003a0c5400f82e3000e0074047801115fa10fc0de84cf026e00a4082810113460c9c0368142800b001c008801d032e0a9c0da80af0196001457e808f022a04042678087005a052403d81d915bd00a60948007003a00e4014401d8022001c05c801c803f20043e182910efd0076171801f032d004600b8801000e004400e81df0eb201c421b8007032e114c02d80c3094a20b401a851b0032150c0828030803b29f4008c0070022077c57e808f099e0074078883280232bf4003803702fe02bc065801113e602340ef8007105a00e622484d300c2101c20283a501ad00de02880cf100a285c3fe403184a6093c24983270061001e0b08007002e200200fc43f003d001e00383dd1049007e2a289e5091600f2005c5d9081e01aa003c1df019e1fb41a587a7000e1d640bf872d016201e42c380a50b8e1f0c0698045025206840054007800e002e0b087da800f077c1b8816d0082033c16083bd0a6e001c1b6872d02aa2bf4047800b106600e42458503006e007c0ad400785821e9c3e1804302a606640e88006807f10fc573803e819f0bd40ef40a5851a1e9a003c7c30f4e1f6c00387ec80a3152c17140478b9a00ba005cafd0c36023a003c34d056a04e4003400995ba279c24584330a6e06441af829f0436059c05280d90016063c1688019008e040c02881d5057e00240e180fa816703cc19580fc812f172c01740439396001e19c834d012d001600380050166010a04ac3091509014e11d82cc80a32844081805103b60062010c159036e131c26980250296025401080cf02a101361a881cd00a5000e22583630aa6148428d800308260aa40268019043e0392015c53701a20eec21b815501da0e941d3801d005503460aa8226817702ec57740b7867e0912056c35d145902a624189da805700ac05b404d826e018201ac36f015a02a4077803480870134065403f8392010c01f80ca814b009405280d081db14f407640fd89160b82072c0fd028e0dea05dc3630175014614f821b00a1029626380a481b70fbc072405180a2036c12640fb853e086c56a805081e7256412940f189d60602071c0c300b6146c03340db807e28d206bc3f100310236267845f0119004e09e813500250046008800502490326064818f1065032606b83db0191035e3ff80d709be038a06bc7ff0192012438280d710461f041a680db0e560cec1f9823e81b7036c071c55d1071036e02e80830eae1fac053c0c7014d006626984cf0031035e3e082950ffd029e1a7812d02de165c2c985cb0bb2029a024c8370abe036c3ff80c907b6012426f80d680931c1439583470192) (ReplayFast.packedGroup 4 0x14c04a8001015a090c43a4013801e175418482b7002a001c39180ab021e0b7c01e8012801f001c3918015001e043c05585d5000a06443808063004f0f6c406400f804e17540074027804e001406a850d0025009e002802701aa143c05d402781be10bc234850709fa0fea011c0050322001400a80070e46008c3a683470da6012c1ed87448047008c39f85d50e8d008e00a80070e460cfc05a81130856057c3a2804f0e72027400e86d2802b005401185d51021008e0118028802b009c3a585870b26004c00284df0f76064400a80108027004c40e402783120012011c8150b161714011802680570f6c00240278fc6001c05b8722804720440028a1703220f6c011881d0006202a011c1890e9500760c88004801f00140c88048800f001c00687f4800f063c003800d03161fca006c00507b600340118723001e0012006c00d003a0042011c01d0022008c3f180270abe206a013c55d103a020c00240238046009c3dd40238aba0cec1a5829506e6176c2c4823f0046203a013c4df0aba207200ec3e30009003e0c1874a8007000c22180070066004c2ea801100521e741de80090f7603142ca8589001d004e2ac881a801f01f40074003800a000c2ae81910fe9000e2ac881b044a004c1de80bf0e46028c0018595033e04a414e87e3102a)) (q (ReplayFast.packedGroup 3 0x1c8c00b80630042004c4034003800a003c0008015000e1c8c001801700420024009c04f0f2d000e06e8005001e006c0008023000e1c8c009800902261f5400187ca8013005400280070e46018c01087b500121e5200fc81d00062022009c00f000200540038723009e004c00f81130fa1007e003872300421e62009c005009e279c26384330a6e00540038723088a0fbc04583c107f2017c087803b004a00840168760801f00540038723001e03ac05a842b00562032007c001000a007c00080070e4600543e980cd00561f2a000c8110026003c2ea80e9000a064438080270612005400387230162018c04f879f021e) (ReplayFast.packedGroup 2 0x41ef8004800300343fa80050312000400e8010800300140078add0036279c0008023000e037400485030006013c00c801f088a0e940398ad30a4e1454084800b01b5000e0038723002a008c002800f13ce131c001879d0686027458080e7081a03e42d74009800a003c0008015000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17629 : (runProg 6 (evenMask 217) (s17629,get4 s17629 0) p17629).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  intro h12 h44 h56 h60 h64 h76 h80 h94 h103 h104 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u43 := (R u60 (R u44 (R u12 Z2252 12) 44) 60)
  have u42 := (R u60 (R u44 (R u12 Z2258 12) 44) 60)
  have u48 := (R u60 (R u44 (R u12 Z2261 12) 44) 60)
  have u36 := (R u60 (R u44 (R u12 Z2262 12) 44) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u64 (R u60 (R u44 Z3058 44) 60) 64)
  have u58 := (R u64 (R u60 (R u44 Z3064 44) 60) 64)
  have u52 := (R u64 (R u60 (R u44 Z3069 44) 60) 64)
  have u28 := (R u64 (R u60 (R u44 Z3071 44) 60) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s17629 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5743 u48 48) u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1029,(R Z2236 u108 108),Z3816⟩,⟨⟨Z183,Z6086,Z183,Z183⟩,Z1197,(R u49 Z2532 49),Z4336⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z6454,(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,Z1407,Z2942,(R Z4866 u36 36)⟩,⟨⟨(R u80 Z806 80),(R Z7107 u28 28),(R u80 Z806 80),(R u80 Z806 80)⟩,(R u113 (R u65 Z1695 65) 113),Z3395,(R Z5410 u48 48)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5797 u42 42) u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u93 Z1083 93),(R u109 Z2325 109),Z3998⟩,⟨⟨Z263,Z6178,Z263,Z263⟩,Z1230,(R u113 Z2604 113),(R Z4486 u42 42)⟩,⟨⟨(R Z507 u76 76),(R Z6518 u28 28),(R Z507 u76 76),(R Z507 u76 76)⟩,(R u29 Z1477 29),Z3042,(R (R Z5150 u36 36) u42 42)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7330 u59 59),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u103 Z1796 103),Z3491,(R Z5474 u42 42)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5954,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1128,Z2382,Z4146⟩,⟨⟨Z298,Z6278,Z298,Z298⟩,Z1307,(R u113 Z2714 113),(R (R (R Z4658 u42 42) u56 56) u120 120)⟩,⟨⟨(R Z560 u76 76),(R (R Z6664 u52 52) u58 58),(R Z560 u76 76),(R Z560 u76 76)⟩,(R u29 Z1507 29),(R Z3183 u58 58),(R Z5253 u48 48)⟩,⟨⟨Z930,(R (R Z7586 u28 28) u59 59),Z930,Z930⟩,(R u104 Z1953 104),Z3563,(R (R (R Z5573 u43 43) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6034,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1160,(R u113 Z2508 113),Z4256⟩,⟨⟨Z356,Z6402,Z356,Z356⟩,(R Z1358 u94 94),Z2787,Z4799⟩,⟨⟨(R Z693 u16 16),(R Z6807 u28 28),(R Z693 u16 16),(R Z693 u16 16)⟩,(R u93 Z1582 93),Z3317,(R Z5317 u36 36)⟩,⟨Z985,(R u104 (R u103 Z2063 103) 104),Z3632,(R (R Z5666 u36 36) u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5755 u36 36) u43 43),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1034,(R Z2240 u108 108),Z3830⟩,⟨⟨Z190,Z6106,Z190,Z190⟩,Z1201,(R u113 Z2552 113),Z4366⟩,⟨⟨(R u65 Z434 65),Z6474,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1440,Z2989,(R Z4897 u48 48)⟩,⟨⟨(R u80 Z813 80),(R Z7116 u59 59),(R u80 Z813 80),(R u80 Z813 80)⟩,Z1712,Z3452,(R Z5426 u48 48)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5812 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1107,(R u45 Z2337 45),(R Z4010 u36 36)⟩,⟨⟨Z276,(R Z6210 u52 52),Z276,Z276⟩,Z1241,(R u113 Z2616 113),Z4510⟩,⟨⟨Z512,(R Z6546 u52 52),Z512,Z512⟩,(R u93 Z1491 93),(R Z3046 u124 124),(R (R Z5173 u42 42) u48 48)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7351 u28 28) u59 59),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1847,Z3501,(R Z5501 u48 48)⟩⟩,⟨⟨⟨Z87,Z5982,Z87,Z87⟩,Z1140,(R u109 (R u103 Z2419 103) 109),(R (R Z4174 u56 56) u120 120)⟩,⟨⟨Z317,(R Z6358 u28 28),Z317,Z317⟩,(R (R Z1330 u28 28) u58 58),Z2754,(R (R (R Z4696 u48 48) u56 56) u120 120)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z6682 u59 59),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,Z1553,(R Z3209 u94 94),(R (R Z5271 u36 36) u43 43)⟩,⟨⟨Z934,(R Z7657 u58 58),Z934,Z934⟩,Z1969,Z3574,(R Z5593 u48 48)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6046,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1170,(R u113 Z2512 113),(R Z4276 u36 36)⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z6408 u28 28),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,(R (R Z1383 u28 28) u59 59),(R u103 Z2829 103),(R Z4807 u43 43)⟩,⟨⟨(R u80 Z710 80),(R (R Z6833 u28 28) u52 52),(R u80 Z710 80),(R u80 Z710 80)⟩,(R u93 Z1592 93),Z3325,(R Z5330 u36 36)⟩,⟨Z990,(R u104 Z2071 104),Z3641,(R (R Z5693 u43 43) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5770 u36 36) u42 42) u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,(R u109 Z2316 109),Z3868⟩,⟨⟨(R u65 Z221 65),(R Z6126 u28 28),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1206,(R u113 Z2556 113),(R Z4394 u42 42)⟩,⟨⟨(R u12 Z460 12),(R Z6486 u59 59),(R u12 Z460 12),(R u12 Z460 12)⟩,(R (R Z1462 u76 76) u124 124),(R Z2993 u124 124),(R (R Z5084 u56 56) u120 120)⟩,⟨⟨(R u80 Z823 80),(R Z7212 u58 58),(R u80 Z823 80),(R u80 Z823 80)⟩,Z1753,Z3458,(R Z5449 u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5846 u42 42) u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1116,(R u109 Z2357 109),(R Z4030 u48 48)⟩,⟨⟨Z289,(R Z6222 u58 58),Z289,Z289⟩,(R Z1252 u120 120),(R (R Z2676 u120 120) u124 124),(R Z4530 u43 43)⟩,⟨⟨Z550,(R Z6578 u52 52),Z550,Z550⟩,(R u93 Z1496 93),(R Z3050 u124 124),(R Z5186 u48 48)⟩,⟨⟨Z907,(R (R Z7520 u28 28) u59 59),Z907,Z907⟩,(R u104 Z1857 104),Z3528,(R Z5527 u48 48)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5994,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1146 u94 94),(R u109 (R u103 Z2423 103) 109),Z4194⟩,⟨⟨(R u103 Z333 103),(R Z6378 u52 52),(R u103 Z333 103),(R u103 Z333 103)⟩,Z1337,Z2777,(R (R Z4718 u56 56) u120 120)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6737 u28 28),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u29 Z1564 29),(R Z3259 u128 128),(R Z5280 u48 48)⟩,⟨Z959,(R u104 (R u103 Z2013 103) 104),Z3591,(R (R (R Z5613 u36 36) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6055,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1178,(R u113 Z2516 113),Z4310⟩,⟨⟨(R u104 Z383 104),(R Z6428 u52 52),(R u104 Z383 104),(R u104 Z383 104)⟩,Z1390,(R u103 Z2833 103),(R Z4820 u43 43)⟩,⟨⟨(R Z747 u16 16),Z6908,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1606,Z3353,(R Z5358 u48 48)⟩,⟨Z1017,(R u109 Z2121 109),Z3649,(R Z5701 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5781 u36 36) u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u29 Z1044 29),(R u109 Z2321 109),Z3881⟩,⟨⟨Z247,(R Z6148 u52 52),Z247,Z247⟩,Z1215,(R u49 Z2588 49),Z4418⟩,⟨⟨Z502,(R Z6500 u28 28),Z502,Z502⟩,(R u29 Z1469 29),(R Z2998 u124 124),(R Z5108 u42 42)⟩,⟨⟨(R u80 Z827 80),(R Z7318 u59 59),(R u80 Z827 80),(R u80 Z827 80)⟩,Z1763,Z3464,(R (R Z5467 u36 36) u43 43)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5859 u43 43) u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1121,(R u109 Z2362 109),Z4046⟩,⟨⟨Z294,Z6258,Z294,Z294⟩,(R u93 Z1286 93),(R (R Z2680 u120 120) u124 124),Z4546⟩,⟨⟨Z556,(R Z6654 u52 52),Z556,Z556⟩,(R u29 Z1502 29),(R u109 (R u93 Z3147 93) 109),(R Z5212 u36 36)⟩,⟨⟨Z922,(R Z7576 u59 59),Z922,Z922⟩,(R u109 (R u103 Z1911 103) 109),Z3540,(R (R Z5546 u36 36) u48 48)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6014,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1151,(R u49 Z2498 49),Z4246⟩,⟨⟨(R u103 Z346 103),Z6386,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1353,(R Z2782 u120 120),Z4785⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6770,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u29 Z1568 29),(R u64 (R u60 Z3265 60) 64),(R (R (R Z5303 u48 48) u56 56) u120 120)⟩,⟨Z972,(R u104 (R u103 Z2057 103) 104),Z3614,(R (R (R Z5639 u43 43) u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z6066,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1190,(R u113 Z2521 113),Z4322⟩,⟨⟨Z391,(R Z6442 u59 59),Z391,Z391⟩,Z1396,(R u113 Z2927 113),(R Z4844 u48 48)⟩,⟨⟨(R u80 Z756 80),(R Z7057 u28 28),(R u80 Z756 80),(R u80 Z756 80)⟩,(R u80 Z1649 80),Z3375,(R (R Z5386 u56 56) u120 120)⟩,⟨Z1024,(R Z2184 u108 108),Z3765,(R Z5716 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5745 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1030,(R Z2237 u108 108),Z3818⟩,⟨⟨Z186,(R Z6090 u58 58),Z186,Z186⟩,Z1198,(R u113 Z2549 113),(R (R Z4354 u56 56) u120 120)⟩,⟨⟨(R u104 Z398 104),Z6458,(R u104 Z398 104),(R u104 Z398 104)⟩,Z1408,Z2978,(R (R (R Z4885 u42 42) u56 56) u120 120)⟩,⟨⟨(R u80 Z807 80),(R Z7112 u52 52),(R u80 Z807 80),(R u80 Z807 80)⟩,(R u113 (R u65 Z1701 65) 113),Z3433,(R Z5411 u48 48)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5803 u43 43) u56 56) u120 120),Z35,Z35⟩,Z1091,(R u109 Z2326 109),Z4002⟩,⟨⟨Z267,Z6182,Z267,Z267⟩,Z1232,(R u113 Z2605 113),(R Z4494 u48 48)⟩,⟨⟨(R Z508 u76 76),(R Z6520 u28 28),(R Z508 u76 76),(R Z508 u76 76)⟩,(R u29 Z1483 29),Z3043,(R (R (R Z5153 u36 36) u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7332 u28 28),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u103 Z1798 103),Z3495,(R Z5476 u48 48)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5958,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1133,(R u45 Z2398 45),Z4156⟩,⟨⟨Z299,Z6350,Z299,Z299⟩,Z1315,(R u113 Z2720 113),(R Z4670 u42 42)⟩,⟨⟨(R Z561 u76 76),(R (R Z6666 u52 52) u59 59),(R Z561 u76 76),(R Z561 u76 76)⟩,(R u29 Z1508 29),(R (R Z3206 u94 94) u128 128),(R Z5263 u48 48)⟩,⟨⟨Z931,(R (R Z7637 u28 28) u52 52),Z931,Z931⟩,(R u104 Z1962 104),Z3564,(R (R (R Z5577 u48 48) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6035,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1165,(R u113 Z2509 113),Z4257⟩,⟨⟨Z359,Z6404,Z359,Z359⟩,(R Z1359 u94 94),(R (R Z2810 u39 39) u56 56),(R Z4803 u36 36)⟩,⟨⟨(R Z694 u16 16),Z6809,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u93 Z1583 93),Z3318,Z5318⟩,⟨Z986,(R u104 (R u103 Z2065 103) 104),Z3633,(R (R (R Z5668 u36 36) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5757 u36 36) u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1036,Z2241,Z3854⟩,⟨⟨(R Z192 u76 76),Z6114,(R Z192 u76 76),(R Z192 u76 76)⟩,Z1202,(R u113 Z2553 113),Z4370⟩,⟨⟨(R u65 Z446 65),Z6476,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1441,Z2990,(R Z5067 u43 43)⟩,⟨⟨(R u80 Z817 80),(R (R Z7122 u28 28) u52 52),(R u80 Z817 80),(R u80 Z817 80)⟩,(R Z1735 u36 36),Z3454,(R (R Z5427 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5813 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1108,(R u45 Z2338 45),(R Z4012 u36 36)⟩,⟨⟨Z281,(R Z6212 u52 52),Z281,Z281⟩,Z1244,(R u113 Z2617 113),(R Z4514 u36 36)⟩,⟨⟨(R u12 Z513 12),Z6550,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u93 Z1493 93),(R Z3047 u124 124),(R (R (R Z5179 u43 43) u56 56) u120 120)⟩,⟨⟨Z883,Z7489,Z883,Z883⟩,Z1848,Z3505,(R Z5502 u48 48)⟩⟩,⟨⟨⟨Z88,Z5984,Z88,Z88⟩,(R Z1142 u94 94),(R u109 Z2420 109),Z4182⟩,⟨⟨Z321,Z6362,Z321,Z321⟩,(R (R Z1333 u28 28) u58 58),(R Z2757 u56 56),(R Z4702 u48 48)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z6694 u59 59),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,(R u29 Z1554 29),Z3211,(R (R (R Z5273 u36 36) u56 56) u120 120)⟩,⟨Z936,Z1975,Z3575,(R Z5608 u36 36)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6048,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1171,(R u113 Z2513 113),(R Z4294 u48 48)⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z6410,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,(R (R Z1384 u28 28) u59 59),(R u103 Z2830 103),(R (R Z4809 u56 56) u120 120)⟩,⟨⟨(R Z722 u94 94),Z6904,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u93 Z1593 93),Z3328,(R Z5333 u42 42)⟩,⟨Z992,(R u104 Z2074 104),Z3642,(R (R (R Z5694 u43 43) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5774 u36 36) u43 43) u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1040,(R u109 Z2317 109),Z3875⟩,⟨⟨(R u65 Z226 65),Z6130,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1207,(R u113 Z2557 113),(R Z4402 u48 48)⟩,⟨⟨(R u12 Z471 12),(R Z6488 u59 59),(R u12 Z471 12),(R u12 Z471 12)⟩,(R (R Z1463 u76 76) u124 124),(R Z2994 u124 124),(R Z5092 u36 36)⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z7215,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,Z1760,Z3460,(R Z5459 u48 48)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z5853 u43 43) u48 48) u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1117,(R u109 Z2358 109),(R (R Z4034 u56 56) u120 120)⟩,⟨⟨Z290,Z6238,Z290,Z290⟩,Z1254,(R Z2677 u120 120),(R Z4534 u48 48)⟩,⟨⟨Z551,(R Z6580 u52 52),Z551,Z551⟩,(R u93 Z1497 93),(R u45 (R u29 Z3115 29) 45),Z5193⟩,⟨⟨Z908,(R Z7567 u28 28),Z908,Z908⟩,(R u104 Z1863 104),Z3530,(R Z5537 u48 48)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6006 u52 52),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1147 u94 94),(R u109 Z2424 109),Z4198⟩,⟨⟨Z334,(R Z6380 u52 52),Z334,Z334⟩,Z1347,Z2778,(R Z4774 u36 36)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6766,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u29 Z1565 29),(R Z3260 u128 128),(R (R Z5281 u56 56) u120 120)⟩,⟨Z960,(R u103 Z2019 103),Z3594,(R Z5615 u36 36)⟩⟩,⟨⟨⟨Z139,Z6056,Z139,Z139⟩,Z1180,(R u113 Z2517 113),Z4314⟩,⟨⟨(R u104 Z386 104),Z6430,(R u104 Z386 104),(R u104 Z386 104)⟩,Z1393,(R Z2835 u120 120),(R Z4828 u36 36)⟩,⟨⟨(R Z748 u16 16),Z6959,(R Z748 u16 16),(R Z748 u16 16)⟩,(R (R Z1627 u16 16) u28 28),Z3357,(R Z5368 u48 48)⟩,⟨Z1019,Z2133,Z3651,(R (R Z5712 u36 36) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5784 u36 36) u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u93 Z1070 93),(R u109 Z2322 109),Z3885⟩,⟨⟨Z258,Z6150,Z258,Z258⟩,(R Z1223 u56 56),(R u49 Z2591 49),(R Z4442 u42 42)⟩,⟨⟨Z503,(R (R Z6510 u28 28) u52 52),Z503,Z503⟩,(R u29 Z1470 29),Z3037,(R Z5109 u43 43)⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z7320,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,Z1765,Z3465,(R (R Z5468 u36 36) u48 48)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5864 u48 48) u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1122,(R u109 Z2363 109),Z4122⟩,⟨⟨Z295,(R Z6270 u52 52),Z295,Z295⟩,(R u93 Z1287 93),(R u49 Z2682 49),(R Z4556 u36 36)⟩,⟨⟨Z557,(R Z6658 u52 52),Z557,Z557⟩,(R u29 Z1503 29),(R u109 (R u93 Z3150 93) 109),(R Z5229 u43 43)⟩,⟨⟨Z923,(R (R Z7582 u28 28) u52 52),Z923,Z923⟩,(R u109 (R u103 Z1912 103) 109),Z3545,(R (R (R Z5547 u36 36) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6018 u58 58),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1154,(R u49 Z2505 49),Z4250⟩,⟨⟨Z347,(R Z6390 u58 58),Z347,Z347⟩,(R Z1354 u94 94),(R Z2783 u120 120),(R Z4789 u36 36)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6794,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u29 Z1569 29),(R u64 Z3268 64),(R Z5305 u48 48)⟩,⟨Z980,(R u104 (R u103 Z2058 103) 104),Z3615,(R (R (R Z5643 u48 48) u56 56) u120 120)⟩⟩,⟨⟨⟨Z173,(R Z6078 u52 52),Z173,Z173⟩,Z1193,Z2522,Z4326⟩,⟨⟨(R u104 Z392 104),(R Z6444 u59 59),(R u104 Z392 104),(R u104 Z392 104)⟩,Z1402,(R u113 Z2928 113),(R (R Z4862 u36 36) u43 43)⟩,⟨⟨(R u80 Z757 80),(R Z7066 u59 59),(R u80 Z757 80),(R u80 Z757 80)⟩,(R (R Z1654 u94 94) u128 128),Z3382,(R (R Z5398 u42 42) u48 48)⟩,⟨Z1025,(R Z2185 u108 108),Z3810,(R (R Z5721 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5746 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1031,(R Z2238 u108 108),Z3824⟩,⟨⟨(R Z188 u76 76),(R Z6094 u59 59),(R Z188 u76 76),(R Z188 u76 76)⟩,Z1199,(R u113 Z2550 113),(R (R Z4356 u56 56) u120 120)⟩,⟨⟨(R u104 (R u80 Z399 80) 104),(R Z6470 u52 52),(R u104 (R u80 Z399 80) 104),(R u104 (R u80 Z399 80) 104)⟩,Z1409,Z2979,(R (R (R Z4890 u43 43) u56 56) u120 120)⟩,⟨⟨(R u80 Z811 80),Z7113,(R u80 Z811 80),(R u80 Z811 80)⟩,(R u113 (R u65 Z1704 65) 113),Z3434,Z5422⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5807 u48 48) u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1095,(R u109 Z2328 109),Z4006⟩,⟨⟨Z268,Z6186,Z268,Z268⟩,Z1238,(R u113 Z2612 113),(R (R Z4498 u56 56) u120 120)⟩,⟨⟨(R Z509 u76 76),(R (R Z6528 u28 28) u59 59),(R Z509 u76 76),(R Z509 u76 76)⟩,(R u93 Z1489 93),Z3044,(R Z5160 u48 48)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7340 u58 58),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u103 Z1808 103),Z3496,(R (R Z5477 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5974,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1134,(R u109 Z2409 109),(R Z4162 u42 42)⟩,⟨⟨Z300,Z6354,Z300,Z300⟩,(R Z1328 u28 28),Z2731,(R (R (R Z4678 u43 43) u56 56) u120 120)⟩,⟨⟨(R Z563 u76 76),Z6674,(R Z563 u76 76),(R Z563 u76 76)⟩,(R u29 Z1509 29),(R (R Z3207 u94 94) u128 128),(R Z5268 u36 36)⟩,⟨⟨Z932,(R (R Z7640 u28 28) u58 58),Z932,Z932⟩,(R u104 Z1963 104),Z3566,(R Z5579 u48 48)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6036,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1167,(R u113 Z2510 113),Z4258⟩,⟨⟨Z365,(R Z6405 u28 28),Z365,Z365⟩,(R Z1381 u28 28),(R u103 Z2827 103),Z4804⟩,⟨⟨(R Z695 u16 16),(R Z6826 u58 58),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u93 Z1590 93),Z3319,(R Z5322 u48 48)⟩,⟨Z988,(R u104 Z2067 104),Z3635,(R (R Z5676 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5759 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1037,(R u45 Z2297 45),Z3861⟩,⟨⟨(R Z193 u76 76),Z6118,(R Z193 u76 76),(R Z193 u76 76)⟩,Z1203,(R u113 Z2554 113),Z4374⟩,⟨⟨(R u65 Z447 65),Z6478,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1444,Z2991,Z5073⟩,⟨⟨(R u80 Z818 80),(R (R Z7125 u28 28) u58 58),(R u80 Z818 80),(R u80 Z818 80)⟩,(R (R Z1736 u36 36) u42 42),Z3455,Z5434⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5838 u42 42) u43 43) u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1111,(R u45 Z2339 45),Z4016⟩,⟨⟨Z285,Z6214,Z285,Z285⟩,(R Z1250 u120 120),Z2670,Z4518⟩,⟨⟨(R u12 Z518 12),Z6554,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u93 Z1494 93),(R Z3048 u124 124),(R (R (R Z5183 u48 48) u56 56) u120 120)⟩,⟨⟨Z894,(R Z7509 u58 58),Z894,Z894⟩,(R u104 Z1850 104),Z3506,(R Z5516 u48 48)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5986 u28 28),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1143 u94 94),(R u109 Z2421 109),Z4186⟩,⟨⟨(R Z323 u39 39),Z6366,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1335,Z2768,(R Z4706 u48 48)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z6704 u58 58) u59 59),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,(R u29 Z1555 29),(R Z3237 u59 59),(R Z5275 u36 36)⟩,⟨Z941,(R u104 (R u103 Z2009 103) 104),Z3577,(R (R Z5610 u36 36) u42 42)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6050,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1172,(R u113 Z2514 113),(R (R Z4298 u56 56) u120 120)⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z6414,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,(R (R Z1385 u28 28) u59 59),Z2831,(R Z4816 u36 36)⟩,⟨⟨Z724,Z6905,Z724,Z724⟩,(R u93 Z1594 93),Z3351,(R Z5335 u48 48)⟩,⟨Z995,(R (R u104 Z2082 104) u120 120),Z3644,(R (R (R Z5698 u48 48) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z5775 u36 36) u43 43) u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1041,(R u109 Z2318 109),Z3877⟩,⟨⟨(R u65 Z232 65),Z6134,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1209,(R u113 Z2558 113),(R (R Z4406 u56 56) u120 120)⟩,⟨⟨Z491,(R Z6494 u28 28),Z491,Z491⟩,(R (R Z1464 u76 76) u124 124),(R Z2995 u124 124),Z5093⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R (R Z7242 u28 28) u52 52),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,Z1761,Z3462,(R Z5464 u36 36)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5855 u43 43) u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1118,(R u109 Z2360 109),(R (R Z4036 u56 56) u120 120)⟩,⟨⟨Z292,Z6242,Z292,Z292⟩,(R u29 Z1255 29),(R Z2678 u124 124),(R Z4536 u48 48)⟩,⟨⟨Z554,Z6582,Z554,Z554⟩,(R (R u93 Z1499 93) u94 94),(R u45 (R u29 Z3121 29) 45),(R Z5198 u36 36)⟩,⟨⟨Z920,Z7568,Z920,Z920⟩,(R Z1868 u108 108),Z3531,(R Z5542 u36 36)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6008 u52 52),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1148,(R u49 Z2490 49),(R Z4226 u42 42)⟩,⟨⟨(R u103 Z336 103),Z6382,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1348,Z2780,(R Z4779 u48 48)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6767,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u29 Z1566 29),(R Z3261 u128 128),(R (R Z5298 u43 43) u48 48)⟩,⟨Z969,(R u103 Z2022 103),Z3595,(R Z5616 u36 36)⟩⟩,⟨⟨⟨Z141,(R Z6058 u28 28),Z141,Z141⟩,Z1181,(R u113 Z2518 113),Z4316⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z6434,(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,Z1394,Z2893,(R Z4833 u48 48)⟩,⟨⟨Z750,(R Z7042 u28 28),Z750,Z750⟩,(R u80 Z1638 80),Z3359,(R (R Z5377 u36 36) u48 48)⟩,⟨Z1022,Z2181,Z3756,(R (R (R Z5713 u36 36) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5785 u36 36) u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u93 Z1076 93),(R u109 Z2323 109),Z3986⟩,⟨⟨Z261,Z6154,Z261,Z261⟩,(R Z1224 u56 56),(R u113 Z2602 113),(R (R Z4454 u56 56) u120 120)⟩,⟨⟨Z504,(R (R Z6512 u28 28) u52 52),Z504,Z504⟩,(R u29 Z1473 29),Z3038,(R Z5110 u48 48)⟩,⟨⟨(R u80 (R Z829 u76 76) 80),(R Z7321 u28 28),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,(R (R (R Z1787 u36 36) u39 39) u43 43),Z3488,(R (R (R Z5469 u36 36) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5865 u48 48) u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1125,(R u109 Z2364 109),Z4130⟩,⟨⟨Z296,(R Z6272 u52 52),Z296,Z296⟩,(R u93 Z1292 93),(R u113 Z2708 113),(R (R (R Z4576 u36 36) u56 56) u120 120)⟩,⟨⟨Z558,(R Z6660 u52 52),Z558,Z558⟩,(R u29 Z1505 29),(R u109 (R u93 Z3151 93) 109),(R Z5230 u48 48)⟩,⟨⟨Z926,(R Z7583 u28 28),Z926,Z926⟩,Z1924,Z3546,(R (R Z5555 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6022 u59 59),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1155,(R u113 Z2506 113),Z4254⟩,⟨⟨Z353,(R Z6394 u59 59),Z353,Z353⟩,(R Z1355 u94 94),(R Z2784 u120 120),(R Z4793 u43 43)⟩,⟨⟨Z671,(R Z6795 u28 28),Z671,Z671⟩,(R u93 Z1580 93),(R u64 (R u60 Z3271 60) 64),(R Z5306 u48 48)⟩,⟨Z983,(R u104 (R u103 Z2060 103) 104),Z3617,(R Z5645 u48 48)⟩⟩,⟨⟨⟨Z177,Z6082,Z177,Z177⟩,Z1195,(R u49 Z2528 49),Z4333⟩,⟨⟨(R u104 (R u80 Z394 80) 104),(R Z6450 u28 28),(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,Z1405,(R u113 Z2933 113),(R (R Z4863 u36 36) u48 48)⟩,⟨⟨Z776,Z7095,Z776,Z776⟩,(R u49 (R u1 Z1669 1) 49),Z3385,(R (R (R Z5404 u43 43) u56 56) u120 120)⟩,⟨Z1026,Z2187,Z3811,(R (R Z5738 u43 43) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5754 u36 36) u42 42),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1033,(R Z2239 u108 108),Z3825⟩,⟨⟨(R Z189 u76 76),Z6102,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1200,(R u113 Z2551 113),Z4362⟩,⟨⟨(R u1 Z408 1),(R Z6472 u52 52),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1412,Z2982,(R (R (R Z4894 u48 48) u56 56) u120 120)⟩,⟨⟨(R u80 Z812 80),(R Z7115 u58 58),(R u80 Z812 80),(R u80 Z812 80)⟩,(R u113 (R u65 Z1705 65) 113),Z3451,(R Z5424 u42 42)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5810 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1096,Z2329,(R Z4009 u36 36)⟩,⟨⟨Z270,(R Z6190 u28 28),Z270,Z270⟩,Z1239,(R u113 Z2614 113),Z4506⟩,⟨⟨(R Z511 u76 76),Z6534,(R Z511 u76 76),(R Z511 u76 76)⟩,(R u93 Z1490 93),Z3045,(R (R Z5161 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7341 u59 59),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u103 Z1809 103),Z3498,(R (R (R Z5499 u48 48) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5978,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1137,(R u109 Z2411 109),(R Z4172 u48 48)⟩,⟨⟨Z308,Z6356,Z308,Z308⟩,(R (R Z1329 u28 28) u58 58),Z2734,(R (R (R Z4694 u48 48) u56 56) u120 120)⟩,⟨⟨(R u12 Z567 12),(R Z6678 u58 58),(R u12 Z567 12),(R u12 Z567 12)⟩,(R u29 Z1510 29),(R (R Z3208 u94 94) u128 128),(R (R Z5270 u36 36) u42 42)⟩,⟨⟨Z933,(R (R Z7641 u28 28) u59 59),Z933,Z933⟩,(R u104 Z1966 104),Z3572,(R Z5580 u48 48)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6038,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1169,(R u113 Z2511 113),(R Z4274 u36 36)⟩,⟨⟨(R Z374 u16 16),(R Z6406 u28 28),(R Z374 u16 16),(R Z374 u16 16)⟩,(R (R Z1382 u28 28) u59 59),Z2828,(R Z4806 u42 42)⟩,⟨⟨(R u80 Z708 80),(R Z6827 u59 59),(R u80 Z708 80),(R u80 Z708 80)⟩,(R u93 Z1591 93),Z3320,(R (R Z5323 u56 56) u120 120)⟩,⟨Z989,(R u104 Z2069 104),Z3639,(R (R Z5688 u42 42) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5760 u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1038,(R u45 Z2304 45),Z3866⟩,⟨⟨(R u1 Z195 1),Z6122,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1204,(R u113 Z2555 113),Z4388⟩,⟨⟨Z459,(R Z6482 u58 58),Z459,Z459⟩,Z1450,Z2992,(R Z5083 u48 48)⟩,⟨⟨(R u80 Z819 80),Z7203,(R u80 Z819 80),(R u80 Z819 80)⟩,Z1749,Z3456,(R Z5438 u48 48)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5843 u42 42) u48 48) u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1114,(R u109 Z2356 109),(R Z4022 u42 42)⟩,⟨⟨Z287,Z6218,Z287,Z287⟩,(R Z1251 u120 120),(R (R Z2675 u120 120) u124 124),(R Z4526 u42 42)⟩,⟨⟨Z524,(R Z6562 u59 59),Z524,Z524⟩,(R u93 Z1495 93),(R Z3049 u124 124),(R Z5185 u48 48)⟩,⟨⟨Z906,(R (R Z7516 u28 28) u52 52),Z906,Z906⟩,(R u104 Z1856 104),Z3527,(R Z5526 u43 43)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5990,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1145 u94 94),(R u109 (R u103 Z2422 103) 109),Z4190⟩,⟨⟨Z332,Z6368,Z332,Z332⟩,Z1336,Z2769,(R (R Z4714 u56 56) u120 120)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z6719,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,(R u29 Z1556 29),(R Z3258 u128 128),(R Z5279 u43 43)⟩,⟨Z957,(R u104 (R u103 Z2010 103) 104),Z3589,(R (R Z5612 u36 36) u48 48)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6054,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1173,(R u113 Z2515 113),Z4306⟩,⟨⟨(R u80 Z381 80),(R Z6426 u52 52),(R u80 Z381 80),(R u80 Z381 80)⟩,Z1388,(R u103 Z2832 103),(R Z4819 u42 42)⟩,⟨⟨(R Z745 u16 16),(R Z6906 u28 28),(R Z745 u16 16),(R Z745 u16 16)⟩,(R u93 Z1595 93),Z3352,(R Z5347 u48 48)⟩,⟨Z1001,(R u109 Z2110 109),Z3645,(R Z5700 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5779 u36 36) u48 48) u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1042,(R u109 Z2320 109),Z3879⟩,⟨⟨Z244,(R Z6146 u52 52),Z244,Z244⟩,Z1213,(R u49 Z2587 49),(R (R Z4408 u56 56) u120 120)⟩,⟨⟨Z492,(R Z6498 u28 28),Z492,Z492⟩,(R (R Z1465 u76 76) u124 124),(R Z2996 u124 124),(R Z5097 u48 48)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z7254 u58 58),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,Z1762,Z3463,(R (R Z5466 u36 36) u42 42)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5858 u43 43) u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1119,(R u109 Z2361 109),Z4042⟩,⟨⟨Z293,Z6246,Z293,Z293⟩,(R u93 Z1281 93),(R (R Z2679 u120 120) u124 124),(R (R Z4538 u56 56) u120 120)⟩,⟨⟨Z555,Z6586,Z555,Z555⟩,(R u29 Z1501 29),(R u109 (R u93 Z3141 93) 109),(R Z5203 u48 48)⟩,⟨⟨Z921,(R Z7575 u58 58),Z921,Z921⟩,(R u109 (R u103 Z1899 103) 109),Z3536,(R (R Z5545 u36 36) u43 43)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6010,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1149,(R u49 Z2497 49),(R (R Z4238 u56 56) u120 120)⟩,⟨⟨(R u103 Z341 103),Z6384,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1349,(R Z2781 u120 120),Z4784⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6768 u28 28),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u29 Z1567 29),Z3263,(R (R (R Z5299 u43 43) u56 56) u120 120)⟩,⟨Z970,(R u103 Z2029 103),Z3613,(R (R Z5633 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z6062,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1184,(R u113 Z2519 113),Z4318⟩,⟨⟨(R u80 Z390 80),(R Z6438 u58 58),(R u80 Z390 80),(R u80 Z390 80)⟩,Z1395,(R u113 Z2921 113),(R Z4839 u36 36)⟩,⟨⟨(R u80 Z755 80),Z7056,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u80 Z1640 80),Z3372,(R Z5385 u48 48)⟩,⟨Z1023,(R Z2183 u108 108),Z3763,(R Z5715 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5788 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u93 Z1077 93),(R u109 Z2324 109),Z3990⟩,⟨⟨Z262,Z6156,Z262,Z262⟩,Z1229,(R u113 Z2603 113),Z4462⟩,⟨⟨(R Z506 u76 76),(R Z6514 u28 28),(R Z506 u76 76),(R Z506 u76 76)⟩,(R u29 Z1474 29),Z3041,(R Z5133 u48 48)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7323,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R Z1788 u36 36) u39 39),Z3489,(R Z5471 u36 36)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5868 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1127,(R u109 Z2365 109),Z4136⟩,⟨⟨Z297,Z6274,Z297,Z297⟩,Z1304,(R u113 Z2713 113),(R Z4586 u36 36)⟩,⟨⟨(R Z559 u76 76),(R (R Z6662 u52 52) u58 58),(R Z559 u76 76),(R Z559 u76 76)⟩,(R u29 Z1506 29),(R u64 Z3172 64),(R Z5237 u36 36)⟩,⟨⟨Z927,(R (R Z7585 u28 28) u58 58),Z927,Z927⟩,Z1943,Z3547,(R (R Z5567 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6030,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1158,(R u113 Z2507 113),Z4255⟩,⟨⟨Z354,(R Z6396 u59 59),Z354,Z354⟩,(R Z1356 u94 94),(R Z2786 u120 120),(R (R Z4795 u56 56) u120 120)⟩,⟨⟨(R Z692 u16 16),Z6806,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u93 Z1581 93),(R u64 (R u60 Z3277 60) 64),Z5313⟩,⟨Z984,(R u104 (R u103 Z2061 103) 104),Z3620,(R Z5658 u48 48)⟩⟩,⟨⟨⟨Z179,Z6084,Z179,Z179⟩,Z1196,(R u49 Z2529 49),Z4334⟩,⟨⟨(R u80 Z396 80),(R Z6452 u28 28),(R u80 Z396 80),(R u80 Z396 80)⟩,Z1406,(R u113 Z2934 113),(R (R (R Z4864 u36 36) u56 56) u120 120)⟩,⟨⟨(R u80 Z805 80),(R Z7096 u28 28),(R u80 Z805 80),(R u80 Z805 80)⟩,(R u49 (R u1 Z1675 1) 49),Z3392,(R (R (R Z5408 u48 48) u56 56) u120 120)⟩,⟨Z1028,Z2230,Z3813,(R (R (R Z5739 u43 43) u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17629 ok17629)
