import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s39036 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14020088513050675216444) (lf 1062968269717995608) (lf 90117)) (node (lf 10773348927598900822020) (lf 89620801503262) (lf 8781623065464292442182) (lf 10773348927598900822020)) (node (lf 16980123837) (lf 7379409283991684235292) (lf 16980123837) (lf 16980123837)) (node (lf 1827027) (lf 139650862661696) (lf 1827027) (lf 1827027))) (node (node (lf 13356032135) (lf 3473693) (lf 8781623031379431981064) (lf 13356032135)) (node (lf 90671650296583557193433100) (lf 900827140072210486) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117111747289221) (lf 900806792127774750) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 9372026969911710318676) (lf 1892581) (lf 1892581))) (node (node (lf 26939175854089) (lf 3211601) (lf 7969786151448175050766) (lf 26939175854089)) (node (lf 132503030849709) (lf 639043) (lf 132503030849709) (lf 132503030849709)) (node (lf 1062962225558880396) (lf 8265096202707324796972) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224444023324234301610) (lf 1107962482066153484) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5972877321) (lf 94568939094032) (lf 6494001601647080685604) (lf 5972877321)) (node (lf 93696104730989123407757334) (lf 954857684640038928) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8117540287063797563540) (lf 105565196386356) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1974509) (lf 792724804284579878) (lf 1974509) (lf 1974509)))) (node (node (node (lf 1204363) (lf 17114833137) (lf 6493884492663606050824) (lf 1204363)) (node (lf 12282355879) (lf 810742495423397932) (lf 12282355879) (lf 12282355879)) (node (lf 4228243487) (lf 100066027552796) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 139651399532616) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624270987) (lf 3227943) (lf 6125057699778824273932) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 107215269249088) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1035945575462789314) (lf 8855401012569777553438) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852630117) (lf 138554572243056) (lf 7852630117) (lf 7852630117))) (node (node (lf 14161436819) (lf 3490145) (lf 6493929535256949604372) (lf 14161436819)) (node (lf 16308920467) (lf 1080987066810892384) (lf 16308920467) (lf 16308920467)) (node (lf 5302198289) (lf 7379508373079091216430) (lf 5302198289) (lf 5302198289)) (node (lf 139104396091621) (lf 738675560972320788) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1269907) (lf 5234778128) (lf 7969876235535350530084) (lf 1269907)) (node (lf 9076653869361651826838) (lf 1144009971319816208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881991) (lf 9298167918430513791028) (lf 122610110881991) (lf 122610110881991)) (node (lf 68727329415253) (lf 828759092217905179) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 4630814725) (lf 3162371) (lf 9002677715489687502856) (lf 4630814725)) (node (lf 1515687) (lf 1135001675037114412) (lf 1515687) (lf 1515687)) (node (lf 11806208975238779568176) (lf 9298113862040845713436) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510338127) (lf 9372026965513663807564) (lf 6510338127) (lf 6510338127))) (node (node (lf 95118293049477) (lf 3391797) (lf 8707691942095406694412) (lf 95118293049477)) (node (lf 91277957943850287122137102) (lf 963880282359513160) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119310502125765) (lf 8855220876281263800364) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892455) (lf 1130504670667014152) (lf 1892455) (lf 1892455))) (node (node (lf 810733704834072708) (lf 3342703) (lf 8707691946493453205524) (lf 810733704834072708)) (node (lf 99517816152213) (lf 1144046255204073539) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396716473472877395984) (lf 8855337970971087274030) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 69826572574799) (lf 1130494776001740822) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10551816850382935736334) (lf 878288799225069596) (lf 9002839867066505691184) (lf 10551816850382935736334)) (node (lf 516139) (lf 12885426192) (lf 516139) (lf 516139)) (node (lf 1777753) (lf 8265096208204882935862) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 1130538758212337712) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764803079) (lf 3440907) (lf 7969786148149640167432) (lf 4764803079)) (node (lf 15772000427) (lf 1144009973803499566) (lf 15772000427) (lf 15772000427)) (node (lf 1614019) (lf 8264916051025648255006) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 1144037459110920270) (lf 1843297) (lf 1843297))) (node (node (lf 81604190059559036492267526) (lf 3506497) (lf 9076473702282449567758) (lf 81604190059559036492267526)) (node (lf 35737416622125) (lf 13690830915) (lf 35737416622125) (lf 35737416622125)) (node (lf 15772246155) (lf 900814488709169196) (lf 15772246155) (lf 15772246155)) (node (lf 15503777959) (lf 698140415009931276) (lf 15503777959) (lf 15503777959))) (node (node (lf 118208171532435) (lf 3473789) (lf 9076536757075279380502) (lf 118208171532435)) (node (lf 31339772796967) (lf 1134992876326060048) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 8855446057362144362542) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372026984762366017710) (lf 1130494776941264932) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 15033680028) (lf 1080971123422527516) (lf 7969885253729721565240) (lf 15033680028)) (node (lf 2056347) (lf 138546787237904) (lf 2056347) (lf 2056347)) (node (lf 119311374647496) (lf 112163071557696) (lf 119311374647496) (lf 119311374647496)) (node (lf 135805189939383) (lf 1130522266879852612) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 286731) (lf 16980484317) (lf 1130538760896692312) (lf 286731)) (node (lf 12148056197) (lf 1008913529518686238) (lf 9076897071433748742214) (lf 12148056197)) (node (lf 12684992669) (lf 7527046286976412385308) (lf 12684992669) (lf 12684992669)) (node (lf 1728715) (lf 954873077803106376) (lf 1728715) (lf 1728715))) (node (node (lf 4899086345) (lf 3408159) (lf 9076861008551869251592) (lf 4899086345)) (node (lf 97318390292621) (lf 1008906383028650038) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670170696942895236) (lf 7896125284738862252062) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 123159664394326) (lf 1876131) (lf 1876131))) (node (node (lf 1140957193) (lf 3424597) (lf 7231952417295469838350) (lf 1140957193)) (node (lf 12953460909) (lf 139648916504654) (lf 12953460909) (lf 12953460909)) (node (lf 5302214727) (lf 8855401020266358947884) (lf 5302214727) (lf 5302214727)) (node (lf 68727060930605) (lf 698140415144149006) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5973155861) (lf 95662008287248) (lf 6789194542823244169252) (lf 5973155861)) (node (lf 135802102669479) (lf 1135001672419213328) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834291348) (lf 112162266251316) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986913395) (lf 1130511269750145062) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1597587) (lf 17114734785) (lf 8707493781512778776584) (lf 1597587)) (node (lf 15503646887) (lf 900814494413422636) (lf 15503646887) (lf 15503646887)) (node (lf 12953575599) (lf 7896125283639350624284) (lf 12953575599) (lf 12953575599)) (node (lf 15101305045) (lf 1080976068271784012) (lf 15101305045) (lf 15101305045))) (node (node (lf 24740957888523) (lf 3391789) (lf 7969732107153134878732) (lf 24740957888523)) (node (lf 8707709976289488437388) (lf 1008913531800387648) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1035945575395639430) (lf 9298167906335885885470) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 129752774959212) (lf 7852564517) (lf 7852564517))) (node (node (lf 3557007381) (lf 3195235) (lf 6125057704176870785044) (lf 3557007381)) (node (lf 29140480991253) (lf 15033983072) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510190665) (lf 7379517380278345973806) (lf 6510190665) (lf 6510190665)) (node (lf 139104396091565) (lf 828747553519894548) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10478164980977407000588) (lf 117653516083216) (lf 9076861023945032040484) (lf 10478164980977407000588)) (node (lf 3825655861) (lf 98961281417232) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 8265006136212335362102) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664576213) (lf 882802294390292528) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13221568645) (lf 3293443) (lf 7969669054559328321544) (lf 13221568645)) (node (lf 12416491657) (lf 900827139535339566) (lf 12416491657) (lf 12416491657)) (node (lf 1441187619047669808) (lf 9371909845535072895004) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8523604055) (lf 963886874261880910) (lf 8523604055) (lf 8523604055))) (node (node (lf 774704907278172292) (lf 3424567) (lf 8707754992490189996044) (lf 774704907278172292)) (node (lf 96218744414351) (lf 13423370312) (lf 96218744414351) (lf 96218744414351)) (node (lf 119310502125705) (lf 7527082324569524437036) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798663) (lf 1130512367248523272) (lf 7986798663) (lf 7986798663))) (node (node (lf 7822230220957683957892) (lf 3277173) (lf 8707745989688981749780) (lf 7822230220957683957892)) (node (lf 134702859493557) (lf 17046683715) (lf 134702859493557) (lf 134702859493557)) (node (lf 102158438002440724053245970) (lf 8855355985369596788782) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 69826438291535) (lf 882790749182656534) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10671546511) (lf 810737553593761820) (lf 7969885249331675054128) (lf 10671546511)) (node (lf 1548459) (lf 109956397858832) (lf 1548459) (lf 1548459)) (node (lf 6510288983) (lf 9371909859828724056118) (lf 6510288983) (lf 6510288983)) (node (lf 69826975162423) (lf 1130512370469748792) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 2617434119) (lf 3244301) (lf 7305739390291907379208) (lf 2617434119)) (node (lf 8633859947400709554314) (lf 864790088998453300) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1613893) (lf 783713201815928862) (lf 1613893) (lf 1613893)) (node (lf 15101305049) (lf 16912449614) (lf 15101305049) (lf 15101305049))) (node (node (lf 81605370723245044590043142) (lf 3195205) (lf 7231862345302922264590) (lf 81605370723245044590043142)) (node (lf 62126769446959) (lf 1144026466477916236) (lf 62126769446959) (lf 62126769446959)) (node (lf 5167947789) (lf 918828887218683948) (lf 5167947789) (lf 5167947789)) (node (lf 1974501) (lf 792718755963994124) (lf 1974501) (lf 1974501))) (node (node (lf 118209782210711) (lf 3383707) (lf 9076590800270807924758) (lf 118209782210711)) (node (lf 31339772698647) (lf 819741997224149008) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530389) (lf 131953073193006) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144045712696983726) (lf 1130504672546062372) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1335331) (lf 1134992876326379548) (lf 8781623057767711047736) (lf 1335331)) (node (lf 4362575917) (lf 1144030862041055248) (lf 4362575917) (lf 4362575917)) (node (lf 761939) (lf 1135012667535769664) (lf 761939) (lf 761939)) (node (lf 1112522164304265398) (lf 1130534361507938372) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1138821) (lf 14093884496544902529086) (lf 1108015258624950299) (lf 1138821)) (node (lf 125906229436549) (lf 10940039198) (lf 9076870070726705397868) (lf 125906229436549)) (node (lf 1564735) (lf 7822203199355556839452) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 1135017065582280776) (lf 1663131) (lf 1663131))) (node (node (lf 109960357789828) (lf 3178789) (lf 7969633027961332547596) (lf 109960357789828)) (node (lf 97318390243469) (lf 12214362166) (lf 97318390243469) (lf 97318390243469)) (node (lf 98531217821735768226848834) (lf 9371864810638310735902) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892515) (lf 138552827412566) (lf 1892515) (lf 1892515))) (node (node (lf 1204243) (lf 3490135) (lf 7969876223440722624526) (lf 1204243)) (node (lf 1466419) (lf 14227767363) (lf 1466419) (lf 1466419)) (node (lf 61028197523471) (lf 123156845821996) (lf 61028197523471) (lf 61028197523471)) (node (lf 110016824881924623630630988) (lf 828747553117241358) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1261056277933637652) (lf 100060054863888) (lf 8707655926492527198244) (lf 1261056277933637652)) (node (lf 135801968418967) (lf 918829986595848208) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254295) (lf 1080962874132250676) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577896691) (lf 1130522264866586662) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1409359877) (lf 16980385985) (lf 8707502788712033533960) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 107213927071788) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292319) (lf 963856087936253980) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 8855401037858544992332) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217805837) (lf 3506479) (lf 6789194529629104635916) (lf 42334217805837)) (node (lf 26941189316623) (lf 12885450816) (lf 26941189316623) (lf 26941189316623)) (node (lf 40136939708425) (lf 138549069316126) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876165) (lf 698140414741495816) (lf 1876165) (lf 1876165))) (node (node (lf 83418980840616371454885892) (lf 3178861) (lf 9002758786880050085908) (lf 83418980840616371454885892)) (node (lf 64324987297813) (lf 1144037463741677664) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510190609) (lf 8855256906177794457646) (lf 6510190609) (lf 6510190609)) (node (lf 130307497500845) (lf 972862741596012564) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10537312397) (lf 1335312) (lf 8707745999584586399782) (lf 10537312397)) (node (lf 12416639157) (lf 1144013269854748688) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 7822320307239519846454) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664461493) (lf 972874286937866288) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 7969732104954111623176) (lf 11074183301)) (node (lf 1515697) (lf 107214061289518) (lf 1515697) (lf 1515697)) (node (lf 1581245) (lf 131951865233436) (lf 1581245) (lf 1581245)) (node (lf 8523603999) (lf 1135023662652096590) (lf 8523603999) (lf 8523603999))) (node (node (lf 7527046286980775231620) (lf 3473723) (lf 6493920524759159963662) (lf 7527046286980775231620)) (node (lf 131403384938639) (lf 112155421147203) (lf 131403384938639) (lf 131403384938639)) (node (lf 13490495625) (lf 98967589650476) (lf 13490495625) (lf 13490495625)) (node (lf 2023655) (lf 1130533257969762312) (lf 2023655) (lf 2023655))) (node (node (lf 3691175955) (lf 3342711) (lf 9076689878363098628116) (lf 3691175955)) (node (lf 134702322458773) (lf 810733698323546128) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309215443) (lf 1080959575597367342) (lf 16309215443) (lf 16309215443)) (node (lf 110621361578709332567638062) (lf 972862741730230294) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14966579343) (lf 89620667285532) (lf 8781623053369664536624) (lf 14966579343)) (node (lf 1564843) (lf 1008918473160097808) (lf 1564843) (lf 1564843)) (node (lf 6510288969) (lf 9371954895824997842998) (lf 6510288969) (lf 6510288969)) (node (lf 13798732086115580952630) (lf 1071957876786708536) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 10134560903) (lf 3408145) (lf 7305793433487435923464) (lf 10134560903)) (node (lf 24741897609229) (lf 12080930868) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115941660810297348) (lf 95668115193886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876645) (lf 9298122900026426048596) (lf 876645) (lf 876645))) (node (node (lf 86871016292486) (lf 3211591) (lf 8781388847497343172622) (lf 86871016292486)) (node (lf 62125695672337) (lf 117653516173379) (lf 62125695672337) (lf 62125695672337)) (node (lf 112713566560397) (lf 9298077842039919706156) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 882790748511567884) (lf 1925227) (lf 1925227))) (node (node (lf 963870386419851410) (lf 3506559) (lf 9076626829067826954262) (lf 963870386419851410)) (node (lf 65424633258023) (lf 10603446288) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771141) (lf 7379517383576880857140) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584210993) (lf 1130512369127571492) (lf 7584210993) (lf 7584210993))) (node (node (lf 417827) (lf 774708756708950046) (lf 8781541999571487998020) (lf 417827)) (node (lf 4094074909) (lf 15033171984) (lf 4094074909) (lf 4094074909)) (node (lf 1007711) (lf 117660629778496) (lf 1007711) (lf 1007711)) (node (lf 1040507) (lf 1130522267014070342) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1138823) (lf 17114783935) (lf 1130538762373087342) (lf 1138823)) (node (lf 10847144912193109418018) (lf 1144003926154002462) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8523358271) (lf 9297969746852769595420) (lf 8523358271) (lf 8523358271)) (node (lf 8389402717) (lf 123158724870216) (lf 8389402717) (lf 8389402717))) (node (node (lf 9597722763) (lf 3309861) (lf 6493929530858903093260) (lf 9597722763)) (node (lf 130304812884133) (lf 1144014369366499382) (lf 130304812884133) (lf 130304812884133)) (node (lf 98531217821735768159698950) (lf 10603839518) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990851) (lf 9372026976508780085344) (lf 1990851) (lf 1990851))) (node (node (lf 12013707411) (lf 3318163) (lf 8707836058382994440206) (lf 12013707411)) (node (lf 12148170899) (lf 1080981569252753494) (lf 12148170899) (lf 12148170899)) (node (lf 7583948877) (lf 9372026947921477763116) (lf 7583948877) (lf 7583948877)) (node (lf 132507057873069) (lf 1062934733740933134) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 237595) (lf 112155286593552) (lf 7305739405685070168100) (lf 237595)) (node (lf 7010591510958326464662) (lf 1008901980485435408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 8855401024664405458996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880243) (lf 1130534359494672422) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483134469) (lf 139654889996480) (lf 7231790284410349322248) (lf 2483134469)) (node (lf 1368229) (lf 1008913530458210348) (lf 1368229) (lf 1368229)) (node (lf 17114325151) (lf 1134992876326469660) (lf 17114325151) (lf 17114325151)) (node (lf 14832738461) (lf 123158993305676) (lf 14832738461) (lf 14832738461))) (node (node (lf 81000834017453136398098436) (lf 3309873) (lf 9002803818478277361676) (lf 81000834017453136398098436)) (node (lf 91276186993368266130636814) (lf 1144019866924638272) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5973286981) (lf 7527055302971760164908) (lf 5973286981) (lf 5973286981)) (node (lf 15906676901) (lf 1130494775062216712) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516339626117) (lf 3162479) (lf 8781442893991406600212) (lf 99516339626117)) (node (lf 93091568007182266614972436) (lf 16107724912) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 7583899665) (lf 105564793733166) (lf 7583899665) (lf 7583899665)) (node (lf 8855504637150434525356) (lf 1130537656821645332) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14832345229) (lf 138551552344080) (lf 9076861025044543668262) (lf 14832345229)) (node (lf 516157) (lf 12214255632) (lf 516157) (lf 516157)) (node (lf 9076798002144061571222) (lf 954863182198456374) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513980596) (lf 1071953478740197424) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1105927) (lf 3211529) (lf 8707610875103090622472) (lf 1105927)) (node (lf 1400875) (lf 1080971124630487086) (lf 1400875) (lf 1400875)) (node (lf 565315) (lf 9372080982320913285148) (lf 565315) (lf 565315)) (node (lf 17114587351) (lf 1144031961552699470) (lf 17114587351) (lf 17114587351))) (node (node (lf 43432789811215) (lf 3375425) (lf 6124994650483552600078) (lf 43432789811215)) (node (lf 8781505959783715651726) (lf 1008918479804039244) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5302214667) (lf 8264961094718503436332) (lf 5302214667) (lf 5302214667)) (node (lf 16040911047) (lf 1107970729612066824) (lf 16040911047) (lf 16040911047))) (node (node (lf 30238650327059) (lf 3375485) (lf 6125057705276382412822) (lf 30238650327059)) (node (lf 9002839869819446395028) (lf 85767141687312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 116559910174766) (lf 1744981) (lf 1744981)) (node (lf 140203907735727) (lf 1130534358420930582) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 15100797085) (lf 954848888547205148) (lf 9076861030542101807152) (lf 15100797085)) (node (lf 1466523) (lf 116553870327824) (lf 1466523) (lf 1466523)) (node (lf 123709622509769) (lf 8265042170506912530496) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805995245751) (lf 1130538758749208632) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 11208351879) (lf 3424537) (lf 7969885227341442498568) (lf 11208351879)) (node (lf 59926672416805) (lf 1144013272338382900) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713432342661) (lf 8264961087021922041886) (lf 112713432342661) (lf 112713432342661)) (node (lf 942183) (lf 9298167936022699835476) (lf 942183) (lf 942183))) (node (node (lf 783713206178758790) (lf 3342663) (lf 7969741115451901263886) (lf 783713206178758790)) (node (lf 11216124835161333678096) (lf 131948912164931) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 130305886822541) (lf 1008900880974069804) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726059) (lf 1062934733606715404) (lf 15906726059) (lf 15906726059))) (node (node (lf 1543675913) (lf 85766403489808) (lf 9002902903167637831702) (lf 1543675913)) (node (lf 93694038668630720082395158) (lf 819749693805658128) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330671253) (lf 7527136372163099492404) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175194349) (lf 1130533259848810532) (lf 16175194349) (lf 16175194349))) (node (node (lf 1466531) (lf 864780749256523806) (lf 8781713136357328388164) (lf 1466531)) (node (lf 8389107741) (lf 1144046255204073488) (lf 8389107741) (lf 8389107741)) (node (lf 1810643) (lf 9298167925027583557696) (lf 1810643) (lf 1810643)) (node (lf 2056427) (lf 1130534361642156102) (lf 2056427) (lf 2056427)))))) (node (node (node (node (node (lf 548869) (lf 14020088513050138345532) (lf 1130533263338471512) (lf 548869)) (node (lf 12148121765) (lf 86866653634590) (lf 9002983994349209714758) (lf 12148121765)) (node (lf 12685058221) (lf 7526983236581629083676) (lf 12685058221) (lf 12685058221)) (node (lf 1827019) (lf 8265060189303468556360) (lf 1827019) (lf 1827019))) (node (node (lf 7305658333200028598407) (lf 3490077) (lf 9002983960264349253640) (lf 7305658333200028598407)) (node (lf 90673421238059478307651620) (lf 918834390481076278) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8412670172896167502018) (lf 7822320294045380313118) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 138552693194836) (lf 1925349) (lf 1925349))) (node (node (lf 1140973577) (lf 3244369) (lf 8781442890692871716878) (lf 1140973577)) (node (lf 12953460911) (lf 1597518) (lf 12953460911) (lf 12953460911)) (node (lf 1062970472097464460) (lf 8855392013067104190508) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941613) (lf 1107970729880502284) (lf 1941613) (lf 1941613))) (node (node (lf 5973155863) (lf 94562496643088) (lf 6789149506826970382372) (lf 5973155863)) (node (lf 135802102669491) (lf 1008900880973791248) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406036) (lf 8265042163909842763828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175177905) (lf 1130500274633703462) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 1335435) (lf 17114833121) (lf 6789032397843495747592) (lf 1335435)) (node (lf 11745419399) (lf 819749701120606252) (lf 11745419399) (lf 11745419399)) (node (lf 8523341871) (lf 7822284264148849655836) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 9372081006510169096264) (lf 8389369933) (lf 8389369933))) (node (node (lf 13624500363) (lf 3309863) (lf 6493992581253686394892) (lf 13624500363)) (node (lf 8707655931444491223180) (lf 954868679756505152) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 963880284776317062) (lf 117658348077086) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693637) (lf 139654083887216) (lf 7315693637) (lf 7315693637))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 6789077440436839301140) (lf 7748434236364146507923)) (node (lf 8929043885775664726162) (lf 1080987068958376032) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7584096335) (lf 810743595673223214) (lf 7584096335) (lf 7584096335)) (node (lf 132507057823949) (lf 1130493676355878932) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1269899) (lf 10939383824) (lf 7969885242734605287460) (lf 1269899)) (node (lf 9076653868811560468630) (lf 819754091852234768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881943) (lf 9371954894725486215220) (lf 122610110881943) (lf 122610110881943)) (node (lf 64329148440629) (lf 828759098861748272) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 6493929528659879837704) (lf 9463472261)) (node (lf 1368201) (lf 1144008874291871788) (lf 1368201) (lf 1368201)) (node (lf 11806208975238779568176) (lf 9371900838335818137628) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8523620447) (lf 138552156323916) (lf 8523620447) (lf 8523620447))) (node (node (lf 112710479093893) (lf 3424565) (lf 7969876222341210996748) (lf 112710479093893)) (node (lf 97318524510351) (lf 963880284506996808) (lf 97318524510351) (lf 97318524510351)) (node (lf 13490512069) (lf 95669054717996) (lf 13490512069) (lf 13490512069)) (node (lf 7986864231) (lf 882790748243132424) (lf 7986864231) (lf 7986864231))) (node (node (lf 954848892909928580) (lf 3457393) (lf 9002839851673342902292) (lf 954848892909928580)) (node (lf 134702322573477) (lf 16912769148) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396716473472743178256) (lf 109962840309806) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 69826572574767) (lf 792718756635082774) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10551960965571011592206) (lf 774708756574732316) (lf 9076626843361478115376) (lf 10551960965571011592206)) (node (lf 94905178124558540946620442) (lf 1135012667535654928) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287348821) (lf 8265105215404137693238) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975260759) (lf 882806692436803640) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1543626759) (lf 3457291) (lf 8707655911099364409352) (lf 1543626759)) (node (lf 11745452171) (lf 1144021519413788718) (lf 11745452171) (lf 11745452171)) (node (lf 1630403) (lf 8855211861385427648542) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348696) (lf 16107044942) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 81605370651179753903570950) (lf 3522881) (lf 6125057700878335901710) (lf 81605370651179753903570950)) (node (lf 26941189365777) (lf 13691805772) (lf 26941189365777) (lf 26941189365777)) (node (lf 1053954476615417994) (lf 7896107278036934131756) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16175128777) (lf 738675560435449868) (lf 16175128777) (lf 16175128777))) (node (node (lf 118209782145171) (lf 3506557) (lf 6789194535126662774806) (lf 118209782145171)) (node (lf 31339772796951) (lf 1144000075715018768) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762089264516544363790356) (lf 123156980039726) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1080995317913796782) (lf 792723704772952100) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 123158188507292) (lf 10940022812) (lf 8781541992974418231352) (lf 123158188507292)) (node (lf 9224227824150015983770) (lf 139646433083408) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123159866687688) (lf 954868679756595264) (lf 123159866687688) (lf 123159866687688)) (node (lf 1144050111280365782) (lf 1062957274601717828) (lf 1144050111280365782) (lf 1144050111280365782))))) (node (node (node (node (lf 548883) (lf 9335178535360133824700) (lf 1071986464089030764) (lf 548883)) (node (lf 15369412773) (lf 1080953531370700830) (lf 8781713147352444665944) (lf 15369412773)) (node (lf 16980091053) (lf 8264916049926136627228) (lf 16980091053) (lf 16980091053)) (node (lf 2056403) (lf 963880277192065096) (lf 2056403) (lf 2056403))) (node (node (lf 9740205138888510980100) (lf 3440927) (lf 6051171644292049518604) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 1008913531129298998) (lf 95119232770189) (lf 95119232770189)) (node (lf 8412670172895966150788) (lf 8855355976573503766558) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 9298167937122211463254) (lf 1925351) (lf 1925351))) (node (node (lf 3288473613) (lf 3539285) (lf 7305739393590442262542) (lf 3288473613)) (node (lf 16174686381) (lf 139646433083459) (lf 16174686381) (lf 16174686381)) (node (lf 7449731143) (lf 117659287601196) (lf 7449731143) (lf 7449731143)) (node (lf 62129722466349) (lf 738675560569667598) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5973155849) (lf 107214061027344) (lf 7231916400593078714404) (lf 5973155849)) (node (lf 135802102669463) (lf 1144008871808172048) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 9298077846437966217268) (lf 1761367) (lf 1761367)) (node (lf 7852679219) (lf 891803996086911014) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 7158066364012550996100) (lf 17114603713) (lf 6493893499862860808200) (lf 7158066364012550996100)) (node (lf 15503515783) (lf 918828892922937388) (lf 15503515783) (lf 15503515783)) (node (lf 12953575583) (lf 8265060165114212745244) (lf 12953575583) (lf 12953575583)) (node (lf 15101305037) (lf 13690847308) (lf 15101305037) (lf 15101305037))) (node (node (lf 24740957921293) (lf 3457325) (lf 9002749775282748817420) (lf 24740957921293)) (node (lf 1433647) (lf 1080969474624847936) (lf 1433647) (lf 1433647)) (node (lf 1646665) (lf 9371954882630858309662) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 698134917183275016) (lf 6778560549) (lf 6778560549))) (node (node (lf 5704491029) (lf 3228003) (lf 6493992585651732906004) (lf 5704491029)) (node (lf 31339638464533) (lf 1135030262339436640) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583932489) (lf 819750794927980590) (lf 7583932489) (lf 7583932489)) (node (lf 132507057627309) (lf 1130504671472320532) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10478164998020038606868) (lf 123156241842192) (lf 7969786164642314584102) (lf 10478164998020038606868)) (node (lf 4362543159) (lf 954862082686615568) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164807) (lf 105565330604086) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576181) (lf 1130511270421233712) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 8707538817509052563464) (lf 10000375941)) (node (lf 1515685) (lf 918829992434565166) (lf 1515685) (lf 1515685)) (node (lf 1441187618913452080) (lf 8855446047466539712540) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6376054815) (lf 1008922871206674510) (lf 6376054815) (lf 6376054815))) (node (node (lf 918820095354028164) (lf 3359035) (lf 8707836057283482812428) (lf 918820095354028164)) (node (lf 131403384971431) (lf 1144024267454660680) (lf 131403384971431) (lf 131403384971431)) (node (lf 13490512009) (lf 7896017206044386557996) (lf 13490512009) (lf 13490512009)) (node (lf 7986798631) (lf 972862740790706184) (lf 7986798631) (lf 7986798631))) (node (node (lf 954862087519248516) (lf 3162487) (lf 9002893894868871446548) (lf 954862087519248516)) (node (lf 101716973625493) (lf 17047249022) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150867) (lf 954858784151945262) (lf 14430150867) (lf 14430150867)) (node (lf 69826438291503) (lf 1130511268676403222) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12819095703) (lf 864780749122306076) (lf 8707755012281399296048) (lf 12819095703)) (node (lf 1548443) (lf 1080973869248479248) (lf 1548443) (lf 1548443)) (node (lf 5973401673) (lf 8855446061760190873654) (lf 5973401673) (lf 5973401673)) (node (lf 69826975031351) (lf 972878684984377400) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4764917767) (lf 3162383) (lf 7969822176946659196936) (lf 4764917767)) (node (lf 1417261) (lf 918833290969448500) (lf 1417261) (lf 1417261)) (node (lf 97926681115943860034904130) (lf 7895990176750040891422) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843421) (lf 17046683726) (lf 1843421) (lf 1843421))) (node (node (lf 96217938911371) (lf 3293509) (lf 7305649321597894688782) (lf 96217938911371)) (node (lf 62125695688721) (lf 1144026463994478659) (lf 62125695688721) (lf 62125695688721)) (node (lf 7315496973) (lf 8265060173910305767468) (lf 7315496973) (lf 7315496973)) (node (lf 1876169) (lf 1130500272888872972) (lf 1876169) (lf 1876169))) (node (node (lf 118209782145159) (lf 3408255) (lf 7305739397988488773654) (lf 118209782145159)) (node (lf 65424767508519) (lf 918821190502694928) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 9298239972726016966702) (lf 134704470319301) (lf 134704470319301)) (node (lf 1974385) (lf 882795697320525860) (lf 1974385) (lf 1974385))) (node (node (lf 303139) (lf 1144003926019784732) (lf 9076770962947600744504) (lf 303139)) (node (lf 4362575901) (lf 1080981565829988368) (lf 4362575901) (lf 4362575901)) (node (lf 1007709) (lf 8265096213702441074752) (lf 1007709) (lf 1007709)) (node (lf 1144050110474928310) (lf 1107993270875504708) (lf 1144050110474928310) (lf 1144050110474928310))))) (node (node (node (node (lf 1204357) (lf 14093884496544902398014) (lf 1108015261108060268) (lf 1204357)) (node (lf 8412526040113556504708) (lf 10603749406) (lf 9076897092324469669996) (lf 8412526040113556504708)) (node (lf 4362592311) (lf 7895990175650529263644) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956932425629850) (lf 1144024264971239496) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1006739467) (lf 3195173) (lf 6493920523659648335884) (lf 1006739467)) (node (lf 103915728511117) (lf 13087719478) (lf 103915728511117) (lf 103915728511117)) (node (lf 98530627489893313900199942) (lf 963857187447881758) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990891) (lf 139652339056726) (lf 1990891) (lf 1990891))) (node (node (lf 1543675923) (lf 3277145) (lf 8707745986390446866446) (lf 1543675923)) (node (lf 3691421747) (lf 14228676692) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644899552838074382) (lf 9298167914032467279916) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016382146554406048989228) (lf 1130504671069667342) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1261056277933637640) (lf 105564055535632) (lf 8781442902787499622436) (lf 1261056277933637640)) (node (lf 135802505322663) (lf 95662746484752) (lf 135802505322663) (lf 135802505322663)) (node (lf 47834326425623) (lf 12080234548) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443662547) (lf 1062940781927301158) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2483101701) (lf 16175079617) (lf 5534689829625983565832) (lf 2483101701)) (node (lf 11879637157) (lf 954857689941966892) (lf 11879637157) (lf 11879637157)) (node (lf 17114325175) (lf 1008892084881047580) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 117661435084876) (lf 16980353237) (lf 16980353237))) (node (node (lf 80999653353768227677749252) (lf 3178801) (lf 7305703363693911605260) (lf 80999653353768227677749252)) (node (lf 61026184060967) (lf 1135012670153392192) (lf 61026184060967) (lf 61026184060967)) (node (lf 5973286983) (lf 139648580960286) (lf 5973286983) (lf 5973286983)) (node (lf 1876133) (lf 738675560167014408) (lf 1876133) (lf 1876133))) (node (node (lf 99516339626131) (lf 3195245) (lf 6789194534027151147028) (lf 99516339626131)) (node (lf 93089501971846011145191444) (lf 16107044899) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7583932433) (lf 100067235512366) (lf 7583932433) (lf 7583932433)) (node (lf 139104127393965) (lf 1130522263658627092) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12684861589) (lf 548880) (lf 7969885243834116915238) (lf 12684861589)) (node (lf 12953526455) (lf 918834384642424848) (lf 12953526455) (lf 12953526455)) (node (lf 135804116066455) (lf 109963377180726) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664330421) (lf 1130522265537675312) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 6494001586253917896712) (lf 13221666949)) (node (lf 1450121) (lf 1008901984982138926) (lf 1450121) (lf 1450121)) (node (lf 12953526449) (lf 9298239962830412316700) (lf 12953526449) (lf 12953526449)) (node (lf 15101321431) (lf 1144030862041055310) (lf 15101321431) (lf 15101321431))) (node (node (lf 918828892453707908) (lf 3506491) (lf 6789068429939049660430) (lf 918828892453707908)) (node (lf 7010555477762724118670) (lf 112163272900684) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564270217) (lf 9371756731943835041836) (lf 14564270217) (lf 14564270217)) (node (lf 1892551) (lf 1071941932593037320) (lf 1892551) (lf 1892551))) (node (node (lf 3691241495) (lf 3449251) (lf 9003074038853966594068) (lf 3691241495)) (node (lf 6936804533563976614036) (lf 819740897712504848) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 11677581358) (lf 14430134419) (lf 14430134419)) (node (lf 110621361578709332299202606) (lf 1130522263792844822) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 122606218043535) (lf 85767142006812) (lf 9002983982254581809200) (lf 122606218043535)) (node (lf 1564827) (lf 1080976068271767568) (lf 1564827) (lf 1564827)) (node (lf 12691792317210438565960) (lf 131953610063926) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 113039213249465437307715638) (lf 1130534360702631992) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 11208302727) (lf 3457297) (lf 7969876220142187741192) (lf 11208302727)) (node (lf 59926403964965) (lf 12080144436) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681115943859833552900) (lf 9371729702649489375262) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 9371909876321398472788) (lf 942181) (lf 942181))) (node (node (lf 95667109314694) (lf 3227975) (lf 9002749776382260445198) (lf 95667109314694)) (node (lf 62126769446929) (lf 117660831105102) (lf 62126769446929) (lf 62126769446929)) (node (lf 130305886871693) (lf 9371864818334892130348) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 1130511268005314572) (lf 7449976939) (lf 7449976939))) (node (node (lf 963870385950048390) (lf 3539327) (lf 8707745990788493377558) (lf 963870385950048390)) (node (lf 65424633258007) (lf 1134993975837704208) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311307415701) (lf 7896026217641687826484) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584194609) (lf 972867689868099620) (lf 7584194609) (lf 7584194609))) (node (node (lf 1351843) (lf 878296495940796446) (lf 9076689904751377694788) (lf 1351843)) (node (lf 8389107765) (lf 1135030259721961488) (lf 8389107765) (lf 8389107765)) (node (lf 778267) (lf 9371909865326282195008) (lf 778267) (lf 778267)) (node (lf 2072827) (lf 1062958374113345606) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1204359) (lf 17114718431) (lf 5239505895649074839560) (lf 1204359)) (node (lf 10847144907794593103878) (lf 783720904101576748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4228309039) (lf 7379517370382741323804) (lf 4228309039) (lf 4228309039)) (node (lf 6510321693) (lf 131954818023496) (lf 6510321693) (lf 6510321693))) (node (node (lf 11476770955) (lf 3326245) (lf 6789077436038792790028) (lf 11476770955)) (node (lf 130303739076749) (lf 918839882200670272) (lf 130303739076749) (lf 130303739076749)) (node (lf 127008023060679) (lf 1144001175227056158) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990819) (lf 138553498501216) (lf 1990819) (lf 1990819))) (node (node (lf 14161191059) (lf 3375457) (lf 8781623034677966864398) (lf 14161191059)) (node (lf 16308936883) (lf 14362632278) (lf 16308936883) (lf 16308936883)) (node (lf 5302231057) (lf 138550008840236) (lf 5302231057) (lf 5302231057)) (node (lf 139104127639757) (lf 1071941932995690510) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 253979) (lf 112161125400592) (lf 7969822192339821985828) (lf 253979)) (node (lf 9076653869361651925158) (lf 1080959575597105168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 117659824472116) (lf 119311441748167) (lf 119311441748167)) (node (lf 16309182643) (lf 1098969578946330662) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4630618117) (lf 1144052859925168320) (lf 7305577260705321746440) (lf 4630618117)) (node (lf 12416589991) (lf 1080958479508570156) (lf 12416589991) (lf 12416589991)) (node (lf 9371810785588483047582) (lf 8265096193911231774748) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16980353181) (lf 9298167931624653324364) (lf 16980353181) (lf 16980353181))) (node (node (lf 95118293049483) (lf 3195187) (lf 9076590794773249785868) (lf 95118293049483)) (node (lf 91277957943850287122169894) (lf 918844288233209928) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 4899512329) (lf 783720898397323308) (lf 4899512329) (lf 4899512329)) (node (lf 16443547845) (lf 792718755695558664) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108525670533) (lf 3211631) (lf 9002803822876323872788) (lf 117108525670533)) (node (lf 93091568025198314593222676) (lf 1135039058432458864) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7584096273) (lf 9371810776238875213870) (lf 7584096273) (lf 7584096273)) (node (lf 9298226494919463764140) (lf 738675561106538518) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 121506572181645) (lf 139648916504592) (lf 7305739412282139934768) (lf 121506572181645)) (node (lf 499763) (lf 1135007169977434128) (lf 499763) (lf 499763)) (node (lf 9076770979996205891734) (lf 963870381587415094) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135041812513849524) (lf 1130534360165761072) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1006706695) (lf 3227913) (lf 6789194527430081380360) (lf 1006706695)) (node (lf 3154485291) (lf 11678277678) (lf 3154485291) (lf 3154485291)) (node (lf 581699) (lf 6715389548831227346974) (lf 581699) (lf 581699)) (node (lf 14967038111) (lf 1080987063388209230) (lf 14967038111) (lf 14967038111))) (node (node (lf 43433863553039) (lf 3408193) (lf 6493929531958414721038) (lf 43433863553039)) (node (lf 8781505959783715618958) (lf 1080976068271767619) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 99740291179273090748661770) (lf 8265006130714777223212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911015) (lf 1130538755527983112) (lf 16040911015) (lf 16040911015))) (node (node (lf 47832446984211) (lf 3391869) (lf 6493992586751244533782) (lf 47832446984211)) (node (lf 9002857884217955877012) (lf 954848888546885648) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610181) (lf 8855401021365870575662) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203773485231) (lf 1107970730551590934) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 15101075615) (lf 963856087936163868) (lf 9076897059339120836656) (lf 15101075615)) (node (lf 2056371) (lf 117653516173328) (lf 2056371) (lf 2056371)) (node (lf 123709622493385) (lf 109964048269376) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310323415) (lf 891820488761327684) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 13355835527) (lf 3375389) (lf 8707754990291166740488) (lf 13355835527)) (node (lf 59927477755949) (lf 1144013269854871604) (lf 59927477755949) (lf 59927477755949)) (node (lf 117111478853765) (lf 8855256897381701435422) (lf 117111478853765) (lf 117111478853765)) (node (lf 843843) (lf 9371954912317672259668) (lf 843843) (lf 843843))) (node (node (lf 9346855575561) (lf 3244363) (lf 6789194530728616263694) (lf 9346855575561)) (node (lf 11216124835161333661712) (lf 131954482479182) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 130306960629901) (lf 1080958476085739564) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943819) (lf 1130533258238197772) (lf 16040943819) (lf 16040943819))) (node (node (lf 3825393685) (lf 107212852920336) (lf 9002983967960930648086) (lf 3825393685)) (node (lf 93696104730989123407855654) (lf 900814488306286608) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206549) (lf 864790089736650804) (lf 134705007206549) (lf 134705007206549)) (node (lf 1974511) (lf 1071946881670430756) (lf 1974511) (lf 1974511))) (node (node (lf 1351717) (lf 864777994370547742) (lf 9003074065242245660740) (lf 1351717)) (node (lf 12953559221) (lf 16912449552) (lf 12953559221) (lf 12953559221)) (node (lf 1810635) (lf 9371954901322555981888) (lf 1810635) (lf 1810635)) (node (lf 2072701) (lf 1098987171132375110) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 90119) (lf 114852565098911132447113276) (lf 1071975468972752984) (lf 90119)) (node (lf 11611185285) (lf 954849988058832926) (lf 9076770970644182138950) (lf 11611185285)) (node (lf 12685058205) (lf 7895918118056491204636) (lf 12685058205) (lf 12685058205)) (node (lf 2056415) (lf 8855355999663247949896) (lf 2056415) (lf 2056415))) (node (node (lf 1122313) (lf 3522845) (lf 9076770936559321677832) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 100066497511478) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7822338331541218279556) (lf 109961766567966) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 139652204838996) (lf 1990885) (lf 1990885))) (node (node (lf 3288473615) (lf 3277139) (lf 9002803819577788989454) (lf 3288473615)) (node (lf 16174686383) (lf 138549404860494) (lf 16174686383) (lf 16174686383)) (node (lf 8707854107422429315212) (lf 116559775957036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792478765) (lf 1130538755796418572) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3825377289) (lf 107213926793232) (lf 7305658340891777351716) (lf 3825377289)) (node (lf 105015777091735) (lf 1080958476085461008) (lf 105015777091735) (lf 105015777091735)) (node (lf 9002984002601856041108) (lf 109963242962996) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1974449) (lf 1130504672680280102) (lf 1974449) (lf 1974449)))) (node (node (node (lf 1597579) (lf 17114833089) (lf 7305541231908302716936) (lf 1597579)) (node (lf 15503581351) (lf 864785697394393132) (lf 15503581351) (lf 15503581351)) (node (lf 8523341855) (lf 105563585773596) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 963882476215320652) (lf 6241755165) (lf 6241755165))) (node (node (lf 7453250302387237781643) (lf 3326247) (lf 6789140486433576091660) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 963875879145463872) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1035937878814244998) (lf 9371909846634584522782) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693605) (lf 9372081028500401651824) (lf 7315693605) (lf 7315693605))) (node (node (lf 1220629) (lf 3539297) (lf 7969669061156398088212) (lf 1220629)) (node (lf 1482805) (lf 15033720928) (lf 1482805) (lf 1482805)) (node (lf 6510206993) (lf 8264952088618760306734) (lf 6510206993) (lf 6510206993)) (node (lf 132507057823917) (lf 747682760227078164) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1286173) (lf 5235040272) (lf 8707755005684329529380) (lf 1286173)) (node (lf 1515577) (lf 864790088797028368) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 131953475846196) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329169461) (lf 828759096714264624) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 10000343173) (lf 3195139) (lf 6789077433839769534472) (lf 10000343173)) (node (lf 12416589989) (lf 864786796906020910) (lf 12416589989) (lf 12416589989)) (node (lf 1441187619047702584) (lf 8855401011470265925660) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338079) (lf 139651667968076) (lf 6510338079) (lf 6510338079))) (node (node (lf 112711552835717) (lf 3359031) (lf 8707745985290935238668) (lf 112711552835717)) (node (lf 131403519221931) (lf 13423108168) (lf 131403519221931) (lf 131403519221931)) (node (lf 110514274869385) (lf 9371729710346070769708) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927751) (lf 1130511267736879112) (lf 7449927751) (lf 7449927751))) (node (node (lf 954862087519248530) (lf 3482023) (lf 7305793440084505690132) (lf 954862087519248530)) (node (lf 134702322573461) (lf 16912449603) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728595) (lf 9371846805035894243374) (lf 1728595) (lf 1728595)) (node (lf 62129856700463) (lf 1130500273559961622) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10551960982613777399830) (lf 878296495806578716) (lf 7305793455477668479024) (lf 10551960982613777399830)) (node (lf 1564861) (lf 1144019866924613648) (lf 1564861) (lf 1564861)) (node (lf 48934106603593) (lf 8855401025763917086774) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826975260727) (lf 1130511270958104632) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 2617368583) (lf 3178765) (lf 8781442887394336833544) (lf 2617368583)) (node (lf 15772016811) (lf 819754099167117364) (lf 15772016811) (lf 15772016811)) (node (lf 1663171) (lf 94568603549726) (lf 1663171) (lf 1663171)) (node (lf 15101321433) (lf 1135039055815114830) (lf 15101321433) (lf 15101321433))) (node (node (lf 81605370723237347941498886) (lf 3547567) (lf 6493992582353198022670) (lf 81605370723237347941498886)) (node (lf 62125695688749) (lf 1135019267223158860) (lf 62125695688749) (lf 62125695688749)) (node (lf 1679437) (lf 8855337969871575646252) (lf 1679437) (lf 1679437)) (node (lf 1974503) (lf 1130493675819008012) (lf 1974503) (lf 1974503))) (node (node (lf 100615985488007) (lf 3539325) (lf 7305703369191469744150) (lf 100615985488007)) (node (lf 65424767508531) (lf 783713199668314128) (lf 65424767508531) (lf 65424767508531)) (node (lf 102762974726248130400632852) (lf 9298167915131978907694) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144046262788374702) (lf 1130500274499485732) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 15033958558) (lf 10469531676) (lf 9076689898154307928120) (lf 15033958558)) (node (lf 1548349) (lf 14227767312) (lf 1548349) (lf 1548349)) (node (lf 123159866671304) (lf 1008911876090347584) (lf 123159866671304) (lf 123159866671304)) (node (lf 1144050111280365750) (lf 1130533261996294212) (lf 1144050111280365750) (lf 1144050111280365750))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089087) (lf 1130534364192292972) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 1080950779504255006) (lf 9076861052532334362712) (lf 99517413499013)) (node (lf 16980091037) (lf 94568469331996) (lf 16980091037) (lf 16980091037)) (node (lf 1728667) (lf 1080973869248528456) (lf 1728667) (lf 1728667))) (node (node (lf 13490004103) (lf 3473695) (lf 6493893502061884063756) (lf 13490004103)) (node (lf 130303739125925) (lf 1080963977066709046) (lf 130303739125925) (lf 130303739125925)) (node (lf 1630279) (lf 112160789856286) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 131955757547606) (lf 1990887) (lf 1990887))) (node (node (lf 3288473609) (lf 3359063) (lf 7969822180245194080270) (lf 3288473609)) (node (lf 132504104607917) (lf 1008922877850550356) (lf 132504104607917) (lf 132504104607917)) (node (lf 5302181903) (lf 9371909854331165917228) (lf 5302181903) (lf 5302181903)) (node (lf 68726792429613) (lf 747682759824424974) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1261038683465875464) (lf 98966985670672) (lf 7305703376888051138596) (lf 1261038683465875464)) (node (lf 100617327796375) (lf 819750793317302288) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254343) (lf 963869282075787316) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986896947) (lf 1130512369261789222) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 1089541) (lf 16980517089) (lf 6789041405042750504968) (lf 1089541)) (node (lf 100617059360903) (lf 918841537910636588) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114341567) (lf 112160655638556) (lf 17114341567) (lf 17114341567)) (node (lf 16980386013) (lf 8265096220299510841420) (lf 16980386013) (lf 16980386013))) (node (node (lf 42333143965709) (lf 3359023) (lf 6494001588452941152268) (lf 42333143965709)) (node (lf 26941189349415) (lf 1080969471201927232) (lf 26941189349415) (lf 26941189349415)) (node (lf 4899528773) (lf 131951999451166) (lf 4899528773) (lf 4899528773)) (node (lf 1941733) (lf 698136016694919176) (lf 1941733) (lf 1941733))) (node (node (lf 5704687637) (lf 3260771) (lf 7305649324896429572116) (lf 5704687637)) (node (lf 64325255864357) (lf 1135030264486920288) (lf 64325255864357) (lf 64325255864357)) (node (lf 5167980561) (lf 7896026214343152943150) (lf 5167980561) (lf 5167980561)) (node (lf 139104127590605) (lf 882790749048438804) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10478164998020038606860) (lf 131952334995472) (lf 7969822193439333613606) (lf 10478164998020038606860)) (node (lf 4362543157) (lf 12080021520) (lf 4362543157) (lf 4362543157)) (node (lf 118211661586583) (lf 7527172402059630149686) (lf 118211661586583) (lf 118211661586583)) (node (lf 134706483601589) (lf 891809493645049904) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 6493992579054663139336) (lf 11074117765)) (node (lf 1351817) (lf 918841538044854318) (lf 1351817) (lf 1351817)) (node (lf 12953575609) (lf 123155772080156) (lf 12953575609) (lf 12953575609)) (node (lf 8523604047) (lf 1080980466318344270) (lf 8523604047) (lf 8523604047))) (node (node (lf 918828891447050372) (lf 3391803) (lf 9076861010750892507148) (lf 918828891447050372)) (node (lf 131403384971407) (lf 1144024269602144328) (lf 131403384971407) (lf 131403384971407)) (node (lf 14564270277) (lf 8264952087519248678956) (lf 14564270277) (lf 14564270277)) (node (lf 6912794663) (lf 1130522262853320712) (lf 6912794663) (lf 6912794663))) (node (node (lf 1237015) (lf 3252619) (lf 9076680871163843870740) (lf 1237015)) (node (lf 134702591025301) (lf 1144052854756982908) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309199059) (lf 963865983540903982) (lf 16309199059) (lf 16309199059)) (node (lf 69826438094895) (lf 891797948437413910) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14966579351) (lf 864776894858919964) (lf 9076689893756261417008) (lf 14966579351)) (node (lf 2056381) (lf 13422362640) (lf 2056381) (lf 2056381)) (node (lf 6510288981) (lf 123157516910646) (lf 6510288981) (lf 6510288981)) (node (lf 13798732086116386258998) (lf 1130522266074546232) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 4765048839) (lf 3211535) (lf 8707691939896383438856) (lf 4765048839)) (node (lf 26941055131685) (lf 954862087988478004) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926090784102505085681668) (lf 8264925058224903012382) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843417) (lf 1144052852273938510) (lf 1843417) (lf 1843417))) (node (node (lf 96217938911367) (lf 3342661) (lf 7969732108252646506510) (lf 96217938911367)) (node (lf 35737416605713) (lf 116553870327875) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928551661581) (lf 8855355984270085161004) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974473) (lf 828747552983023628) (lf 1974473) (lf 1974473))) (node (node (lf 819742003734659206) (lf 3441023) (lf 7969822184643240591382) (lf 819742003734659206)) (node (lf 65424767508503) (lf 86866653331472) (lf 65424767508503) (lf 65424767508503)) (node (lf 117112149942421) (lf 138550143057966) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584211053) (lf 1130511269615927332) (lf 7584211053) (lf 7584211053))) (node (node (lf 319523) (lf 1144000075715338268) (lf 9076861034940148318264) (lf 319523)) (node (lf 8389140541) (lf 14362001424) (lf 8389140541) (lf 8389140541)) (node (lf 761883) (lf 116561118134336) (lf 761883) (lf 761883)) (node (lf 9372058511608756486326) (lf 1130538759554515012) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1335429) (lf 14093884496544365527102) (lf 1108015258960576620) (lf 1335429)) (node (lf 1368103) (lf 1134996726899245086) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 8264925057125391384604) (lf 4362592303) (lf 4362592303)) (node (lf 1810525) (lf 117661166649416) (lf 1810525) (lf 1810525))) (node (node (lf 2885804043) (lf 3227941) (lf 7969660049559096819724) (lf 2885804043)) (node (lf 130304812916909) (lf 1135007172595253302) (lf 130304812916909) (lf 130304812916909)) (node (lf 98531217785703672605851654) (lf 1008893184392675358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 131956428636256) (lf 1925315) (lf 1925315))) (node (node (lf 3422724115) (lf 3359067) (lf 7969885230639977381902) (lf 3422724115)) (node (lf 92487031301390908245950482) (lf 1135023665269669972) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5302231113) (lf 9371954890327439704108) (lf 5302231113) (lf 5302231113)) (node (lf 139104396091627) (lf 882790748645785614) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1261056277933621256) (lf 105557613084688) (lf 9002803831672416895012) (lf 1261056277933621256)) (node (lf 135802505322647) (lf 954858784151683088) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426780905495) (lf 8265096207105371308084) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662515) (lf 1130533259983028262) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630585349) (lf 139654890127584) (lf 6493920521460625080328) (lf 4630585349)) (node (lf 12416508069) (lf 963864889196724268) (lf 12416508069) (lf 12416508069)) (node (lf 12819226783) (lf 1080949679992717340) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 9371909871923351961676) (lf 14832803997) (lf 14832803997))) (node (node (lf 81000833945388945089052676) (lf 3211569) (lf 7969786150348663422988) (lf 81000833945388945089052676)) (node (lf 61026184060943) (lf 1135012667535679552) (lf 61026184060943) (lf 61026184060943)) (node (lf 4899528713) (lf 6641611587432091074604) (lf 4899528713) (lf 4899528713)) (node (lf 16443613413) (lf 1130493675550572552) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108525670547) (lf 3244397) (lf 7969786154746709934100) (lf 117108525670547)) (node (lf 93091568025198314593337380) (lf 16107462768) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7584096329) (lf 9371765740242601426990) (lf 7584096329) (lf 7584096329)) (node (lf 9298240007368016167116) (lf 1062934734143586324) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14832345237) (lf 1597456) (lf 8707836071577133973542) (lf 14832345237)) (node (lf 12953526453) (lf 100060793061392) (lf 12953526453) (lf 12953526453)) (node (lf 9076798002144061571270) (lf 9298059833138968330294) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 134705544077493) (lf 1062946279485440048) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 6789149491433807593480) (lf 13221798021)) (node (lf 1515657) (lf 1008913530592428078) (lf 1515657) (lf 1515657)) (node (lf 1581241) (lf 138548935098396) (lf 1581241) (lf 1581241)) (node (lf 17114603743) (lf 1080981565829988430) (lf 17114603743) (lf 17114603743))) (node (node (lf 1171471) (lf 3522875) (lf 7969660050658608447502) (lf 1171471)) (node (lf 8781505959783715651750) (lf 954875284275494988) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 972888033719779464) (lf 7379517379178834346028) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1892519) (lf 1130534357481406472) (lf 1892519) (lf 1892519))) (node (node (lf 5838725143) (lf 3187075) (lf 9076861015148939018260) (lf 5838725143)) (node (lf 9002857885867424759972) (lf 864776894657298448) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309182611) (lf 1135002771931119662) (lf 16309182611) (lf 16309182611)) (node (lf 132507192090799) (lf 1062934734277804054) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 8191210140077751713934) (lf 107212853329948) (lf 9076770958549554233392) (lf 8191210140077751713934)) (node (lf 2056383) (lf 13690830864) (lf 2056383) (lf 2056383)) (node (lf 123709622509781) (lf 138550679928886) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310421719) (lf 1098979471933243419) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13355786375) (lf 3178773) (lf 8707745983091911983112) (lf 13355786375)) (node (lf 33538393350181) (lf 13087703092) (lf 33538393350181) (lf 33538393350181)) (node (lf 117111747322053) (lf 7379508364282998194206) (lf 117111747322053) (lf 117111747322053)) (node (lf 827427) (lf 8855446078252865290324) (lf 827427) (lf 827427))) (node (node (lf 95668115988618) (lf 3260743) (lf 9076536752677232869390) (lf 95668115988618)) (node (lf 11216124835161333678124) (lf 123156241842254) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 130306960629957) (lf 954857684640317484) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 891797947766325260) (lf 16040960235) (lf 16040960235))) (node (node (lf 963870386419851398) (lf 1335363) (lf 9076680872263355498518) (lf 963870386419851398)) (node (lf 34638307581975) (lf 1144001175226662928) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704738771093) (lf 8264961099116549947444) (lf 134704738771093) (lf 134704738771093)) (node (lf 1657386792662171696) (lf 1130522264732368932) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1368227) (lf 783715955963707422) (lf 8707836088069808390212) (lf 1368227)) (node (lf 4094009373) (lf 16107044880) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608356753915930) (lf 8855446067257749012544) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089211) (lf 1130533262130511942) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1335431) (lf 17114718399) (lf 5460866824533992112136) (lf 1335431)) (node (lf 10847144912192639614982) (lf 878297596391964716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4228309023) (lf 7822239228152575868956) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 9372026963314640552008) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624254603) (lf 3162407) (lf 7969669056758351577100) (lf 13624254603)) (node (lf 130304812884109) (lf 105564055650368) (lf 130304812884109) (lf 130304812884109)) (node (lf 118210990497927) (lf 116558836432926) (lf 118210990497927) (lf 118210990497927)) (node (lf 8929278100447367282850) (lf 139653010145376) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 12013723795) (lf 3408225) (lf 9076770939857856561166) (lf 12013723795)) (node (lf 12282388627) (lf 14362001475) (lf 12282388627) (lf 12282388627)) (node (lf 6510207049) (lf 139649520484396) (lf 6510207049) (lf 6510207049)) (node (lf 139104127639725) (lf 1130534357884059662) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1286299) (lf 112155286855696) (lf 8707691955289546227748) (lf 1286299)) (node (lf 9076653869361651925142) (lf 11677319184) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415315) (lf 9371909858729212428340) (lf 135804250415315) (lf 135804250415315)) (node (lf 9224480056519836713138) (lf 1107976778201088038) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483200005) (lf 139654084690112) (lf 7969660047360073564168) (lf 2483200005)) (node (lf 11879637129) (lf 11544059948) (lf 11879637129) (lf 11879637129)) (node (lf 1581121) (lf 8855392004271011168284) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 9371954907919625748556) (lf 1826911) (lf 1826911))) (node (node (lf 112710479093899) (lf 3277107) (lf 7231952416195958210572) (lf 112710479093899)) (node (lf 91277957880799342247591950) (lf 109962102161480) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 48933166948361) (lf 7822203208151649861676) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 1130500272620437512) (lf 16443547813) (lf 16443547813))) (node (node (lf 117110136348821) (lf 3244399) (lf 7305739396888977145876) (lf 117110136348821)) (node (lf 101716973740181) (lf 1135039060579942512) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396644405983100600336) (lf 7527172397661583638574) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1957999) (lf 1130493676490096662) (lf 1957999) (lf 1957999))) (node (node (lf 8117414155484147122316) (lf 139646432993296) (lf 7969822198936891752496) (lf 8117414155484147122316)) (node (lf 499755) (lf 954868679756480528) (lf 499755) (lf 499755)) (node (lf 9076798002144061472918) (lf 1008906378532208694) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1103514964915290292) (lf 1098975076504469552) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1543577607) (lf 3293449) (lf 7231916385199915925512) (lf 1543577607)) (node (lf 11745468587) (lf 11677491246) (lf 11745468587) (lf 11745468587)) (node (lf 614467) (lf 7527046288075924013086) (lf 614467) (lf 614467)) (node (lf 17114587295) (lf 15033172046) (lf 17114587295) (lf 17114587295))) (node (node (lf 25840603750411) (lf 3440961) (lf 7305586271203111387150) (lf 25840603750411)) (node (lf 8781505959233624260750) (lf 1080976073842098252) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772262603) (lf 105564659515436) (lf 15772262603) (lf 15772262603)) (node (lf 16577781959) (lf 698136016963354636) (lf 16577781959) (lf 16577781959))) (node (node (lf 47832447049751) (lf 3416479) (lf 7305649325995941199894) (lf 47832447049751)) (node (lf 9002857885867424645268) (lf 1008892084880637968) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972254741) (lf 117659421818926) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203773452463) (lf 1130538756467507222) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 15101075613) (lf 1080953531236483100) (lf 7969876246530466807864) (lf 15101075613)) (node (lf 1400987) (lf 131948912164880) (lf 1400987) (lf 1400987)) (node (lf 1008925627905638600) (lf 918839882334961728) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 140204310323383) (lf 1130512371275055172) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 11208417415) (lf 3391773) (lf 9076689871766028861448) (lf 11208417415)) (node (lf 59926672416781) (lf 864791194952532022) (lf 59926672416781) (lf 59926672416781)) (node (lf 125907571875973) (lf 100066161770526) (lf 125907571875973) (lf 125907571875973)) (node (lf 942147) (lf 131955623329876) (lf 942147) (lf 942147))) (node (node (lf 26939175854093) (lf 3457359) (lf 7231916388498450808846) (lf 26939175854093)) (node (lf 11879702701) (lf 639011) (lf 11879702701) (lf 11879702701)) (node (lf 1062970472097464516) (lf 11543363628) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943787) (lf 1071941932861472780) (lf 16040943787) (lf 16040943787))) (node (node (lf 5972877333) (lf 89620801110032) (lf 9076861016248450646038) (lf 5972877333)) (node (lf 93696104730989123407855638) (lf 918828887084204048) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 7822284277342989189172) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175194289) (lf 1130534359360454692) (lf 16175194289) (lf 16175194289))) (node (node (lf 10773132750418740527108) (lf 900809546275553310) (lf 9076861041537218084932) (lf 10773132750418740527108)) (node (lf 12953559213) (lf 17046683664) (lf 12953559213) (lf 12953559213)) (node (lf 2056413) (lf 131954281152576) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675347548) (lf 1107994370387132486) (lf 14020088513050675347548) (lf 14020088513050675347548)))))) (node (node (node (node (node (lf 155659) (lf 16980549869) (lf 1130534362850115672) (lf 155659)) (node (lf 15369347237) (lf 1008895937332641822) (lf 9076861042636729712710) (lf 15369347237)) (node (lf 16980091061) (lf 86871887822876) (lf 16980091061) (lf 16980091061)) (node (lf 1826971) (lf 112163608428616) (lf 1826971) (lf 1826971))) (node (node (lf 4899020805) (lf 3359007) (lf 8781713103371979554824) (lf 4899020805)) (node (lf 90673421238057828838834188) (lf 963877534855512118) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8412634141899923931268) (lf 9298059819944828796958) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 9372081013107238862932) (lf 1876163) (lf 1876163))) (node (node (lf 26939175837705) (lf 3391829) (lf 9076590795872761413646) (lf 26939175837705)) (node (lf 132504104607919) (lf 138551552344142) (lf 132504104607919) (lf 132504104607919)) (node (lf 1062970472097415308) (lf 9298113870836938735660) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68727060930637) (lf 698139315632504846) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5972860937) (lf 95668450738192) (lf 7969741127546529169444) (lf 5972860937)) (node (lf 101717107859607) (lf 11543085072) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 7896125296833490157620) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1990771) (lf 882796796832153638) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1335443) (lf 17114734817) (lf 7969624018563054534664) (lf 1335443)) (node (lf 12282290311) (lf 864785690951942188) (lf 12282290311) (lf 12282290311)) (node (lf 12953575607) (lf 109961632350236) (lf 12953575607) (lf 12953575607)) (node (lf 8389369885) (lf 1008918473160114252) (lf 8389369885) (lf 8389369885))) (node (node (lf 1155085) (lf 3375405) (lf 7305649320498383061004) (lf 1155085)) (node (lf 8707709974640019669132) (lf 1008911880586788928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8486466154191170060422) (lf 123155906297886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 139654889193596) (lf 7852564549) (lf 7852564549))) (node (node (lf 1946329107) (lf 3162467) (lf 8707538824106122330132) (lf 1946329107)) (node (lf 31339638579237) (lf 15033172035) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583948817) (lf 98967723868206) (lf 7583948817) (lf 7583948817)) (node (lf 139104396091597) (lf 792718756500865044) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10478020865789331144716) (lf 116553870237712) (lf 8707836070477622345764) (lf 10478020865789331144716)) (node (lf 35737953558581) (lf 918833285130780688) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441649815) (lf 139650057355316) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724904574675183108148) (lf 1130504673351368752) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 7305586267904576503816) (lf 11074084997)) (node (lf 1450149) (lf 900815593925050414) (lf 1450149) (lf 1450149)) (node (lf 1441187619047702576) (lf 117658213859356) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6376054863) (lf 9372081008709192351820) (lf 6376054863) (lf 6376054863))) (node (node (lf 112711552966797) (lf 3408183) (lf 7969885229540465754124) (lf 112711552966797)) (node (lf 131403519221903) (lf 13422362691) (lf 131403519221903) (lf 131403519221903)) (node (lf 14564270279) (lf 7379508371979579588652) (lf 14564270279) (lf 14564270279)) (node (lf 7449927719) (lf 891797947497889800) (lf 7449927719) (lf 7449927719))) (node (node (lf 954862087049461892) (lf 3424627) (lf 7969876226739257507860) (lf 954862087049461892)) (node (lf 103916265447573) (lf 17046986878) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 7896125293534955274286) (lf 5839167571) (lf 5839167571)) (node (lf 69826438324271) (lf 1130504671606538262) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10551960982613777399822) (lf 783715955829489692) (lf 7969876242132420296752) (lf 10551960982613777399822)) (node (lf 1548467) (lf 918844280247222288) (lf 1548467) (lf 1548467)) (node (lf 5973401685) (lf 117659958689846) (lf 5973401685) (lf 5973401685)) (node (lf 69826975162455) (lf 891813891691561016) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 4764852231) (lf 3195149) (lf 7231952413996934955016) (lf 4764852231)) (node (lf 15771984011) (lf 864790095440904244) (lf 15771984011) (lf 15771984011)) (node (lf 1728707) (lf 9297933719155262193694) (lf 1728707) (lf 1728707)) (node (lf 1843423) (lf 1144046255204073550) (lf 1843423) (lf 1843423))) (node (node (lf 81605370723245044590043146) (lf 3178821) (lf 6789140487533087719438) (lf 81605370723245044590043146)) (node (lf 35737416622097) (lf 1135019269370642508) (lf 35737416622097) (lf 35737416622097)) (node (lf 7315497029) (lf 109962706092076) (lf 7315497029) (lf 7315497029)) (node (lf 1892553) (lf 747682759690207244) (lf 1892553) (lf 1892553))) (node (node (lf 118208171532423) (lf 3359103) (lf 7969786155846221561878) (lf 118208171532423)) (node (lf 34638441930791) (lf 810734797835190288) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726246480931749908) (lf 9371954891426951331886) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1144046262788341934) (lf 828752501791981604) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 15033958556) (lf 1134996726765027356) (lf 8707836081472738623544) (lf 15033958556)) (node (lf 4362575925) (lf 1135023662652096528) (lf 4362575925) (lf 4362575925)) (node (lf 778333) (lf 12885540928) (lf 778333) (lf 778333)) (node (lf 1144050111280234678) (lf 1071964473856475204) (lf 1144050111280234678) (lf 1144050111280234678))))) (node (node (node (node (lf 1106053) (lf 14093884496544902529118) (lf 1099008061853302892) (lf 1106053)) (node (lf 125906229502117) (lf 10603487262) (lf 9076897081329353392216) (lf 125906229502117)) (node (lf 9298023808193998979228) (lf 7379481341585722294300) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 2056395) (lf 13422411848) (lf 2056395) (lf 2056395))) (node (node (lf 13490004101) (lf 3490079) (lf 6789041407241773760524) (lf 13490004101)) (node (lf 130303739125901) (lf 12215148598) (lf 130303739125901) (lf 130303739125901)) (node (lf 47834058006599) (lf 9298077834343338311710) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892547) (lf 9372026971011221946454) (lf 1892547) (lf 1892547))) (node (node (lf 10035244958226898321416) (lf 3424599) (lf 8781478919489890746382) (lf 10035244958226898321416)) (node (lf 1080969475564880044) (lf 14228414548) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7449731087) (lf 8855446056262632734764) (lf 7449731087) (lf 7449731087)) (node (lf 68726792233005) (lf 792718756098211854) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1261056275651919880) (lf 100066497314832) (lf 7969786163542802956324) (lf 1261056275651919880)) (node (lf 135801968418983) (lf 900815587817930768) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106488855) (lf 1008905279020580916) (lf 48934106488855) (lf 48934106488855)) (node (lf 111830139851395719213236274) (lf 972868789379727398) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 872488965) (lf 16980517057) (lf 7969633025762309292040) (lf 872488965)) (node (lf 127005875364007) (lf 94568939372588) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292335) (lf 954848888547295260) (lf 12819292335) (lf 12819292335)) (node (lf 15101304989) (lf 8855392030659290234956) (lf 15101304989) (lf 15101304989))) (node (node (lf 42334217707533) (lf 3457327) (lf 6789149493632830849036) (lf 42334217707533)) (node (lf 34637904994343) (lf 12886237248) (lf 34637904994343) (lf 34637904994343)) (node (lf 48933166964805) (lf 9298239963929923944478) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007269) (lf 698139315229851656) (lf 2007269) (lf 2007269))) (node (node (lf 46732801187861) (lf 3342691) (lf 9002749779680795328532) (lf 46732801187861)) (node (lf 64325255864341) (lf 1144037461594194016) (lf 64325255864341) (lf 64325255864341)) (node (lf 7584096333) (lf 8264961095818015064110) (lf 7584096333) (lf 7584096333)) (node (lf 139104127590573) (lf 891797948303196180) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 85837127663780156267462668) (lf 131948912074768) (lf 7969876236634862157862) (lf 85837127663780156267462668)) (node (lf 106115288719541) (lf 1135006070465789968) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164759) (lf 900819986267308086) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664461525) (lf 1130512369932877872) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 6789140484234552836104) (lf 13221601413)) (node (lf 12416589961) (lf 95668451000366) (lf 12416589961) (lf 12416589961)) (node (lf 1581247) (lf 9371954881531346681884) (lf 1581247) (lf 1581247)) (node (lf 6375989279) (lf 14227767374) (lf 6375989279) (lf 6375989279))) (node (node (lf 918828892453707914) (lf 3440955) (lf 6051198666989325418510) (lf 918828892453707914)) (node (lf 105015105872015) (lf 112161125417036) (lf 105015105872015) (lf 105015105872015)) (node (lf 119310502109321) (lf 8855247897879028072492) (lf 119310502109321) (lf 119310502109321)) (node (lf 1958119) (lf 1062934733338279944) (lf 1958119) (lf 1958119))) (node (node (lf 2080563219) (lf 3309943) (lf 7969885233938512265236) (lf 2080563219)) (node (lf 103915996881045) (lf 783712100156669968) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 1008901980485697582) (lf 14295916691) (lf 14295916691)) (node (lf 110620845065368920025317422) (lf 1130512368188047382) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12819095695) (lf 918841536836894748) (lf 8707836077074692112432) (lf 12819095695)) (node (lf 1564851) (lf 112155421147152) (lf 1564851) (lf 1564851)) (node (lf 5973385289) (lf 9298167919530025418806) (lf 5973385289) (lf 5973385289)) (node (lf 13798700558169410289718) (lf 1062950677531951160) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 9597689991) (lf 3244303) (lf 8781478916191355863048) (lf 9597689991)) (node (lf 59926672416811) (lf 963869287243235380) (lf 59926672416811) (lf 59926672416811)) (node (lf 97926681079912863791333380) (lf 8855220868584682405918) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 117661971955796) (lf 843877) (lf 843877))) (node (node (lf 783713206178758790) (lf 3162439) (lf 8707601871202370748430) (lf 783713206178758790)) (node (lf 62126769446957) (lf 116561319460942) (lf 62126769446957) (lf 62126769446957)) (node (lf 130305886871749) (lf 112161729380396) (lf 130305886871749) (lf 130305886871749)) (node (lf 131956832239816) (lf 1130504670935449612) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 963857191810515078) (lf 3473791) (lf 8707691947592964833302) (lf 963857191810515078)) (node (lf 30239992635415) (lf 1080950779503951888) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510599237781) (lf 139649654702126) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856946225) (lf 891802896575283236) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 352291) (lf 1144021518205829148) (lf 7969885260326791331908) (lf 352291)) (node (lf 4094074925) (lf 1080987063388209168) (lf 4094074925) (lf 4094074925)) (node (lf 778323) (lf 8265105220901695832128) (lf 778323) (lf 778323)) (node (lf 1024123) (lf 972886381565771846) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1597573) (lf 17114783983) (lf 1130538762238869612) (lf 1597573)) (node (lf 10846928735012479320070) (lf 1134993975838007326) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362592287) (lf 8264952078723155656732) (lf 4362592287) (lf 4362592287)) (node (lf 6510321749) (lf 9371909869724328706120) (lf 6510321749) (lf 6510321749))) (node (node (lf 80396297311661228071944203) (lf 3260709) (lf 8707529812508821061644) (lf 80396297311661228071944203)) (node (lf 103915460010125) (lf 1144014371850010678) (lf 103915460010125) (lf 103915460010125)) (node (lf 98531217821732469624815622) (lf 1080950779504345118) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 9298240000213807661152) (lf 1925283) (lf 1925283))) (node (node (lf 10134659219) (lf 3391835) (lf 9076689875064563744782) (lf 10134659219)) (node (lf 12282405043) (lf 1144030862041055299) (lf 12282405043) (lf 12282405043)) (node (lf 6510207053) (lf 131952938975276) (lf 6510207053) (lf 6510207053)) (node (lf 132507057873101) (lf 891797947900542990) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1269787) (lf 109964249595920) (lf 9076590807967389319204) (lf 1269787)) (node (lf 135801968320663) (lf 963865983540641808) (lf 135801968320663) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 116560312827956) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880275) (lf 1071947981182058534) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1409392645) (lf 139654890127552) (lf 6789068426640514777096) (lf 1409392645)) (node (lf 11208532105) (lf 1008900885470511148) (lf 11208532105) (lf 11208532105)) (node (lf 17114325167) (lf 10469621788) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 8855446073854818779212) (lf 16980353229) (lf 16980353229))) (node (node (lf 81000834017446539126980612) (lf 3244337) (lf 8707655913298387664908) (lf 81000834017446539126980612)) (node (lf 61026049777679) (lf 1144019869408149568) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166964745) (lf 7379481350381815316524) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676933) (lf 747682759421771784) (lf 15906676933) (lf 15906676933))) (node (node (lf 117110136283283) (lf 3309933) (lf 8707655917696434176020) (lf 117110136283283)) (node (lf 93091568025198314593337364) (lf 16107044931) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510157841) (lf 8265006131814288850990) (lf 6510157841) (lf 6510157841)) (node (lf 9298240007368016167084) (lf 1071941933398343700) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12684861581) (lf 138549404860432) (lf 8781623047872106397734) (lf 12684861581)) (node (lf 105565532897460) (lf 954863182198259728) (lf 105565532897460) (lf 105565532897460)) (node (lf 8191327264458147414166) (lf 7896125297933001785398) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513980628) (lf 1130533260654116912) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 7231862348606289805445) (lf 3178761) (lf 7969741112153366380552) (lf 7231862348606289805445)) (node (lf 828759099600830600) (lf 1080959579020197934) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1581233) (lf 139648446742556) (lf 1581233) (lf 1581233)) (node (lf 15101321375) (lf 14362001486) (lf 15101321375) (lf 15101321375))) (node (node (lf 25840603766799) (lf 3350935) (lf 6051207674188580175886) (lf 25840603766799)) (node (lf 8781442908838841073806) (lf 963882476215304259) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1663051) (lf 7896026213243641315372) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 1098963530357309448) (lf 16577847527) (lf 16577847527))) (node (node (lf 5838921751) (lf 3219847) (lf 9076897043945958047764) (lf 5838921751)) (node (lf 9002857885867424759956) (lf 900805692213133328) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8929188018558074372242) (lf 1144009971320078382) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192058031) (lf 1071941933532561430) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12953313437) (lf 954852741669879836) (lf 9003074054247129382960) (lf 12953313437)) (node (lf 1466539) (lf 1135019264605519888) (lf 1466539) (lf 1466539)) (node (lf 119311441764553) (lf 139650191573046) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310421687) (lf 1130537659237564472) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 10134610055) (lf 3408153) (lf 9076680864566774104072) (lf 10134610055)) (node (lf 26941055082509) (lf 1135006073083625524) (lf 26941055082509) (lf 26941055082509)) (node (lf 125907840344261) (lf 7084369466302363254814) (lf 125907840344261) (lf 125907840344261)) (node (lf 876647) (lf 123159530176596) (lf 876647) (lf 876647))) (node (node (lf 95668115988614) (lf 3293511) (lf 6494001589552452780046) (lf 95668115988614)) (node (lf 11216124826914795126800) (lf 123158389325902) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121509793800333) (lf 963864884029276204) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726091) (lf 972862741059141644) (lf 15906726091) (lf 15906726091))) (node (node (lf 7896026205551422750854) (lf 89620666875920) (lf 7969885235038023893014) (lf 7896026205551422750854)) (node (lf 65424633159703) (lf 783720896249823248) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 100067638165556) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175194349) (lf 1062939682415673380) (lf 16175194349) (lf 16175194349))) (node (node (lf 1400995) (lf 819744752982736926) (lf 8781623064364780814404) (lf 1400995)) (node (lf 8389107757) (lf 1135039055815114768) (lf 8389107757) (lf 8389107757)) (node (lf 1827037) (lf 123158187999296) (lf 1827037) (lf 1827037)) (node (lf 2056435) (lf 1071965573368102982) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1597575) (lf 9408965512754617893054) (lf 6051162634893771505672) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 810742501865848876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8523341879) (lf 7896026204447548293148) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 138551887888456) (lf 8389369941) (lf 8389369941))) (node (node (lf 11476787339) (lf 3211559) (lf 8707538819708075819020) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 105558351306816) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 127008023044231) (lf 8265105202209998159902) (lf 127008023044231) (lf 127008023044231)) (node (lf 1876069) (lf 9372081019704308629600) (lf 1876069) (lf 1876069))) (node (node (lf 14161207443) (lf 3440993) (lf 9076861011850404134926) (lf 14161207443)) (node (lf 16308953267) (lf 14362894422) (lf 16308953267) (lf 16308953267)) (node (lf 7583948873) (lf 9372080991117006307372) (lf 7583948873) (lf 7583948873)) (node (lf 130307900154029) (lf 1130485979774369812) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1302683) (lf 112163272884240) (lf 7305793448880598712356) (lf 1302683)) (node (lf 9076626847213796245654) (lf 1135002771930857488) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 123157382692916) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 1130538757541249062) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630683653) (lf 138554573062336) (lf 8707529810309797806088) (lf 4630683653)) (node (lf 1450151) (lf 11543273516) (lf 1450151) (lf 1450151)) (node (lf 35738356228145) (lf 116558702215196) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510338135) (lf 131955086458956) (lf 6510338135) (lf 6510338135))) (node (node (lf 112711552835723) (lf 3375413) (lf 7969822179145682452492) (lf 112711552835723)) (node (lf 91277957943850287122169870) (lf 109964249645128) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5973286921) (lf 8264925065921484406828) (lf 5973286921) (lf 5973286921)) (node (lf 15369543845) (lf 828747552714588168) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136283269) (lf 3285391) (lf 7969822183543728963604) (lf 117110136283269)) (node (lf 134702591025331) (lf 1144046257687216240) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396716463577138528272) (lf 900815588220796974) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 69826572574823) (lf 747682760361295894) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1302559) (lf 734173611149213724) (lf 8707691961886615994416) (lf 1302559)) (node (lf 516147) (lf 1008911876090232848) (lf 516147) (lf 516147)) (node (lf 9076798001593970114710) (lf 12214452278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041811574325428) (lf 1107982275759226928) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 2617319431) (lf 3326217) (lf 7305703361494888349704) (lf 2617319431)) (node (lf 11611234443) (lf 1135002774548742190) (lf 11611234443) (lf 11611234443)) (node (lf 680003) (lf 7895981169550786134046) (lf 680003) (lf 680003)) (node (lf 1144037465621446814) (lf 1135030259721961550) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 43433863667727) (lf 3473729) (lf 7969669057857863204878) (lf 43433863667727)) (node (lf 1450033) (lf 13691543628) (lf 1450033) (lf 1450033)) (node (lf 13758980235) (lf 9371810775139363586092) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 698139315498287116) (lf 16577781927) (lf 16577781927))) (node (node (lf 100615985488019) (lf 3441021) (lf 7969732112650693017622) (lf 100615985488019)) (node (lf 1499191) (lf 10469212176) (lf 1499191) (lf 1499191)) (node (lf 64327403610133) (lf 9371909855430677545006) (lf 64327403610133) (lf 64327403610133)) (node (lf 1144046262788374758) (lf 747687708499165220) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12886196380) (lf 1080949679992627228) (lf 9076680890955053170744) (lf 12886196380)) (node (lf 2056363) (lf 638992) (lf 2056363) (lf 2056363)) (node (lf 123159866687700) (lf 8265060184905422045248) (lf 123159866687700) (lf 123159866687700)) (node (lf 140204310192311) (lf 972885282054144068) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13355901063) (lf 3440925) (lf 8707836055084459556872) (lf 13355901063)) (node (lf 59926403915789) (lf 900819991971561526) (lf 59926403915789) (lf 59926403915789)) (node (lf 125908377247941) (lf 8265006123018195828766) (lf 125908377247941) (lf 125908377247941)) (node (lf 106994141370981130044981282) (lf 9298239993616737894484) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1140973581) (lf 3178833) (lf 7305703364793423233038) (lf 1140973581)) (node (lf 106114751783085) (lf 1335374) (lf 106114751783085) (lf 106114751783085)) (node (lf 990904631520952460) (lf 1135001672419491884) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15772246187) (lf 1098963530625744908) (lf 15772246187) (lf 15772246187))) (node (node (lf 3825393673) (lf 86865915133968) (lf 9076897045045469675542) (lf 3825393673)) (node (lf 93696104703966975552176150) (lf 94563234840592) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406084) (lf 8265006135112823734324) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175194289) (lf 1130537657895387172) (lf 16175194289) (lf 16175194289))) (node (node (lf 10773348923200854310916) (lf 918823944785068062) (lf 8707836089169320017990) (lf 10773348923200854310916)) (node (lf 12953559197) (lf 1144052852273938448) (lf 12953559197) (lf 12953559197)) (node (lf 1810587) (lf 138551351017536) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675347516) (lf 1130538759688732742) (lf 14020088513050675347516) (lf 14020088513050675347516)))))))
set_option maxRecDepth 524288 in
private def p39036 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x228a2d1c5a30b3e184a9cbc2b304354e5639b93938d261eda9c8c4590d4e156c23845bd97be2fd43a08bfc8b7716ec30085bca5530204954538f8a9616e29c6c7910d761a72994c6bb0ae24ca291fc461247d4e2e02581b126a54e263648595092d0e8648c885c873f0e7c1e783a0a70f1edc18d87baa70b03849c1c8a110df253443753818b4e129a9bfc013001e05b29bec00f02dd128623184a0a6f701ec252435d841204fc1acc35d078e0d620bac5a5094105c60ba801b02e11efe08b81408f771efc34287baa6f318ac28349618fde188c05793050e1e0a144b088ab928a22aa9bbc56d0c254dd604c80c8a6e71e443dc53718f221aec3dc4231886210d4118536f885e0e629b6c69b00554dae08b816ea6d3149c29d85331c4d48ee15f87f1247530ae0578c2a83ff07ac01c827f03fd4d9e08b8146a6cb04f41ab5363813203ba9b0c09901991fae3fa87f310711f9e3f3868d0fd54d7e0fa935d8dbe08c297fc42925fd4d6e079825f01320a9a46ac3c311ca23524b6c37d12da23264a988c8a6b31b5c40b87e4a6af11843428555091618d409a8582a6ab1fd41f153538132032a9a8c1a3033a032a9a7c54d0f394d3604c80f0a69707dc12f802aa65f0184997534986d608729a3c2ab0ec54d1600e869ca6871b3424ac45b09294d0622d806d092d225e44b8949927e252299fc31707c54cf61e583dd053d4cee0298142a67307d436d869ca66f1d9c42b533585622e4a449c08b11264cce4ab8858916f253445b48b392aa22ca998d31d11fd4cbe22d849511df022c477932d92aa215a973c01b25cd4cae12e82d29faf14947064f399fae0cac79c490992a62422994c461099e01242445327899a1bba992c3c311b225a4465495b882a110a426c95b109a2474331532387d61112990c3ed0ffd11be22c846e8923116c248531f91224c764aa88eea63717fc30884fea63307ac0ff47ff8fde1ffa98bc07101214c561698762a6271b3c37753118fee1e4c309530f84ba027c07740d3822e050a067c0cf0022034a981d3030cc54c36318847509fd4c2e0cd841d02a60712984c19b0842037c0e352dd882a4b72983c7af0f521a72982c3f70e1e200a981c4472603248449188e0a5ff097417f82d8a5fb192c0cd81550386052e2cc884f111505160a2801302954bee27480b4908f014c2424845801a211c42252f98df6138a254c07f09514bde4b3891a90f3254c43c44a988c616cc36e84a8a5eb10dc40f52f38d62120a978c5a5094d4bbe2b585770c254bb61cb92c4a5d7027c16480eea5d307240b792e7804203c2972c31f07c54b8e3188502a5c30c5c1cd52db83924b6c07752df80a6051a96ec3ed088d4b6e010816e9223067448852d9822e05ca40fc7f5103d4b5e23081f300aa00aa96ac54b0c254b4e26192c09273255449c52d19e3a3c6c30952cf8d7e015424348eb923223aa966c1c902da4b2e01080eea593255c44952c7839203d2962c7910fd14b0e19283b6a5831b4c95d52bf82320f8a958c05106a2051a44dc1c92561212e425889a814b068c0524913927e244a95ec0a101e1244630983cd0379221e48888868947118c25152bb88c6129295cc6d90dc20b52954c46325514ade9428f0ea56b0814015529fa53e221a959c73d05b11ff63f787fca56303c4010816ca55f1bd43af52ad88aa458a955c7f504621b6c36f881ea5531b8425252a783ea08c2952c11d02d94a8e08b816ca543097417e82d8a53f25a448d529d827604d4015529b8c62160294cc46309514a5e23186e109514a560fa86e104614a4e2a5858690d325344344935929a24d2948c7910f6d4a3e31584fea51b255c474490d92d2243247ec87d1239214642888fc91532574454491192d22562487c9231221213e427890ea51723ac48c8898a51318dc282528787fa499a942c19f034603c2941c6f50e6d4a06461895312bd49fe36b875ea4fb097416a527b8da21bba93cc25d0e62081c15052778d021f9293ac68d0d261d7a939c6810d061d7a938c85312c549be053870324cd49b636b87e4928721444a1525187ea4942935c3a307ae0b72934c1f703f20f8a933c25d054948863f887412441499626f8612a4c71fcc2058733101549063f79240a487104c9215261a48e111292fc8db10fb257443e525d8406100c14f525b866e496646d88c192ba230292bc46508ce184a92ac1250f3e160a929c7090509494631387091005493e18b924aa49b0364327922ea497097420183e2a493066431381aaa48f48cc46d52458806080c153524386260df2920c627100148fe35d848891c722443b3c95511391d963b2868b0ecd03de06c922881eb03d400c80f690ab215447149278fe2193440a48439086249c33f523ba476205291ec2bf247725bc457c945115d48e621b8429106d22b64b488aca46f045c01552358a96160a919c95d12b548c603780f0a4531fc4914522f83360bcc20b8447038e48b646c922b92d2221a914c64f03361d042128815038e489e4b8888f9246223a4b3c96912cd489605382a4a447100c15052218832193440a921f888e48764b3896911b121c620a83eb03320b8422380ab11c206b4429c8531105112e43e895d10e1112622583b90891486e26e84fca42f485c71f85171cc548661d584130891485e291852f1c55485638083dd0c25) (ReplayFast.packedGroup 6 0x461489690a703da0ac4032803701260394436886f1142085c10d835f0cf605cc0888844a253513489590cf2252494ea2886cd05624682928d275284543c6286850b21e1490e07293830435468647c88a50435467e8cf91a3095a46828cfc4b90966467a4a0c6f312811b8637084a6a42b01b49d34969a4ae4dda4b0c04b2885257636293a28fa701ac3e9495780da4fca4aac3f712c1254e0099356929b01dc966494780ee4b6a44dc077113525160fa92aa927f1fe490a492d87ee494a495c76f281d248e02f93a88ceb01a433a492188c24e3248cc06d27bd245e22d9388922b01b49fd49058fde4c12481c6b1264d06ae0cc81aa8383066c0e041c78336071a402c7ef100907f60f581fc840307ac10041ad833206b20d7c199035d069e0cc81a6835306640d4446b88b211aa236c45908d911ce22c847291f70e9c92141c5833607120e1c19b0385087e0f6821e842f07b410b449788b6125a10dc1ed043508660f6821890231fc440848138fe2204a407c7f1101d23de17e927891cb1fbc92848018fde2002249c45b0925126622d849890071fbc40148158fe22052442c8e51109235e491892090bf235c42f484992322122469c91911ed21064a2884090e72514439478f92a61e3a461c953118523364ae88cc90c7257443145f592d217d2462c9691189152649f854890c324fc43044db929a136a468c94d12050c564ab831490cf255c433400d92aa00323c7c9470f1d19fe496867e919f24ac33f45f5922a17d2466c9170be91526482854889b723ec26d43c391a60f0a45ec8cf078522ee46883c290c723341e1431591760c52430c8bd0629025e43080969083218c04b400d90820032424c84900194e5640386b52729514e3498736a8a31b34036850d0929513e36c84a0a7ff019c9ff53ad80da4eb29e7c4b7279d4dee231937a846307d4118534f8fee4d3a0ffc6a503fd4d0e0369342a5f3119497c53098c9e4c22423c461108d4bce23092f2a5d701e497541238342048a3cec7f70f3909a60fb826889c7119427141bd833a06f2109c1f30425121623084848917118424547018ff21c02253c463094d0c8e0fc83228aaf119c2ab41d5833e0752405c7f3101549061fc9240890f1184243448388c2120aa0cc6dd28314a560409294a59f118496752638c6e498aa26c06700da438aa25c3d707a20e6aa24c22101e919c62a585b4855319c43a742a385460f241545447898a4aeaa22c0752575510e0d8814100420322a20c6d9257550fe37a8734872b0e54a1ec1cb02d94f6635b93d8a49f10bc927488391060f0c49188d2a8770c940a348a591ae2292a1cc8170fcd50de21a81e4a86b011498b543389be140aa18c45503c950be0378090a85b004407954238dae508a974c07125d105d636e8174a8572474483c95d120d50a692f8440a83b116ca0e5377a622184c08f85568af315e49bb542783da0adc10d447188b211c210ec1ed0439509620383e2a74707b49ff82b72745508e40b87e2a6bb03ec045439780fa07d41cb935ca6671ad4999542180a600aaa0fc1b1028150762c78496a72f07b49cb541b80f64a629ebc6f5102e1d7a996c6f70c2521ae996886aa52f020494b45b18b624f5a42ec85d05ee246445c492f914a19fc46b892ea70301fc9c045698ad2184a252c6d308c61292a0cc46300fe16cc25354178c62160a252c4ab0949505621e81dea8271dec377493392ae24caa08c95510d524f64a6893ca81f09f435184ed27cd503644e82f6a81712ac04848b383da22ca4a0c74f114a235c4a053ab8d624eaaa04c26305a5501e0e4816ea75715cc9d548cb92d2232c1e153c38da64f0aa02c40306b54ea60f693a8a8071e443f153f38b1e4fcaa00c6ad0dea1ddc39c53ff8d8a144424a53fd8d261d8a9f9c45b0d9a4fcc9fdc36927594fe60228090a7ef118c36984cb094916262ba85e48b0b16142fc8588a73f01b49cf53f587fa0a7a244c46109114fce9cc8496a7e312549f7c0e510de23ca9f6c6830ec54fae30486030b6922ce10d82f9113b22cc44e53e98086024233ac6750cde0da410e53d988c2013c9ec433d868e0cf41f1539fa73e4e649a4c1ed26914f9e3798712a7cb06c40ef53818da6118c2639380a7c7072407853e18d1e1a4401553df88b60ddc9c493ad27334e6447b53dd83924d329edc4630d5a013c26193d989f2121a27bc4f709e2184a9e1c6b127854f5e2d58612a7ab0aac07952f188c61b4426392f0a7a706c402580caa7a308843f353cf80c24e7a1c9c38f07260f8a9e6c8070e6d253e3bb93c09253255c494867e8fa71b2422d93890b2a23dc3e98919129d252e4aa894aa797026407953c988ae07929e3c1ed00be4d263659348a78b201c3dd53c389861bba9e0c6f50ec54efe3bb93bd8d9e1d8a9ddc58b27730d7c0b953b784d61ce29d5c46127554ed63bb8762a7274e4c39a53338f22201c3db48e990fa22223e8c26507c51f3699988e88cf31f4433c87cca76700d49c853b183da1b2c1bb821ca75f1b4c23184c709494eae02993aaa75b07b4366821ca757133424453a98562086a9d3c45b03da1b3410e849706be162c3f453a5855603e29d1c8f72732086a9d0c1b10096034a9cfc45b0d92163424b42938362003c00d857302850a26149828907c54e7633685e2a7374a3447853999232)) (q (ReplayFast.packedGroup 6 0x51e44ae53838132227c844817f030a45f48aa81c9009606c49c154a7830a4552a52c1c922f9528e0e480772699528615591a0a93f01ec960549da92a4552a4dc6c700be040ca4cc2b70116525e99b821aa92b227c8448179030e45f49c0920ca927227c8448241270247b4a48c18b2419523644f8179211152162618486a8f3227c25a9088a8eb054c5da546fa85a024244fc89f28f14a2e8be817b22a945662569252913f4a2c12191b909a6227c3669474913f456444f53d5807209dc98c5159a51609348d486a90d56521244fc24323724f548be948b113e4b248ac824d23514566945915923fa4ca49d5921322aa0cbca46515984a647649458041007e080498c9155064a0cb413b9213219a15d48ac53d584a6476412191b925164e04903806d27aa447c9d4889f259252448fe824d235200fc02091550402011408b8325065a51ba01fc03f06560802a48d28b26524eac9099155049a0cbc8d4948d807a08029ead28b2702481c2698243237201b4038825323b20244008802d008e010c8d490cd04ee4c649ea8890a91701a41b4821ca90b47f49949212a8f7100c93353bb80821aaca47832b277323b44258200a517483412991d9290a481c12691a9277200b40248045008647f48aa90cd095e157413b928aa77351ec038940b241a51eca429207049a46a403893b90d56522a9dcd1a9277252349dd91fd022e01048aa948f11da212c100832b28f14ee68d483252771523e2ae8470a77301c412991d90122090c26891b923fa01b436692530082447c10093b911214eee038948f113e23c412191b900da1b349d693bb092d523e038928d291e522ea4591fca91f010423885590aba051c8aa548d80e2522e2688090a7734c749dc858b092d522612091eca90b51ec038920d04a64764a42802d0092011c022804323fa46a48aa90cd0aba09dc960948789564a2aa42d47b09964c5aa41c1b103c1520620482a0a8ff01bc9f4547d8b1e12cc24b54138d9e504a945c6ab26324a2c238547ba41a45f40c1947984aa47b2a3bc3d105494fde03a93f6a8eb481ca39c075258151c69d591fca8df484c2ba8146a87700840a353cba3b2231e16393ca8a0f010423882010ab250ea194c85910ae4b243b382012632086c10e83ef0652096c20d8863118e0df2280c5010bf6141aa36c81724a14ee63b39469275a00849dc546b8d9a01b4159850b234143ae01f90eaa8d31b3403693d58ece4f5410d541d85a21b6c953456f8aaa1e6409145698ade15a2a04c559064a05129f7c06b28394bb636f92ec806f090c01b428f851e1be487a52db8cc6233448e519980ce4ffc15a93eea30b0c5c1a9515d8b922fb2896c31f269d03a6132869c81cf03a400280e6a2530ad45c950f5813609a2879d15b03064622877c66103c943b62e48e8ca1d7157423650e988660f8a871c66103c1435e038936a97b7163c5ed50cf8db24a62235c34d0afd00de01b84ab011e023426984cb04a61bb426886e704aa11ac8719181230a04142868bde88d744a487390ed21d65134235818321ad11ae876939f21ea1b3487490e5219e0d7c10e9389113e228c878928d11a6125c8778bf50a36171c23586a721e543be3b993d721dd433e8768173022e433a894d129020a0ac492989b513622e748cc91a3225a060c8ae811726d605cc0158431281144a68c6918f2312143496d938922b60d7c0b98117031244a2a33c6290b01494e0329252a8c718a4309545d88aa079a96dc50d28b945660d88144a1e74c1487945dd8c5613f201bc243006d018e09b8122806f018c01b915927be43ac87186cd21ae01a412a90e7122a228c46984970b1e17728acc063006e094c8ac51838d4e11c28acc25528c614348ac94672306060c96d546780ce4b34a2e9188a8c709549ef915d23324e74a315459843a4e6424b52dba73a4b6a9c1c1df061203228cfc3c50745466e02491878d62121a031d39d00c5457e158924280c7090c03190ed27be12cc875406384aa00dc8cf825328b204148af80632336518c259850d230e1b3448a93831146519646981550931518e0c191a2a33f467ca30c04928bf01d4048515980ce4564966915aa8bb0da49c4545b8632048aa2cd18f09664632a2bcd4d02ba34aaa2ac6d12805510e18e8122a847160430484fea81f163c705519fa7be467a9fdc2ef24414fce2be923ea7bf01d425153a78cba07528cdd1990966466a8afd15f09664572993c4df014949ae7b78f710c254586217926aa1170da41b591608bbb4e74876423d89d211ba01bc071262e004c0b9835f02de06fc9d384a3008a010c024802d04a6090c12a8037047a1434894908b21d2438c87390e5021613a49d6889f03124a34876846d0ab204ac2ee81d916ad08f687590a7231a46140829326806f090c129931700e2004c0b9835f274e128c0228043006e4e2411e90e2806f43ac85380ff006d4e9e03884a3262e01249ce919ea64f024c03282b1264d428608280ff214508f65e4810501fe428c11e90a08ccb199430953a3813a13c497c538da45607129c1c0650562086c9c180e8a7134d0c9bbd39927594d5e35686eea64f03849c18216a60b1e44a1150cf8312433a896d1a3031244b296dd44d21da463c8c392cd8d9a0ac48d0d1a126854aae35b8486a4f31e7434e4111890e161a01bd18d21d6) (q (ReplayFast.packedGroup 6 0x4bee97d91eca307227c844808b2306041c866544182320c8aa0ed2130ae247f2a04c0792839501e0e492cb80ee4b2c0bb53dd80ee501a9e5c1572759141e44f908901161d4c1a5889f2112091411991ed237205fc0c2917d22aa01dc2835183869601ec8c1917d26bb4f741a55183913e422402e918301154bee1a5807b000e1b6494c889f2112062c0bf920d0b4e45f2945c2bf115e22ea8c1c34b00f6001c44f9089021204349e590cca23f149c29994b490cb01eca2045418ac2460a283c1170d9a227c844805f06960724a0392a3087f162c1af945886974a2c8dc889f2112447c02d843f069647f401a85410116215c3b3886527524764128850690cb141c21f889f2112447c02d834b23fa00d42a0808b10b24b2494688650cde11c42ac824b23520804192814504a247649ea81b1219919d69ae91ec8a0f47b4283843f113e422488f805b069647f401a8541011621644338865034a06c4866809325f5141e21f889f2112447c02d834b23fa00d42a0808b10b24b2494688650a0e01448d486ab08e250241004507887e227c844911f00b60d2c8fe80350a82022c42c92c9251a219433a817f22fa045c06985070ab246a423883510d4e484a33ac43f113e422488f805b069647f401a85410116215c3b38859251a219494591b9028a1efc2ac917d0cea11c22a0c541223d10fe44f9089069610faa38c15910890d2e432834b275648322a0c89f020642221a5c865223e227c84481030a825254a3890cd10ca014c44f9089223e016c0458181031600cc8be91ed069646a2a4ac857263a219494591b9223e227c844854128a2481c2619494a7fb1a349fe5471a23e227c84480fb005e219494591b927564834a5d92070d9a12dca3854bb90ca130c9d5920d113e4224a4ad2c100fe06048be4865913e42248aa949510c952de01884bd291d5256a4a9154a96b11bc9cdd39b2685168635f85a0a92b227c8448031251646e488f805b292a481c366825123b204049d488a30742522625a808aa517522444f9089296e227c844823f23b208e48d48033223e016c080928b10b24b2404a9213031606149069155275615d48fe93a10d564f5486654a5a3fa141e3558506a93b0f8ca48c795064551c6286932ea7e71afc02a848aa5f3027497c53b991b611129cbc8b705ed4e0e37e8268a6bb45f444f817f2111484634986830f79457e017805b26b921960c291ec8b430154244459b8b42166c3094753821a47623a8c04b03624e843df8559064a4ee4238473fa69a227c8448179294919de0c591ec869706c408b834b0281001e44f90892706476408680068ce71aac237931909ca09ac9b04007913e42240039207096a4844003920727064764339946b237119ce9088007240e1b1444f9089047246a401994b48463014c9f94007913e4224003805d00be45f4a4991b8800f5274003807b113e42242a08231006a4b4c8fe4541913e422425f84bb28e24832118d38323b24844003807b08c6227c844808b10b2215c42d928d0ece22dc1b191b903ea15048668099009608c4015811722f9150696084c323fa52fc11c91a8862b1ac4a424231829a48449c191d906c646e40fa800700f61b4c231809900960c54953802b063a09041ce823101f10d8e3639396862b012c9c191d92422001c3b882ab05ee09ac072c1b126e9001e9c191d92422227c844911f000e47b418a876701ca09048dc4315800e47b4143889f21124e0c8ec810100b6484442b88651122022c18a90cd01260d8c8aa9495240e1b14288824122be46e21b1c315219a12ac44f908906c610fe25d91fc86c70a1c35880530496121c8d484e504ee02da18ac287113e4224a3c9207292a455412591a9062a47f49d584bf24190c56a3c9207292a4554355820126320c941358960850f227c8448033049646a2003c89f2112001c01a803123fa4554073d3ab2921001e44f9089270647640809211056a016c945885910ae4b243b3931d127203948dc86d501ce481ca628541000e19dc3b582392352002404a921281cf51e49ff40e58d8e248a04ac32d2975002635786ee800f4e0c8ec9211202a404415a889f21120404a61805b2516216442b893910b622dca62941101ce03940048007012a0a1c2a087670e7e4ea495491b8850f4b2417b82f90cee0fa421f8651102625ac4b888a910c6223c1438327038a08041b186730629150644f908900b64e0c8ec81012516215c90882b5298a216c46888b7127212ac3b8854105f2198421e8677101a1bb441e46778ea219dc3a954c58a1e4842a61c89f21124e0c8ec810124220ad402d802f01264a2c42b94110a1e0392945c89f21124a2c04554b782fe45f29c1c25123da52dc9c154c180fe4b02a5bc89f21124a2ea3c9207097612fc8fe920d27564e0494554ad89ca52ae355846ea9331b1c01780fb29314e0e908823f23721b1c12391a9113e42249c190cd005e52aca4d94b7295952ee3548200a95712ac44f90892706433401794ab242204240458859251a52fca5d91fca97f1aac11e54bda58e45f2a5dc4c3240e52e636294b7805e0424a5ac50b265d52ce26e8700a9630c5c1ce54af913e061484454ada40e527c88f54ab913e422402f823f237152a603b9468a707484444f908904a208fc8f691b900be05fc0c5938322fa483488f9381240e) (ReplayFast.packedGroup 6 0xe6a4afd28112bd50962128651102950768df880723811d4e0928752835f0fd40d787a5110a259497d54078c46200a9efc7970aad0e1e1c3807d25454f563cc9440a567035495953a3857e22c644788b0a723088416a535d8d7a1ae4405534384b60b9414252fb8e1e188c40249058c462412961c61f10014a2e32a881ea50324242b25237845a4dba909c7250e321a72906c419102522ce32688b2a40f0fcc3d28800864f0c9c2cc51fd8c9e109445951fb84060d4a8f6c6d50ddd47663a18814a373080c12b51a9862e0d5a8c1c6030a0545f69238800a2ab1adc24450cd8f8205341cf5089844e0e6280bd2471005405630485028a0f0fcc2838800a0232324445490f8d76121a485c9671029231e2a781229177221448548b38e82205244fc3f90c4e1c0c4014877900e0a82420c20306a91e3e2a585b68ea71e7c1ab473f824a0d6233ac0790055187621288130bc3489c0e345938e9a20522bbc7cb1d19142609481aa8a0f4a0419b44d987ae0a821bac3d105410d9e70d85cf1cf90d2e21482d886531f2c40941af87de1874058812f035d0ab6156818c864f243c4b842af89c6184a156c87d10ed0a1e2ba87ba84eb05343e0839c84e3088416941d399f638a40588c34837701fc251415b8d564f520a4c4cb27bd039e35786b123f5025e0258149033a06ec3094007800e0d2c04b8865240e039c36691b9047e09048ec81d30ce9039e284850701ce0a1c003834b012e2194903945901aa227c8449011202a09c48be82af23b2522c33a82412372523c0f5845b10b2215c9648767263a4c649d68495092e09d4136837506de056c45d884509b22102138c50901ce0a1c003834b012e2194903945901aa1cf4808901500ee0ca442c885725921d9c98c820103a60fbc8ec823f04a2231c8dc91ed219a4eb410d832704e20d9c94541d3800e0d2c04b8865240e0ca442b876723062164964928d055a455408b80770a12141c073828728b2227c84490172026522c8668099009603e40e994a500961ac49d185768a130ab48aa80e7012e1aac35491fd0462484a194c507050e516444f908901161d4c157c34b0b26001a156c0e7050e0d2ca2c889f2112141ca5791ed04a24764a46917d00ee0ab4a45873f21990ab61568097000e1b3c34f86ee855b1e3c003834b012e219490394af23da09048dc86cd04a2476428380e703d60a1c22d945901aa227c8449011202a1dac086808b265e22cc42c885710b6142415682af0ece22dc9d682fb04ee09d4194811306de211442088ba865346a490680070696025c4329207295e47b412091b90d9a141ca2c8287113e422412891d9021a022c42b931d092e162c0739011202a0ca435586a9283a17828d4c34b295e47b412891d901ce1e3c44f9089000e04343b5850728b20a1c045885b116e0bec13b90cd0132215c98e82412372025c43292070d9a4fbca54917c8f1f001c1a5809710ca481ca5791ed048246e4366825123b2141c073828728b2227c844843d021a022c42c885725921d9c9d6821b06be0b8496181fc8a0f001c1a5809710ca51e490340e7a352092c8f6889f2112529c003834b012e2194903823923721b3412591ed050e516444f908901ce47f425885072722215a073c24b23da227c0739088850f001c1a5809710ca481c44f9089005a00cc01a8031005e0a1c8d491fd22aa43348f681f3047211849d5809928f246e4906895722fa19de03b92368aef15e42444097812e133490684ab28b20d2c44f90890aee19dc0458181021245f4866807726b919de04b84cd241a227c84482870ced15de04b84c3240e0d2c44f908910ae1d9c2bb8033006200bc14391a922aa43348f68239013246e448a917d00ee045c96b4577812e130c90388570ece460c98e84cd241a12aca2c834b0aee47b412091b90d9a4eb4a3e878ea30751641a5800705560b448dc87a38d9a086a2bbc0972306215c98e87670986481c37684ab28b2001c367834b0ec61d9434986fb0dfa15dc8d482390f4646e22bbc89f012e0e9442c92c90dd60d2c0039017202607ec04a82572426502421992fb0aee15ac40d8612a5f71ef43db83172849460e42b931d0ece025c2619207095651641a58007047e0b1c12891b923da1e8e3668915275a1e3e24b92fb22f9025e003834b012e47642c9c2c704a247b41a5889f211205fca5e4097913e42248fe803508b21bb42559459000e1b3c1a580d5202240548c19207280e01e403b91b922fa07b4366949310b2215c94692c90ece4c7448a93ad04364d0c24b91ed02b60dbc15582ad0b26092c42287632352136437886ab125252fc23882010f461e3c04b5407a3fa460c903889f211200d425594590696501c8d486ab2916433404c949310ae0d2ca348006a92712aca2c889f2112523e086808aa9174f540838892a8d351a407982d12371501e8fe9183240e227c8448035095651641a582390496141c8dc91ed10ae1b349c8c767263a522c10d821d092e45f415592fb86be162ca035183913e422401a84ab28b2001c367834b08c601ec26391832532216494692c9272246a412592faa723227c8448035241a12ac9c892130dda1bac1a580070d5652fc100948f08e2433419291550ab202643de804b0d361e4c93a802b0cb2045c2dc5459913e422402e805f00c245f48dc9493240d)))) (q (q (ReplayFast.packedGroup 6 0x2de04980fd016d03761e583dd054a261406e82fb04fa18442ff850309d6042c5be42fb8c2217fc7558049008e1414516950319dd037606e893714423bd436c89850c2206842ff81a30a061dcc17d92d700a23bc4a818edf25764a6426383511dee15743bd8e2e85f724dc0868773130a00b40ce819f145a3b8c352893d112a22dca0a82fa944324dc4c292851dba12d4016810100c2022c42c885725921d9c51082391dce1b349d44a219dc61a9449eca2d26323b8a389cf170e263e2a49bc4eb020e09f41e583dd054a18442ff850316f9227625a84bf1fdd1f363e6808a8e270b4407c40dd87ba0f4c06e928505b10bd679781851f8d03764c283cb07ba0a9449b8a2d01ba1dbc17a8a210e263acc083893d113a3d7a49ec93705ea1c4c5108eb307960f74152898501ba1dbc51681a3033e09047b38cb510b622dca7e893c99731914a684cb5820e00b430886070bfe183465a808b00c201740c5926b1e764e047b94cb5830a062c0bf8f211ee63cec02993811ed612c47b7471394420f2c1ee82a5130a24dc06e86f3145a1dbc35281ff112a24d4275871294430bd41e583dd054a261449b80dd145a17fc30386110c1a24fc0168ee31d561a9498c88910ece2884773805f06c52886379876f1dc61a940169319112207ac00a801707960f6436a8241254e3bb45108ef108b232d442187870d3a1abc3748eff06aa0cb46674cb58d861b147818ef525e25402510ceed1dc607ac00a801707960f6402986b11dbe0d4c34e832b0f0e288465a88430d861d2c78187d719a524ae76f81791dc10bd61e583dd054a261449b80dd145a24ac77186a50ede00b40ce819f2632225445b89cf1dba0ad4a0a82f4925717fc3088985009214141e583dd054a24dc06e876f145a068c0cf8cb903fe225449a88b7125653f40778f14a9fb0ad407e82f6997301240d1819f1ed613b465c82b5127b03bc78540dd945a3dec3528efd005a18442ff81ff112a226443488eb127a012476981070a0613ac30886070bfe18340d1819f1972317405b80dd181303e4968493d9dfa00b4308819d0bfe14147f384ed181211bc23984bb1da601140958f36926f26141e583dd054a18440d0819d0bfe068c96b80510a0a24dc7f38efd1e6e13b413e8c09041204a466449378bfe18440d181a125ae14144c283cb07ba0a943b78051008e068c0d092d7005a082449e827d126e3b0c796810729fa3e1c44ec2b30d8e017c17b889d043553f60d181a125ae08d40c28fc2926f09f40ce84ed0d4624ac65c8c09199224dc15988eb08e604bc11c8f24927b1dbc37980471d5624f4a7e8ee6927b068c0cf82b30d8e017c10d88a1127a1d3c07c850f1db928b651694ff1df128b613b827d1eed287650e82b505623e5a50ec6110c0e17fc3068f0d05664b424e7c1a3033e03e24e1c0f91e1d26161e583dd054a18440d085ff0346067c4c28fb51dd2270c7b1827f139e1414230802b03ea1a444f88f812a1207fc7d688910d9a01b43b3821b055603e451780df1e1d273e7b1827f09d628724e1cee91f6a0f2c1ee82a50c2206840ce85ff034607cc96b802b0a0a3ea42768a2d139e02ac4cf4985938618440d085ff0346261413c827d1dc607cc96b802b0a0a118c77a950315a627ce28694fa930b0f2c1ee82a5130a270ca8285ff0c22141494289f29457105c2224a1d8342068c5158a2d005527ce1ee81a107a6068c0cf82d3143a27cc0158a2f13e2541c51549f3833e28c451689f32a0f037c78a84ed1db954161e583dd054a18440d085ff034611840158a2f0a0628ac28d8980938706840d18ef92a0a00ac0f98f7704ee3be41e583dd054a18442ff89c30a0628aa4e1c19d2a0e270aa84c4c32575541e0568980aa0b0f2c1ee82a5130a3e4c77c81a3033e11842318fe31fe600ec366806d2a0e3ddc13b86ab2632541444855079f26118c7f9806d0d9a11847f1803b0346067c1268ecf020e12c404588572a0b1d9c9d489c584364e9478c49858c2206842ff81a303ea00ac2308505138a3be44c282391eed26160ce8277130927162ff861108c214144e285ff0c2211842828279145a540e27584e71de154060c58ef6938b0674a80827d130b28b44e280ad1309540611c8ee2943b06840d18a1d143600aaa7fc2791dc553f602380511d563b7c0c282351dd953ee9428edca9f305540e154f78446089494c54f5816206b2391c7170e461a72a79c6b70d6a15fa464c8c911b953c63fc86fb0c2553be0fb81f505a553b630d8508a9d705840b3802aa9d31c9c31b854b0bae11d4371857f24364c1aa73c5bb0b7e152c2f243518a96175c2c042db86a20b6aa72c26305b1538e230846509f953863d587b10d3948ee12d80db2475537e34686810f79537626a86d3253148ee17184230e9a48eaa6dc61b2999536630d94cd11fa198aa6bc1bd04621402a6ac0c30379534e30486030b7153460e3929fa53e198aa67c305299153361fa80ab0359532e21584391079532611082d6a98f089c1cf54c58a8e171c2b254c3a5f2184aa5dc3e905c252eaa5ec07b0b7d0b6e35e821285af0b6c1e882d6a977096c14254b5a94e095aa57c221073d52a6a2582d4a94f1acc10954a58e9a0afaa4ac2d904760b72a49c8a7115a0ae2a46c1fb050151e62a98122a8d30c441f15459915a229a940d4190dc2) (q (ReplayFast.packedGroup 6 0xa7c7b9827719d932de27480571c7e1dc40c58fd0926f18442ff92d309fe001c02b8eab1da63b0c3b884e90f0238fa495cfc303163f7a252c4a508c618440d085ff034624ac49b92d709fe3fba49bc00712561ddc37a86ad0c220f741e585ff053e3cec49b492b92563adc755805707ba06841e583d303460b5476982b30ee234f496b84c3053e3acc13b8cb69a7b3aac30885ff09fe3b0c2748d3d0dda3522495c057021a001c35684630c220f740d083cb0bfe068c7b38ee700be24ac77b84ff19a6022c42b876706c63e3c77e4ef792563d9c773805f00ae04340d081a325ae46646648efd01164cdc1b1492b9ece12ec25f8ef11dee4eac9c0892a9ecf12947b351999e76001a875c4bb1f0d3fee25d8fe69fdf001c35683dd03420f2c0d18f8e9ecf015c08680070d5a118c30883dd03420f2c2ff81a325a613fc7b38f8f8dea1ddc39c829f03e64ad27b3c02f08c606840d1815b03e600ac0288f6700be022c42c8857251a1d9c1b18fe71e6e13a487593af20093d9e0ad81a30342118c0f9802b00a23c967928179030e3cfc9c08f8e82b700bc0ad8f8708fa3d7a0adc02f00be022c42c885725921d9c1b18f7b02b63f9a79dc77727853bfe7738f971f162e9c7864e2f88e61bba4e7c2d5139d334e01780351de1333e0ce819f03c13326019802f1dc50b6e02882da91df018447793ce997b1b3c3af4cb589ca4eda608d2851e1528862868a208de31bc40bc8f48974f024c07e851123312aee2748bd2945b1de436b93d694434a1478a4a1f80c2125a4e1d3d71db124f637a933892473ff49998ffa88d706840ce85ff0c1a050c23581408de306840cf85a702dd13b60d081a30d324db202bcee9000e18440d085ff0346015c276802b08c2118c7d48fad09fe13a42568abb0de23ec42698ebb0212267a378c4611f521a5435685ff0c1a17043c08735100e3ef42bf855b15a913b62768fb107960f740f9829f0d2e015c00386ad1dd218442ff86f109fe1e0439c46f183e63d8c1e5819d07b24eac2668f27091215c47de835b0662272450f80ab131913b677481f31ec600e41e583dd053e1a5c02b8473000e1ab434f84ab0dda1ce498d84c309a23eb475d806109da042442b808a8d3f1ab449e44ed83ea3e0403686cd0342067c3b3931d27de125c7a1858b02ee0d7c9d644738342068c9f043878de2210a02bc4ed1f5200b400386ad07ba0f2c34f8fb112461ddc37a80571d76011c022829f1ec63c9c39c86ab0aba139423988ed1096095401f8fa280af248c00386ad0dea1ddc34f84ed010a3ec47d48ee926360e1c02b49238d3e3ec42768fa91dd2248c75d8985070f042425e802d033e01447b194bf11da217c045818b0302017c7d18f43070e3e024c2c1871e4d248e34f8fb109da3ea477483dd079617fc3068047008a0a7c79385810aba090c7dc83dd033a0f4c7c082d5139e3c3c15b8cbd182202ac5ca469f89da3ea477483dd07a61a7c36786d50da63ee47c082d51f5a261475d8047008a4c6c2748922930b01b40d1819f096252644e1469f89da3ea401680071dd20f741e5869f008a014475d829f1ec626147dc8109097652e4a5f8fad11da4e0442f8f4300ba022a4e2c4ab098e52e47d649858d5a18442ff87770dea24de27f87388d3f13b400386ad0d3e1ddc37a893709a64c6c02bc057040a1ce234fcf2709da3ea47748fb9130a011c75d84bb29721a7c7d6498589da001c356805709a61bbc3c0800692473d8c79383dd07960f4c1ec81a3033e090c12a82d51f460d4c077832b1e1e03fc5d344ed800e1ab4024805309da1334491893d8f021bba49bc6ad0eee1bba491cf271d760f741e981a3033e1b0436786d50da63ee47c082d51f5a017c0bc8f4305f6162c9bf835f275a228c46984990a22270a17dc1a1033e05ba003c985000e0bec7d484ed00aa014c2668ee91f6a3d8c13f8f2707960f7415286110bfe0f6428192f309d615c47de835b0662332234fd38102f23d0a276c0491d76014c4918f2685f7001c7748fb5130a1a8c276869f04fe3d8c02380511d763c9c17d8923830e3ec217dc0471d7600b417d846f11ce1d9c0288f27008e3aec0d0819f02f206147a18fa326fe05bc11a835f0b4e3e049d68fac85f712ac25882fa912b06147d1469f8bfe18442348505000e3ba47da84ed07960f741528cee85f74b047d640dd82161a7a003c0dd07960f74152898505f63f8c0038ecf008e28b42ff86110a0a3be49428f1901fa1a7e2748b7c88fb056c44c88eb297d001e06e898505f63f8c0168ef908fa3ddc0288fe3000e12ac25892c11fe5001e7f1847d1eee3cd434f885910ae4a343b38937000e3fcc44a81a3033e1b3449189c4800f24f497880070472092c7c993491f9d24f679a8fe3200213a4875493780be225611c8f928d3f041c0c38179011640047aa806127023fca23ec10702b622641d0847d1fe60184258808a88fb056c44c88eb094a52fa17dcef9005a01540248053145a3ddc7678f35020e0bec23e8187200200b40bc8f5527023fcc030948888fb216496493190d3e1aa4807847d030e400223ec6110bfe15c4281848285f70124767810700aa3ddc0298f35005a11f423d82fb10b2215c964931d263207f43548325201e130c2668ff320024f3c3de879120250bee255808b030e018480084c11fe5) (ReplayFast.packedGroup 6 0x15a05bc6110c0e17fc3068ef504ee49aa02bc3dd00ae001c1e982d3016e037450e41fd9ebe0ac478540dd8dea4efa05bc05710ba0f4c1ee82d301ba0f2c0fe829f000a067405b86911436271c13b80b11ede292ca23931a816f015c42e810b07a60f7416980dd000a18440d085ff0346219c27f80b70d8200aa433c1a103461184024802a90bb0f4c1ee82d301ba001402b8ef51dce3b7408282b108c606840d186c1130e00aa360c6110bfe012427f8b91172614540478b8e81bb015c1ee83d3250a0b4c06e8ee71dba041407cc50d266903761e983dd250a0b4c30880f9079607f414f800500ae001c2ff885d10ce13fc360889d04ee037244ec10b1ebe513478586cd0a1a024c15893f090cf0f4c1ee82d3021606840d1804908e600ac34b8987276a287242ec1a1034612b4360804908e600ac34b93b5143a286c527827721e11b067b58f151f0e09dc28682b1197512965e38b5701622dea0e9c3dd07a6273a07cd28507960f740fe829f000e18442ff846109fe015c1e982d301f2074ca008a1c83fb001402b80070c220f740d083d30bfe068c0f992d7008e13fc239802b016e4a1416980f903a6253c50e41d3949a2944274850d1e2903e67738edd0a1a0ac452840b788c6015c77a8fdb021613a44cf403b8d9a4cba002c0b70d8200ec25281d3000a02cc27489f31de902ce5108fda800b00ec05b86c103a6146428a8057021a139425280070c220f740d083cb0c0e0f4c2ff860d0346067c23092d7053e500444e885d24d63fdc13b8c090a1e22d445c8f1710ce4b241d080f903fa022c16a800503ea02cc015812900a63cba42ec6110c0e17fc30681a3033e0184285850d1ef64b4413b80f901160aac42e489d9dc63bd2360c1a10346332496b8cd283a702dc25281d31dea12d402b810d000e4cbc36086c50d923bf478182a98eee4f5a0e9c0b700761394252800709d2074c7ed84b519da129401d84e903a60aa405b8fdb096a001c44e8777182122761e583dd053e07cc0d0819d034630d457d802b00a2083479681291b210aa627280070d5a015c1ee81a10796068c3b587710a5e3f9c37a86cf28021d7c39a829f104607cc57b92b483a702dc0178057021a00ec27284a5000e0f740d083cb033a068c96b829f28021e040e987710a563dec7fb8061265e19bca4540b78076139402b84a5000e0f740d083cb03463aac76384e91d864b5c14f8eb3280209dc76987710a161e0467d403b800e015c2528611034217fc0d180b71d56227475992d709fe3b0c01d94010d9e1ddc0f986ad0342068c15488ff15ba4ad247fc6f50ebe1cd41ec860d0a46201c9eb88230f3a2b6434e42a9a802068c0d081f315a64ad201dcec7095a00ec08581a3033e3b4c3b8850b0d8a2e9c6a48ead120223fc07c928d12720aac154846e913b0f2c1ee81fb053e02dc755805704ee001c25286ad0c2206840ce889d1d5e33a43bb86cf28024c6c02986ef261a050a674cec70342068c769850b19d228bc5189421263522761e583dd03f60a7c755805704ee042c2528ec7113a3b4c2858b7e913b0f2c1ee81fb053e3aac02b8277000e1ab430881a103461bd43bb86cf28021cdc98d84610dde4c3426684791d9600ac519855f100e3b5a05cc6ad1ded02de0038057094a1ab430881a10c0e17fc30681a3021a02dc25584b50976227477a8fdb27564b5c797926b04ee02e46048ff71def1ddc9894c098346067c3b894fd05ee4e9478b40b9805e22d443392c9017204a40fe40b780ae043425280b718123bd2771c50b1df9302603081a10346302477192d719a63bc40458859251a11bc33789f3265d302603080070d5a015c1ee83cb03f600cc14f808b10b2215c42d928d263a2344a558ef11a923bf43bb94011f1e3b9ca2894fa816f015c25280070c220f741e585ff005e02dc0fd847d053e302427f8fdb19db5004608d4b91fcd30266768057016e0f2c1ee81fb053e04345be846107960f740fd829f00ae04340d081a3181226040154c0987960f740fd829f00ae043423c8b7a816f015c25280070c220f741e586070bfe183405b829f24d60184017810d0d5a52e40458f7b10ae1ddca00931d182102de676802f00ae043400384a50c2206842ff81a325ae13fc77b82391f16017c045885910ae219c3b380b706c6302277bc0610c2217fc0d181a125ae13fc676802f00ae0434003808b2972216443380b7181308e40f981a103463024a00820515c600aa604c61107ba181c1e985ff0c1a068c0cf82d5181135263b8850b0a7d33b66768857263a1d9c42c805704ee09ac0868007094a1ab46a48ef729723d9c7bd87772802304698d8f8f1ebe51446084f8f88c21b3c0d081a303ea00ac23c86ee9ecf52e4946826b005e18440d086070bfe18340d192d709fe50047f3846f0cde4cbc286928525a13bde13b826b0c2206842ff81a31ede4b5c27f94011fee0d8c11c8f8a9a9312946a44ced80ae09dc2528ced1a93018402f8f8b04723dba676c057005e523a495cf7b04963f4223ec4bb08f91296252800707ba0f2c356892b0dea1ddc11c829f0e724f0c98d492b894a09044954937897e12ec7ef492b800e1e0449541e3833a067c0f1492b926e4b04263892b196f5404776492b926e4b0426386110bfe4b4c27f84a51256015c1ee83cb09d232dc80287710472))) (q (ReplayFast.packedGroup 6 0x85c17c82f70986080418983e9082609b460788cb0c3621ec0d644a58342068c0fa8081005511f62619412871302c43b593c2852700347bb80331f6a08f478c810300b6022c42b931d0a1a4b3499793ff09263e4c364900b0b16404c1c49438816317fc30884fd1fc608f478c800d1eee001c77c80b126a209ac0218ecf020612ec02d82918d5601044499318847b0a4494280791f2608f47da819f05260b1e16380f485273fcc366806d250a01bc76784b5033e402c28594a101e90a460038ef9047a3ed405881a3033e01ec17e80ee847b00340038ef907ba0f2c16f8113854202c6308819d0bfe068c06780c9009e13f2006c0071df218440d085ff0346013405880071df201340ce81a3001a3d542528290801b11f47f981131f26001c77c83dd07a6003478c850d047a3ed41698105266908f6026819d034608f2006c0071df201340ce81a3001a0a467da823d85220322006c06f1d9e00340898f9308fa3fcc3668059047a001c77c819f021a0a4c42b876711390a4e02c808b0062060479a82932001129623e8ff3047a044c7c9807724a63c62006c0071df201342ff8611001911f602c823d02263e4c0038ef9009a18440ce85ff034601d403d807f1d9e3c647aa810308fa3f8c27e803501a20a447da82b10116215c3b3821706d2092c7e7447d80fe01ec11e81131eaa3c647c983dd07a60f64261824704963ed41698fcf07320ac41b48d28847b093411acecf03ff12ec25f8c111fc640047aa93ab0469044e089807300fa3b3c0ff8f54846b05e479a41ff846a07fa089c0071df2068c02685ff0c220684058d2d7001b13f49a84007822602c4767800d1e32029c11e8247000d08f603b824b1169044e0068f19014e044c7c9823f00f20012089cf77047a3f8c08983dd014e0f2c153847c82271ac423080b11d9e18442ff80a70a06181c1ec860d095612d425f8113090e4bcc7f99001127e003c00a86d325e215c493c447d81623b3c02f802f0212003478c86110bfe029c281819d0116215c3b3931d094a067c26184cd1fe6400436693ad28fa125c10d835f1eaa162c15592ca847b02c4767802f021212ec23e94bf1f6a23b411f885f1f26017c04540b1801a2e9c78c400d8c2217fc05385030342068c07f800d1d9e02c4287850d20163fcc23186d900ea08f495d8fe309d2023c4cd802a847b01d40248867098a1a2424340b1801a3b3c07f86110bfe029c28183dd07960674303860d016201d40388ff31eaa08f47f18a21054e4b3c26785b717b64002058c00d1d9e03fc30885ff014e140c0588fe3047b13a45e740b1814e0f740d083cb033a068c43392d713a22b3c15380b1145d003607f86110bfe029c28183dd07960674006823d000a0a940408beb1fe508f611f800d9f26016c07f8093014e0564805811322be4cdc00641138c2217fc28184b509763fcc7f186b1290a003c00380e78efa4f0a006c09301fe016c7c9823d1eaa07b4017915f10b2215c94692c9263a0034a2882b11fe63ed4604821d0cf6211408982511e6a3f3c07382471eed039e30885ff014e140ca5f80951fc6039c029948498130da41288fce847b3e4c017805b1822457c42c8857251a4c74a288ff3047a1d9c10e835f181108f633786cb20265064261823d1fc5304625a84bf1fe64e048004c0990ae4c740d0819f28a23fcc03f816c82b30adc363850f248500360f694110ece086c10b80e10cf605640064b9185622e425f5c50d14412f1e32881c6974f01bc9424b7b8c4e0fe44014afb8a163eb257bd22d088927ce4f98add8a1e14347fb4abb8c4e200a526c50f1df928865ac8b7f01622f3a4f9c6110c0e17fc30692d10a163c5a4e1c19d12af067c0ef4903910a259440148b59eaa07fe0bf8fce81f3001407c8ead00f23adc03b8eb103fe092c75f83691d563aec4818ecf04fa0f2c1ee82a507b20f4c1cc86c116f107fe00280f91d5a01e448180591d9e3aac03d8ec71d6e1b3475981ff11221d9c45a49039d76240c4ab86cf12061dac356800501f23ab403b8eb100f23adc03d8ec70dde12ac48c89c29207001407c8ead00f63b1c03c8eb700ee3ac47558ebb0c0e0f4c1ec860d13e609dc759824b1d7e0e641b48a210eee240c76585b70b1e3712510ceb71d760f741e98ed305aa0acc3c08d3093e7001407c8ead00ee3ac403c8eb700f63b1c75d86c100b2181c30689cf1da61ddc4818ecb0b6e163c5f54903817212ac48149cf856650341b14903800a03e475680771d6201e475b807b1d8e3aac75d86c10c2217fc48c946b1db23b4c368877712063b0c27f8aba92030ddc69640f99d76001407c8ec701023adc15883d301aa0f741698eab0d820f2c48082a51d9e09f45bb49019d76001407c8ec701023adc15883d301aa0f7416986c112021ddc769850f1725240607c8ec70da63aec00280811d6e0ac41e980d507ba0b4c48084ab09864f0469e89578ee23b4a480c6ad01f23b1c36986ee81f31b04002819f01f201f47588227120124e61208ebe92031434a3a8b6c81f3035475d86c107ba0f4c75b82d301f122e62868b9290bb14446a646c190ba1b0445c810d1d5523fe25b89569173042c36048b5833e227610d82ab01e92176360800500de04140858edc8d83001477486c101fe3c3a360c06f02123aea02bc4c90b7100160028243250a) (q (ReplayFast.packedGroup 6 0xbde36286cd1f2d0bd624682f7143a1e8a01dc03b265e1b147cb42a9800e0bd47d684b505f60e247dc82a9000a28b444942a9800e0aa417d81d305ea3eb425a93d91f520036003819d0346032c06484e504d60a6c7b186ab00190e2600382fb0552074c17a8fad096a01840ce81a30d8a2beca5c932f092a3ba408188f127b20324787928d25923ea414d86731ec50bee01788b51dd10aa60e982f51f5a12d444a84cd1f5200d415486d1112611ca154c895099a3ea41ee83d3033e0bec27688b71e1e01e41c482a9000d22de01a800705ea3eb425a81030a1a4cbc36282a91f7113b644a82fb127e13347d48035000e074c17a8fad096a01841ee83d309da085c4ae808b10ae1d9c98e92151f0222dc78793ff0a1a3ee424987770ec6162c13887e892bb067c51042fb912a13347d4803505ea3eb425a8fbf0d92224c17d8fb915f6274499742fb85ea3eb40308007096a22542668fa9006a224c17d8fbf0d9224fc37a877712ba4cbc286876305a23c3a4aec19f02063c3c168936285f73efc36481a1033e3e0448c8f4305f6162c24b816d11f20d7c45293ac91273efc44981031e1e01e403b8f8112323d0a449cfbf0d920184045932f10ae143498e8f0f00ee224a49fc895099a3ea401a800705ea3eb425a80610d5a18441ee83cb0bfe00143608ee909fe007c00e808b138a13a442c88571f724a343b386f50d9e5004237869d053e1a9c12582391f7a3e8c7c0879126923efa44ac00705ea3eb425a80851f62135444a86c11dd200bca5c88ef1f7228b47df4895800e074c5d3438985aa03d217ac38909560bd403d8f0f08c6074c2528f8100be001c05c8fb9112a1b04774809302b122569ed84bb1f510e2617a807b1e1e118c0e984a51f02017c00383891f62131c05c8fb929323ba445a949a87130bd403f889485eb118c0e984a5000e06840d18005005622d49ed8fa909760bd47d88389112b06047a146f189ca24fa1c4cfb11f5207cc7b186ab000a0e247d193bb0ea23c9a1c4cfb108d6261217acf8107a60f649789381098e3efc1d18f4306ee29fa0e9c00f000a013c17a8fa90976003c002804b05ea3c9c0e982411129074e17a81d31f5a003c002802d000e3e041c48fb929362b3c78743898da6003c0028015002e1ab437a877719f5074e007800500960bd47938015002e001c3568061030a3e8c1208d291f023ee40e9895d1e1d0bd60078005009600b43788c1119762fac69e824105ea34c40c2800f000a012c0168f3715ba3c1c36283889a633f4478886c51a61352642c885725924c7424a866f0d8a4c647bd4d3d801e2b3c0024cbb98221b540078005002e001c35686f50eee32ec99c4c1198221bc40078005002a005c00386ad1a52003c002804f1f0e3e2c258802d1f2e074c3628f0d1a6304041c44c118de2003c0028015002e001c3568beb182234a637a87770d9e33ee34e8cbb99763022676c6cd234132ee9eb886898230854016800f03a6304478b946b1e35304602f81010116215c3b3931d06c651447fb4beb801e0014027877d897612d47ed46f1801e00145f593af00be1b4c026804b009e00b40078007126e1bc43be8f21021a022c148885910ae09ac946876729560d8c27294011e6d1df6027893700be01340168007291e216442b928d0ece0d8c086877d296e11bc7b9900509ca0a4413594008efb0134003866f0d56086c7bd82ab002a005c35686f50eee1a743be8c098e6a031439b46f18de23cb25f5cbeb181230441208187197533a63c09394997706147e5403f8d5600fa5a8c12d02562d42608c00f000a2fac0258c091e62062c1208f28981f003c9604c09801e4eba5f5c00f000a012c79246f1830e1bc47ef4bdb83e601340154bcf853601340644ba789f24d4256ecf2702023c1a567c19f26992886081934d1e1d274608192b68e270164389499b85360322389c1a3033e018402f805b0e2522d60ce81a3116924fe13580d0913b18440ce86070bfe18340d1926b113a3f6a45ac02d116922de03c9284916b00d40198fa91ec6227627c829b01a1224e7a189171f7d1df63be886987b21834403879c90cf05fc776485d85561df637a88170ef21d822b8c2230ec5150e11182d2899f3c2c9ff8f7a8713144499742f98d8e0d8c10d82b71e1d0bde77f8f8085271f7c1d1426d8db64f0211ed45718d108d630383dd07a60b7430685b71ea23c2479f8f4d1eae3d6c2c682b710b9085e0d081a30d2a1a5c01541ff8c0e053430685bf07a60f741698f0f1f5a3e047dc8fbf15ba0adc2ca8d4c832f1b5c3b141138956022a05ac0b510d2216a073c8e3263102c6020800da95623b44259318800f02c412980071df200341ee83cb022502c60038ef90162013c230823d1e3200347bb8ecf0066065c0ff84a51f2608d4a4d80e7201507fe7678ff3096a08f478c850d032e040c0068f7700664cbc366823f1f25065e11e8f191d9e016c081800d1eee00cc0ff808b032e216442b8fcf25924c7404a900f042e3fcc286932f27fe124c364900b0b164c148094217801a3b3c0ff80071df2065c058804f08c2129412b41978346001c77c80b1009e06741ee800d07960a8406884e51eee3ed411e8f1900b6040c01984611d52065c1e9808b10b2215c42d92c90ece22dc46882931fe60e242a184a51f260b4c9d482b10cde) (ReplayFast.packedGroup 6 0x3ac204bcebf1d66010435583e10c2206841e5860707b218341aa8ed7012a226447584710a82156404b8eae83d7090422d84d300623b6436484d300621334761800704723acc02086ab0daa07d425586ad1d7e07ac403829111da212c17a803f04d63abc2ba8ce88523010435594ab08e213942ac939283d73afc76c8eb303d60f2c1ec860d06aa3b5c3ce8789065a025453a8891070e1a720e9c0070d5a074c8f680070172074c00386ad00620f741e982d505220aa417c806f143a13b429f46738d820f741e58b770cdf093414f453f8d822e4c5cd851f171d13b6154800f033a068c276826b019113b600382a9001e00c435681d30522016417c93d900de056e2768007033a068c064829b02b513b630886070bfe18347cb8fe71fee4564968415b943a0f741e982d502b60bec26782f511221d9c1b181051e19133e0828f1485f7041478542f98062001c07c93d902e90bd602086ab26310aa601880070d5a074c148800527b20aa402181748553001c0e986ad1c5d0a461ee83d305aa3aec7d68f8105ee085c00280431c5d085e7d6806d1f72067c03780711e1e0be47a18511056e228ca328c6883a71e0400341759d8e3b4c7618eb7095a51aa068c19d0346032401dc72b019500c60038781000e00c401d86d509564d5a01dc007006212ac05c80310076074c15480d1056605d20e9c4b51f1505d6003803100760f741e982d509561df49ec86c102b7067c07a89f31725034625a8ff680770aa40e9800707ba0f4c23184a50076001403d82d305ea28741e983dd05a61b045ce403b807601ec567403b800e118c0e984a507ba0f4c16982f5006212aca60846303a612941548a1d07a60f7416980310956001c9ec83d921d624dc7fd8175074612ec78a8f491fd6143c1bb8d2a806300c415481d3033e00ec0ad810d052208e47b7803305f63fdc3b880d11fb6085c02c805b269a3c5a068c1f5000e06840ce81a308c213e401580d100b201e4135808b1e2e216c15a939685f7056c018800700760a4411c8f6f0daa07d415481d30d5a1bd43bb84cf1fb6118427c82fa899f0434389821685230aa4018815b021a00ec0e98007033a068c7c5805f052207ec14d889d0496034401a8fc709ca022c42c8857251a1d9c236846f2692156435389228523056c0188f8b00be0aa4086803b03a6001c7b78217174e3f6a10bc03301162164946819d03460a4437894aa82b700ec2678acf08c6074c252815b00be016c786415b87a6118c0e984a507ba0b4c15481a30342133c01581f3042e00ec00393db0da64ed40ad44cf8076001c9ed846303a6129415483dd033a0f4c0d1805900fe01ec08682d305ea28740ad829b0496034427284ed006a022c42c8857251a1d9c23684cf0ab233a2276cf4902fe3f0a267c03508de19bc353821b1f350bd6369894e82b704340ad819d03463dec7f380330522022c135885901a24a34a56415b833a068c3b8815b04d6034427282f506c6228445188d1074214fc045850f006a3c5217acf5f1f0e00cc3e694aa82b7273c7af82911f0d00ee15481d3000e1ab41ee83d3000a1b0400f803b05ea129403d9485099e0b4c99e9401143a056c5c98a4d1db90bd61548031000a1b0401d8059003a007c00386ad1dea00bc04588570ece0bd403c8f8b06c63fdc37a87770d9e0bea17ac6c107ba0f4c78b82f51fee27cc16c9128899f074c15480050d8200ec02c801f000e1ab41ee83d3094a01fc03d948505a6334c04588590496133c4338ee0899f0f641e98399033e133c7c38f3f1e1a1164274809313322daca388bb2899f13b40bf8f49099e3c22276cfc31e22133e2748b9080774c6c2728005003e1b0415481d3000e0f741e984cf0076129403d82d3171e3cec50e403b800a016436080310552001c77a80b9005e022c42b885b0ece234401d44cfa636139400280590d8200c4154800709863bd4017808b10ae216c3b388d100761ddc36782f500f201dc7c58f4d27ae4ec47fe403b80b23fdc3b883630a7e3e2c03c89f2806300ec0178031099e334c6648edf2756092c65b44cf800e074c01d8033006a133c5d38f6a85f71d7c39a82fb0d39133e00381d3016706740d1899a807702cc01d8061091a0aa40e984ed047219cc086808b10ae4c7426789f300c2022c42c928d000e06740d1932f1a921b1413580d109ca13e4a558fe68ce7067c2b8c079269913b61ee83d3033e0b5407a82f7091a04344f9932e816700ec15480070d5a1bd43bb86cf09da1cd439b84e509f209ac14d8571000e13e436787770dea1d8c1558673021a088c0594673800e13e4086806101160a4442b8f870ece1e8a2b8c0611ed60434045885910ae4a343b3846f0cde4cbc28687631e160aac16887a31ebd13b6003803b03a613b2059c06101162164964848d26320a4433780b3265d13b60ce81a301961ccc0644389803e4d1217dc81710d100ee002800700760bd403b80790d9e1bd43bb80610d82022c42b931d0ece1d8c3af82ab0f463cfc48b88171f390bd636786f50eee0f741e993150d9e1ddc37a8571000900ee03086c10116215c3b38005055200ec17a807d05f619bc3628efd1eae522c0bf892a85f7184430385ff0c1a4cbc285850d25a100ee360800500f200ec28580610d82022c42b931d000a01e417b849700ee1d9c7cb93cb1ead))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c3ae84370fea067c32e92571d5b100c925926906361a72755c6230c3e38b2754c63108ea23b42bf4e2fa61210849d1436f85720dbc0e0490387ee189c48188b89b2318e40de4d49814e06f269ec79f06b527163ee89c49a63098c0154d2f844603b416b4d2989ba137c1344cfb887207922d5c7f525ea184c36e87970b561fa2676c26305b903a693480e907c533a66de80d918f1334e17382ed197d33260269374982310546084cbb8dda20fa65bcd1105da24dc71c4cb5a4be1122634c2ed126d30462098d2e981f0c6c1f14beb81ae071a44ec89d06b52f6e1f1926904c21a725e7ce5d0a3638e25d9cbb31a9e03646364bb381ae036c64a4ba795ee4c2a5c8c3e3171f097c079448b809e122a5b5c06f03fd2bee71b80c718952b7623a84fc959f027c1344a7f81b2193c0e34a7585e60bb46874a4d8cba10e440f4a218f4e252433f4a1d827a06f24f9c75d0d39274617392dc938b1f5c34e499b8a9a15fa4ccc2612965262e2099260930b2154222495da48204943cf858492ab192c0e3494f8812031c152493f82a6070249cc75b296524de1f6890512aa25941e08855088d24ae21883e292530c2c10182f906a5248e1308700922f057432581c491df100c101830b05f20d6a476c60909f923ae201813d018e06f2468c707280d22e631394cc916f097491148b591ca189c93894cc9143082c34e489d87ae0a9a44cc341054d1e863d08928912b0afc45688d8912706c41a9486988060c04107886784ba0a82430c7550eae1a7242ec63929ad216e29c911e82b301940ac4857896e23ba425c42323b10e06180838088fb1ac423e48418c9a48ea3e6c64b29f11876328861c8a130fc428447a3880621023bec06b28f9152622f85488ea707c443044db88ba136a276c65109d90ca620f832885230fe41484751808252aa389c06d0f451bc630f92068dc312f49d9467587ee4bea07cc34501f119ce268919a8103020437045418c4a50a4a7a453fa59e4f6414f44f5827606f2276c425102513661fc862710fa48cc0d587532481133e30f812b07f206aa264c22126dd0ca63248328894b0fa4176844088e71884a6642358c4a08d2238c6430cc511ae1c0869d0fee0c6c92543e184ba1fd421b875924960e1e18c82f6870308943ab927c86ff18fc30d86628297052c0e243618c9605540e242fb8cc64bdc4094271885e09c217cc3d7078e080c15042f785aa0b6404c867485eb100c26c83548523189c0d6426d8b1a437a122c07926bd08f6029857922a908d605681ac842f0d4c099934a83ff10e49d341fd86c20ae20f5c4ef09ea184a0e9c6b51279056e1c083bf06fd03e608c949081a301c496c40b982aa055c63e40b78342068c5ed40b38db21d7a04bc6b52725016600792ba806309141ab400d800e0f741e98031012e003407c8ebb1d96016475680b31d8e1b4c9ed8ec3097202dc75b82d30562034405c8d3e81a3143c4a78ed2817300c40068ebb00b23ab405b8eb705620f4c1ee82d301663b1c2318097000e06841ec81a3033e034405c81f3049600ac03f849d1d620e6411e40b98062025c00680b31d8e03e400393db07a601641ee80b705a63aec7568eb70562034405c846b04ad02e67618ecb0bfe183405c40d19d763ab475b82b107a60f7416980f927b63b0c76585ff0c1a012c05cceaf0b0215746a540b7812e00c40068ecb01f2001c0598ec727b63b0c25c8463094a08e40258eb31d5e4eec49c40b3801a00c402c8ead012e3b2c75d80f9000e0684303860d0346067c246850d0966494c75b81f504723acc05b8ec308c2013c9ec802b00fa3ac42db858f19261bb411382230166515a05bcecb09661234303860d08d21aac02084d504823afc9dd8eaf0ea23ac42db940e81670aac15a82b11da609b475b405980620034059807b1d8e025c76580771d6201e475b86cd00b23aec00384b328d651f448c8ed311f23b6445286d710ba1e8a059c031001a2b3c07c400d848602e4002819f269a02e400281eb000e02cc05b84ab26a213e400681a3033a032413584e507ba06841e982d301a2056c0fe8987131600aa0adc0b70956001c0f580b9000a4d4427c84cb03a5034626780b105f502e604680b781a2001403a86070c1a025c03885b7000e02e40ad824d016d056e1e9807307ba01bc16980751f5a3e0417b8216816f001403a806f07a601cc1ee82d30d8228743398b8f172e2e4c24780b681a307ac04b8007033a068c06493d904d60344239805900ea01cc03780710d9e1b440ad81ff0469074e0d1819d019209ac9a884e5000e02cc00681d301631aac05840d183d6001c0d1819d019209ac9ec809704860954a22829100b202e4037807102b63d0c7d181831f61025e068809700ea132414840d1812e131c0188007012e03e435686d3181e034437742a9820a22e2148d3e9000907ae00780430009074e7ed8f8724a63c520bac06d19d900367b18fa90082003204bc0070f0200c40e984d3099a3b0c7638ebb0956001c35681eb1d6e05d437a86cf012e092c75980410522224447382f5196a52aa148c6cd00da1d9c9a3821a812f001c37a803109a6133476180f9095606740d18291179e025a148c0f90d5a095c14d93cc83d700c40e984d3099a3b0c76380f90956001c11c82411d7e07ac04b93330bae15d49768eaf02f6) (q (ReplayFast.packedGroup 6 0x6c409e869d05464ccc3c387f70f02002441a84ab101a2ecc6b190f71f46441c87f90db06da1f4a57dc1e107ae0be492e8781018e2bea10bd21524ba0f5c10b532f9d3649e498ecf6f03ae3132846d02b02124232107c403041d4c5681580ff20414c4e3db8354889749e474d820304ae2e440f08f6f089630527b7c20308060fe47b787a306a61e7c092924124e249227b7c62707f20f5c17c925d0e063dba5c8d1a10406100c98987a306a61abc0d8813d0266497415187b703ee097c3c0868d0d322e42989d1a103f20f5c18c82f924ba1ab43c080c701761cd434a868b172300ac04686ee8af701c40b6444ba4f2080c12b91a10806067c0eb844b0af61e8c1a98f5f0d5e2e4400f801b003a01bc0a181ff0f5a20d4987c6e50d392e46201819f24f215ec04886ed106a1fd45c881fe8af7067c0fc83d707b60c6417c925d0f0220d432e81ff00de02649a9802b09f6495a225c19f24f2080c12b91a1080601c40e481cd0122132c37586ed09a21b9c41a87f524d2112c3d183531ebe034c3d6857a8897080c12b80851d360f5c92e80a7089643de1758e9488971aac22590f68d57036c72e444ba1fe112c87290fd0d56312a97dc6d1103d4bde9879363054946861018403008a010c8d048eb8c6a23aa978c65b0fcd083e10786af06a94bb61f1860f01494b6636887e4a5a7155c309444b8522112c087415d8c961094194815d1f154b4621090888af71edc34e857b24ad4b363a68e5aa5971d1473042ad87f20ab492452c986820f8a93cc45724f14b0e4298290a56705940af92b303cd4ade40984d912d54ace0cf8403250a4d2c01583e30176183c0e480a4a50b100c106813906a549e61f08df6a42b030490a4fa39f4643ec97583e2a0270974169927d01aa1cf48098bc6a4a708bc16a523b8a7e1d543ab923b10c1490e3678760a4771fdc7565215880606c405d8eb106a53c5e92e80bb1e2d481e1a9948324b947b685a906101f644028acc5df237942263a18beb2027489ca124fdf84520e6a42dc16521111aae355804110b50f8621e83e09d5710dc7ef4a8b8c92212a1f0c3e1107d21a621a924a8a7f1c9443443e1a02614fc5968b2b22b20c0412e81e7033a3a7c92e80c107c114fe8ac825d0602100c10182a10e06079c92e80c7201e0fb4781853f0832111446d92331006188c71c453fa2b20c048078f0303ce097492e80c1018e100c10182a1033a32ec29f8a8b08260fb49308eaa95170c045458a8907c23742755c40305421c0c75587ff0c6a04f43cf85870b0a152c2f14eab853e0a8406387031d56200a8ecc0c1053d45668ac8e9aa34349741eb8352a2b3079c8ac83ed2342259442a89d11ac546861d8840304060c5c1a9813d0f461e7c40087ff0c46187c3818e2d2337031c7f15159997645628ccc2e71ac545660f38c111e060fb422288dd10f2100c8ac863511d63d367a68e18a2b338640449155032a04946c88f4ca2ab173c73b4a1d8c6a2872894ce190a42397288fc651261543ae31184eb1005404e4068838a01f10bc12e840304060884150877724f9402e20983ab088934f60928d3c82b7055c3e5815aa00b059c2dd4897912e1e9a1cbc65d08720e5a800c319022e0d4a7fec3ed10013fee3ef881e9f970fa47e54ff798163fce4208c329fdf313473b862103553cfe3948f3e9fd719344094fe7844a0b52793cf2705013f8e101830b05453f7e3ae875b1d593bf61f582e7082a188477e81aa9fb7029c05781bd0c7238ea7e8c72b05453f3e2938e5e9ea352ec1f488a91ea12bee9b48afb0a36396a7e5c35307c607ec12c82808be348ac06b836f0be2071a7e3cefd04693f0e02780c892ab358c65389551d113efe10483529f7b10dc3ae82d50dbe293276cc807054d39d668784731ce90e5e1cb8ed914993ee640383589f6b0f441534fb19d3a208474d4fad8e560a827d4c3eb0469164e32685929f3b3d5c0de4f9b882e29fa7cbc98512e53e4e24e85ba870f0f3c1eb83869f1f13b47c5d227038909d6276827503893e1e2fc86090a093e0643e82ed1ea13dee0fd83589eef07e47584f73a84a4acc5e34f6f814e3dae401927105213d9e2fb91829ebf1fe413083e286df066c91588ad06de232a7adc329193d3d5e31c8e3897d719445f54f559a1e22e46254d91818e36427a8c8db088d32fe65f88b918293d362968e389e9301bc12b4f43814e4b8a79fc30b05f13cee18888ca9e6f10840e34f35a466200a798c1a10632492a797c62707f23c840d54ec781da3b1a796c7df07393ca609c94d49e4f07ec1a9495581ae10844aa4f2580f203ca790d27124813c6e45588809e3308349a94f17818200aa78ac47506a13c4638780af216d224e201828b11251e0e1538783053d06e60dc80c729853c3e2e38e769e1b1edc1ab4f0ba58639da784c133027200aa783c64f26153c0e1d58dcc9dff48b40e04efda4be111a56ec63115b93be691684469def11d42804ef58f3e3bb620293649dd31c0c3ff4ee78dea0a82771c40307ae0d0414f4ee1827a079a1cbc397128a01e40ff4edf85ce0bcc6b04edd8d024fb276cd409128a01f40ea4ed784b20f8a769ce951a2222d46264ecf87ae0f241ee80e89d970f5c1e483549d8f03ac0154ec39b86055463c4ebb86361e7275bca3714721a72759c3ab19b13ac618c802a9d5f) (ReplayFast.packedGroup 6 0x2ece1f4844691632ecc10785f1105e2094630825b233222c2627d22b115a070415c814d042a0e62458d0131162329a5d9c5f1104a359c636882f256635824aac7b31dd917c698e85f1107d229e4458879032117c6107931d1ac646642f581d70be2313c68945f18bd6075c91d83f71ac6096c3f79215085a083c98e91990bd6101474a87090be2229c4ac93431006029c30f8a1d1ced17c6653842103362ecc91585f1119607044aa8dcd06220534796531da42a20a4894ccbb22514bee3cf812529894b0e0ce92570c722b62942c1d70bd548561078d631a223a744208e5c84eb1944212922b12ce09d27fbc3530d7a0d5a7bdc1cd12d13c9e218839a9c7b101405381b11e4d216e218885a92570c5c4954cd399a638f469b4cbf84b638ba458c0d71d3a32fc4588bea85070d541f181fb04b20a0a450c13d1dda0d6418d88a0989f32a474b825b01ae38bc72f4c15911621e40c6492d9a520f8a2f5c1e70bd630541078c0b125a209462746ab8c6e1aaa71ec2e705c6336a2f5c5eb03cd1aae393880a8bd7066449684070d56083c9428d632332209491d83f50156096c7bd8ff706220c5c90a88cb0fe217ac74c94cd110222ac9a187030e16202c31b8e3c9daf3b5c7fb52b381ee353a942c82f12593c6e78d82849fe708541cd492d925a3132627cff3189d48f621e81e69e771064223492d83ce3a6c1078d631e7646641fd86ab247602ac12d892d062e3fda79dcf3b1d353dee1fa887b114e069c7bd82809fef0fd41aa835703f604947fb4f3b9ac60fec0cc86ab0fde0fe491d80ab05c6096c45c887b110222ac14081fb06aa0c4418b88cb10524852496c25b01560fd4107919903321fbc45c887b110222ac140892d03f6372c1aa841b1e75441e43d8967116633e27fbd107034d3dee0928f7a9f9f196c0ea46ab8d56079a73dd247088d39d692392409867108c06d94a48d5730cc4128c4d18661ecc1078d630d563444171825b105e3f3c23994cd1cea39ec2f38743084648f44254fcf84b60b8c43d88ad197d1d462738750997f3a7474a84230e860afa619ccbf1f9e312c2938c329f9f32fc7fb8fcf1d2d49e631884fc831f21fc43c818e9fef3fdc91dc20f1a2132fe4148cbe9fef1e7c7904cbf997e48ec627820f1fed491632d816903a948ee65f923b0f3e3c8474f88411cbd48ee1078d131a2a108c107879f248225644b3859319f1485620d84231ba138be3a28e2ea40f1b7c3f251a190a625c2630cd1518c24b44687519985d60b8c6874f219e4222e2883cf1b050107f6444888d10c622bc0fe4cbf8f3e083c65f444b910a112a65fcd65182a3c8465f50138842108c6554f8b959e0f8a449c60b0bfa160217ac1092059083e1078403220e18ec17a880b0e52498c7d842f58406083c20182f5100e43da17ac20f0f621eac883863b033a0bd43f9840311261ccc0638d9103ca3f8c9228345107a07dc32e92571f153ec674a85331c71224e4498e951c72146472e4f8b8cba10e40ce84031ebe1a7479fc6cf25f5224e10787fb2026224c1d283b11822466422488d912ce358c7c58fb09127080c107872908060c2c1508fe31e7e224c883c2f503cd3f7e21983170f6253844e28fdea1ff497c222414b8c96052a87bc25d05fa0a827c7c6211f1d404e17a8df69f4718841f58f8f825606aa7c5c5931cb93dbe037807305a53dae1eb834305413c5e07d905a85eb083c2018309076a3c5c10187f3199e49a417a872f0e3a1ccc40387a31d960d6418d925d00964f4c00c80251ed50bd610787f308063c5c18483b5199e49a410182f905420bd415183531ebe1ecc3d587b11126012c0a1802900363dae34e86d504ae1b9c0484f1784060ed41848403079e0f442159206841b100c10691d89d5f1a3c34a875e99f739dc0958c4c98ff1944212831707362dac5c8c7c1029a3e3a0d4c0ad035120161fc823487c31cf4a12420f841e0f842168cfa89f70fe492443e19072113c107c3e1041e13ec63f8b911d5e2aa455381e50fea067c9258223100a079a757c4fb107131fe1f084fb041e2e4493e8f1718fe1d6441f4c7f9d5e31fa78bc20f172249f41f084fb154e2aa40cf923b107d3abe6ec8dfa9bdf10943288f8b28492e4627d820f060220fa27dc45509f607d410782ff04ba2e44101925d0446078459492149723083c17f931d1d3513ee22a84fb041e0bfc1018257172207826ecc425202513ee10782ff24fa0974201820324ba0a843bd86ad0dea1cd441a84fb1d5d2dae18b839895f719344854a5580e22daa107c3e1041e37da443c1b111dd20161eb83191e2d083e22a820e8ffb029c96147d387f2189c7b5463d9e420a42225c9651009085e01d829e841f49e41f08403041e2aa4553844b040618f418b822706a6079c09c82168c7b083c0f2820f08960e5c41c444b87c2083c2258da903ca0c5c1cc8aa715524aca225c3e1041e34dc93c820304ae07948d083e1154e2aa40f3821700de023403a807103aa376432d8de51bde036c247815721b9085e1018403042d083e93c8e9b0806112c1018f6f265e083c18b82270f460d4c3cf81e1033a4a140d8813d036a04cc92e82a307be4d2c381933314aa282492b8b0d073a035c31e861f029a070c44387fc841f080c0fa8403252a1b54953801f00f201f40f0819d15f61e8c1a9820f1ebe))) (q (ReplayFast.packedGroup 6 0x343e7cb881499571f4434e80e9154e2a2417683ab1f4d31b666d8c6d19b2340420983ed0c3e45f422243c385b650dc1414365902e0d9216dc2db062e0a0c214826f080a067465583c30ef632ae16d8283085209bc0eb8cab080a067418b88350fea0f8c1318c2b01e25322674c1f703ea0b52655c26f05060b6c18b8c2b0852075c11094cf05aa098c0784c2b845a48dc03b82d685b73a6c16d8c2a992b196440f4c0ba37e462413f90b0920b40441bc42db84de0b6c3bd81d710522ca41078d11050610a465581f907ae0c6c16c82d500f208949a692bd120a38e431c87230a0524161fb89050a3625646de8c0b192932ae2028eed06ae0d5409c81b104161e0437684890a023d3216dc26f03ae10144148b29041e34441fb828308521e7c16d873d0eae1d546748cab143a1ed43d6886107124d34a774ce99ba231e467485e1a84a109432885e09957329c6058d0e85b709bc0eb8405041e3444141842905b60f5c1a282d905aa370c03c92a5195615c450e93870d6a430484b817b213d15c616c857105a932ae1eb82d905aa01e418c81f916521c0c3878e390c7217aca5983871d2d0b6e13781d7080a2ca41078d11050610a40ce87d1202632ac09e8133036a06c416d8dcb1dde3c0434d86890f6d3c06202819d0fa200ac13183e316421ad47db8efb04ee3de2777cb290e061c3c71c8e9700463b4e07894ee9d2f00ac13184df164238ee35d85049b97088c7a482d69b87029c0578f9c99570a0c1378429080a06743e88ff706a607cc59082630f3e083c0eb88291a220fdc372869d0f5a32ac687c9591e1532ae3c88cab01e233ae11c82d69957259c11182d701aa226c03d86ed0bca16ec6758cab1eb631e2675d22b18161f346e14c0ba4560dc41568e60964701bc9a64b21880a067460782d5044a1a72408c22505ad09be13781e6901f1cf4407426f84de3a6a3e8c7f90fa10f0e41a87f5102e0f8c1b2c2cb073509be1b28c0b1d3609bc1b2c20f1da509be74d8829247609bc39e836484df48ec0f0826f102231341fd8829050610a41078f2116420f0c7949374964320a40cf8dca9023204491d46c18a96175c31884750afd0f863458736855b259c1f087f1083a066c9158967178e0ab406a88cb04b20b621e1c6c10f3e0fdc3f78283033202ac45c89031dd6214c76b831107ae0b5411c90a304e6312c1e14a39a40e0b5a1b9c16502be00aa137c1e70506083c1fd826f062e33ac2648a3905e238ec5918b210f3e0d5c1aa8051022e034c66781e11d8e216c13883df06e528e6214831704420e6c26483fb147220d43fa88170fae1f743ef82d505ae3b3c0e4820b1fee435c12b4ceb84de302e1fd8283085220a418b8ccf03c2302c1ab835500a233ac3ab885b044213241cd81c902d2034c13887e307be1a641b94ceb862e18f2605c221099218f41cd8169260918f626481c9299d09be137863d24752bee1eb831b1f7a24e434e437388520fec934835707c604dc6984371883a29fa156c41f0ca213b41b981c484df20a491d82ad04de1cf474d8365989a22e474e8c4b1cba2bec43d42ad841e33aa137d23b181620a415681e11d360a0c3608dcb07f609bc12c83d705920fdc3f78e9d1b9a31346258e5d033222e4326887b256e232c1b28371215d09be1fb87ef0d820fec14184291b9a31346258199120622e4687826f10f6232c18883651dde0f8a6e5c42907f653bc16c82d729ca0f5c1ef8ecb06ae0144697822504162ca401580e9022e046c0ea92f10f39343e36083fb050610a460782d5044a1f9478294691e020fdc3f78903117209bc43d88cb18973a7420f8dcc981748ec74d88118f3e3c8462642ad841e0ab44148d110c7b0bc474a42ad841e029c1fd8283085218f479493750192068c13194e50e7a1dec60582f11d2e3a646e58c4b0fde3d541fb841f0332240c43d885304de259c1e1881106220d941b9835707c63c4c09281010559302e6898d1519b2302c6878291083e441a607c7f7181d3ca6025804d06b118f6053820f0f3e3ca431e4f2d80963efa794cc4d1e423a6a71dce971e42312a31ecd130c7a302a675cd1101563132630c63125a925a64b48c0b015a33aa04fc09f27050a0e1419215104230ae74a85271cb9304698a8103211925a60558c2a8577146c71d428385760a0c0eb912892ab022470c48b1880a17c409c8043037917c652a80908bd718e42028f28850750c414142bba8ba0a0e630820f0be248544588cd30bd6304468883170fe610e4202819d07c60964934863b0cba495c4aa880b06aa1c0c37c820b138a207c1cd873d042a37dc6b183e9082a0aeca2c828292ab0c5c809885b12aa3acc3f98439080a06741f1825924d218ec32e92571fbe1bfc1338969005607fc5b5813301aa08540de80a71bee358c7e5841529253ace21c81691e5930462f588b1033a10142f887f3242a10e4630820f10420c3c669863b1a223acc40587031bee0fa46088bb31e06236c7d08fa511520a0c188886304b6358a759c20f0bd617c46308cd3242a208418788b11a2210e43f98405033a1e7c94283e918222ecc78188db283a3acc12c827307c60d0c8c4528598c237da8ccc5530c25404e20281391f7d3ace7d2879f115218ec2028fa1283a218c1888e3d037a42c416d827f231131b67598cda98c34a14458c8b103c9) (q (ReplayFast.packedGroup 6 0x512ca5781c904e125b620f87cb12da0ca2627c22d05a5312e1c682d2878348ac4b3827507ae245a160c25d06f225ac4448916857b0b041e082bc98571acc1514bcf8252069a598c2db0c124c32590c421189d2bee8588961226529d6313850894130fc4310812f035520162a5880492d3104c222437987f2189c43e923306f1245e2128f72900b1f042dc4721808a0502225c80524e223421e1c41d122d0e1e34087b886f30a449378802867f107c45942bb90fe230c199428390fa48cc924832f248108fe35787b8841f189c1fc844b0521073601180150195056e6e68e9d0f963a22018c15b080e1fcc141837912d2067431d81e5086a49a401883170762216c26483e3202607340af8263070d00c64b4819d02b6101c3f9828306f2079421a92690c760cfc1e1880b041e00c40de8139026637d415d83d7063620f432e9257047e27cc3968bce870f495c01542bb82b6101c10783c304a2091c1aa4233883222ca018c20f02b6101c4b4863b0786202c19f819d0fe60a0c1bc81e5086a49a40d8883d0cba495c018831b0e420a0c0ad896906f207941e1833f080e083c0d8803107ae10d415d949505ba08cc1ac403180620d6a107c15b080e25a431d820f06f20cfc53a819d0fe60a0c0f2843524d20e1c0de8139026637d441e865d24ae282401589371f61282641e8a5518211c568588f1721f50e1e0ad840712d218ec1e1880b06f20cfc0ce87f30506079421a9269107a197492b871506360e1c390c9f30e5a3ec21c3c3870bd63ec238ac1b1080e0d6c125835687870cfc4b4815b05060de40f2883d0e2a067420387f3086a49a43d587b10c76197492b89f30e420f0a4f9c75b13e51c861eb823f05770aec7d8423f886a08fc16e43c38cba495c21a83c28e2b25a40ce815b0fe618ec1bc81e5107a197492b88070f621eac2038283086a49a438a87b115f63ec238ac969033a056c3f9863b06f2079441e865d24ae0a0c21a840707873cfc074433f92d206740ad84070fe60a0c1bc81e5086a49a431d820f060a0cfc355880b0e421c543bc8d2f164228240de813902662ca41e14a09833a06c45044b21886a06741eb831905b22c8400b8df494130f8c1ad82630412033219fc379196e083c6fb8d13165225a40ce815b080e1fcc141837903ca10d43d887ab0f660c1437280e9067e1bb4625496983ce0de622a815b104a0de24aac00f02850de6141842902b6101c3f98ccf24d234c44b4831707c6098c1bc863b03ae0c0c264822120260e6c4aa8a09037a04cc0158c2b02d651b2504c2830442255418b839b2026333c0ad84070fe60f8c13187d124d206c41ab94e114121b5c00d934d05ad282618b802b29c21b5c6154955941231fc598437988ae0c5c0f08379080e10a466787d10fe649a465d8e03099208844aa4e03880e005ca708cfb86ae01441aa4cbb862e08bc5b5839b03921b5c16b496992d2075c6988e95194e3a7407b8e5c9897179465d91bc92d3115c0ad8ccf1a620a0c214820f03c2312c67d83d706360c644b488091f62101c3f992690e5a1c6c70181d11bea495c104869d06b2089402282569c070b4c16c8eaf267137d60e892571d8d25a6203880b0c6e033c4b48e951a220bc485b870b1c7133ee6258283085233ea6efc54d0c2533ee0ad84070fe6083c74a8d11189a0bc40558ed698973a541078d11189a0fd40ad87b31d3a312c67d8e5d1fde46844594dcb8032003c0664dc38ca210940e24d49880e1ecc319880a978f10945e34d31905e056a676c481027e4a6a65dd1551c3132de7818df6993f1114916911e92ab0e6c0e4816902be255434d86910fc5255645887e30d3234c460748b18d1e1b5c676802a82b70a0c458815b060a20fa49bc263017a4c9a139c2730ffd1cfe3cf873e9163115c0adc15b193e32ec4aa415b9d36352464f81e510720a0c41f8759149a197421a81e7080a333c3f5926902b60e9465d8df70892237c439923b126e4b0c7ab88b120ca39746e185eb196e07fc81584a90a22417a6e1c5211c0535261078c9f1bee344e1768d1094eb29d466d82f11be932de20280d51d8e043c0998d48993f11540ad4b2d82ae054c64f4aa98e7a035416b463d8bae152c16dc4752535056e16d815b050620e40f2883f062e1d6431e43c380563b1c13192ec86f3059491b42bb83a2372a0adc15b05b620fa137c6b50e6d056e1e182db04de0a0c1078b2d06220f5c5548d131b9e37e420981e50756397c25288d9118a0aec16c82d30eb2085474f815b06f23a2c0a68fce85770a0c0e88dcb05752aa659683d707860b6c137828303ca370c3ac865d05b20a0c6e5820f196e2aa26e5c31907b607e427285eb25863b1a108c21106b12aa618c81f91552379476385eb0a36377a636c6df0fd12cb61e182db04de10140ce8283041e31b45958b2d1a26373c6fc841307d20bb40f283ab1f4e12941f188db04b222a471e90b11fb604e40998ec7195703fc87d4c6d87860b6c1378405033a0a0c6e187f50eb249a41f1826303ca19746368357027204cc0da92571d8e00ac0ff807d05ad31b61418759149a1974202819d0fea0f8c13192690fa2083c3c88c6d19561a1c3408ff70fd204e409994eb1d8e0752655c7910cba1fd4202819d0f6e18d492b8f3f195531b63ac8a4d0f221e7c63687b50dca3ada6e1c2db1071) (ReplayFast.packedGroup 6 0x1eda696c2b31a5952b60498158a9570eac6fe54a99f9201b47c254a58d021f8a35fc7f90fee07cc23086bf0d3924be15986f3125d05d61598174a15309e48544bd78d7648d25e9cbd717ee1c3c5e94bd78e161c245eb434186825102625c3d71895528630b8470997f037c65f4eab8fea3aaa9cac42f2729526e26e8502811700cc04553418d9a4d02a4cc87d09f53e5e7cb920ca92718242fd857ea917194c3c754898c6215fa4aac01b12a952160a9841d272d520e31781bca46b18a42ea9234913b100c101889ca65b53cc39a87f9265925b6189896ca8fb0bbc5d9547587da0bbc3849017176551c630d8b5ea8db10f49c3546b8da61282a34c71b2965519639687af101538be06f8e2e92bf1bc43d2895ea8a3108c17d4cbb876632ea0d4c6250351403e180900e9273099449c45938846164a940c3f129d93dce1908f7287bb0f74006870307960a9217bcce905ed15061fa8540a3a301fc94051ab87d651427abc1a11ead242e321890b0cc534d620c8415082634d287cc5c91a150ad615a90f922360acc88042b5856a47448d5545d87ee2002a2cc0210285515e1fa81ac9e6b0fb479a5451a1fe06b2a07c6b1281d513643e84cea6af035c9ab5447882e0d82991c07d26d5489626c829107ae48925cbc41726452d965cb8b649e6f035c79b543b820a304280dc10d0216406a8f6c019001e0322848c5830b021ed4380c04f090d03f68f680fd205e041c848448b89f2122a133c2670e0150e6082810d205d03f607e8101204d50de30485fb0b0550c6203880a9217242c48d4cdf85c6337aa14c6432419331617382ed1989501e0f994069e33100c1508f190549508631d880a943b101450e541d8ba22f32031c54f00c505de2a78176832702240c9534f86364d3a495c19f1255503e0278488a81b0fac0d6540783ee0a82a00c3ed1e754ffe381800ca7e3041c85f53ef8dca4a9a9f6c5310a6e381a9f0c6af0d660d529edc10b204d14a62948bcca7af1ac424453cd8f9637c2738c4191cf52f162e685c91ce12e2e5c58ba105c22f129e5d0230216416a7b5c4031ed54efe20394e110150bee32182faa76f18dc27e52d386320f6c18d92d2a76b10147bb835706aa07cc78453b38c7213f29d3c1f3274d14a62948bd4a7630c5c219839880c70c64031473b8d121a5c39d529f8c8a4a7c0e153af882e111a5cbcb8d07862e5a9d4c7b506a94d3e3d6934e9c2b17242e88e1497b7100c5ed4c418c32186c30b8c40a74f07d412b53a58866207a245c6b709154e8e21987d71f494e5e322929f03894e564e2881ea1d31fd418b90e8a727072409153878cc2079a9c1c07700f22daa9b6c3e907da29029b2c405033a3ac69348eb107c546de9238448856b0ad415891b6a3a30adc8e8531383e607e49894e7b87da39ec7fe53138d361a24989535fa16a09fc8c75357884232e29a4c4131a654d1e886810120d54d1699b9061030a44d27fbc3570f223c367fb8f0ca687459c830817922694cf62e485cd1cdd4cde8de905b030e44ca99ac3e907da2e22987d10d20d603ec85f4fc7833e4c3c0ea4abb87f221f491982911576029c7e3517d82aa229c1b04ec38f3e45f2596cb2d1d854cbe3569282a63b0fb491753158d7a1ee2077d01101de1a72987c39107c5476610291d8a5ab0e2c1db439187224b52978c04326a5397e0088e5e81df0e2401280eea5ab0474966c79906454b2e45482809b2310246c852c38c4e232227ac6350812030427a52a580fa4a925f5c42317d530ee0948c3aa56f196c9c743c1885e0f02959d22b06c1305620f865102a630540e2433787ce0cda942c43d03c949c6028829ea4df07242dc524987ce0fa4666492f83da24bc10c524587da200a702c4e71c0948ee20e84251ba1485612d83ef10c54686395894ea2fb049419b515587520cda894c0112875441e06081bc972310bc11084250ca213245c8839a9fe722244468863115e0c447f982b891930eb465a850886f70c4c209896911920dea7dec2051f793b4e011801d1da542de20583e2a15f0284971509f8d761ef284bc6e9261d423614f86f50d721cd2808c023003a03ba7fdc0a109c53fbe010801b01e53f7e1d3844086fb0ea41be4fdb8d061ee27e5c6310c2613c42c34fc78e060a8a15dc3f102520aec284444b87f2112a7dfc04b02813ef6062829e9f631e6c2a9832285830bfc21483fd0581327e2128c9e9f4b0c7c1cd4fa185fa08842178dd8866b0c4c19a4f9d85fa0884217927c9a1f10646874f738aaa1e727adc2f324413d5e3fb832107c53d5634886970ebd3d3601080130195245e9158967122d3d263d2861f025a141a78bc30b10793c2e1738f0587d63f1a61dc12d18753a5e50492710de1359e1d690ff0a1135866b08e971acd3c0e10280c5054535867818d610e82353a781c743259925b60ab896c9e030c741ce418d81f60632777c4130832374216ed22b12ce2f1ca1280d50e7a0b7276bc7910fc93a7e2198ffa9d331b4c34e4e97a5963a62745c04d04ad397e00780f29c7b10c49224e038f22537c3f248bd918622f26fac22122c10d96110827105ae0f5c1b24d31885e088418183b31a62223c4b884ed284a1f0439e94a89a630ecc18184250ca22f1c0e280d5029a09c41eb84c885070fe41414d138826129204fc2cd013d32ee1818c7f8442)))) (q (q (ReplayFast.packedGroup 6 0x26e60ce862f1e8125ee17f928692bb27844dc886312ba2b9c28c8b0692bb257441b81db03ba27044bd89ef01ee27524f0c863167a25744f08ef383ba20da4dcc6950d0e1194230862b15e613fc39b80c713722cf477989e093732bcc34386950e6e1184315846509fe031c7ae8ef31372149c5834f5d92f6149c4ea4ac990c62b227acc6530b693a6674c91c89e3b194c2db4eafa396463413f90b295df10a4995436588660d92431c86315dd2c7e13b90ca9627075c0b64b0d8cb2184a577caef08c611845869073095a41e2586c46308c212d425d91ee95e718aca714aef897e118c23084b9096641c2431c4ab003e005c04841ef83de07c44314ae3860251ea56ac0d9178d2b4e0a08584933f513448e495d95922b4c4ae899f15aa2ca42ed8b1295ab25744cf8ad50b820fe43138b1f0a8e3e3c0958ad990fe24242b14ad58bb22ca24cfcfc1133e2b8a569cac912ba3d747578ad515b2189c577891d133f48cc5bd846110fa0a4405387030a022b4c230887d0522029c9198b7b0e0614044cf4ad38a4a2b4a577c5c10cc62bcc32085d715dd2b564ae85db1de62b5256ccb0d15b218c478e4eaf9eba3d64571c91d15c625742e0862716523f143314af395e6198a571cef315c52576757895c9de310642224eaf936a005c0d280251de6032c5718461015a3d7477886671d5d25764ae8b289de718ac78e4eaf88c23bcc7574f998cce3abe335925692bb11847e28eaf123a21f4919895d1f320a445bd80a70e0614042678ad49f8b19045814af38c8218fc5794f9987f221f491990eb05213abe7cc8b131d5e2b8c7e0c5171605257643e923312ba13ea7ccc6270b9a198a7aec4e909ce1f4a7acc87d246613ec2b092409e8b1e7c0928f2e9e831fd432a92569e3b119423094e309fe1c0c76dc0a70fa53abe232846108ce18c42bf927909fe1e7c38180a7041d1d4628587509d3347542ca916686d71bd437c82d884330dac15982189c3b0fdc38486191005382e35a880726e5243e2c0890f0b051d46256939b0ea1351624d85b49a5b0fe49308b7a99033fe480c858d200d2d2e7d78fc10b1a3eca246c66d09192a4e3308834950314342858f1c94c7382c7098daf02ba32021d0c05f074110fe02f843e943f1fcc3fa8a1e94b31fd43f9883494931fe41ef83d50fea1d7c3b286db05a5287e22b8836939f16347cf493392661d143a68e1c9267384c3a18e0c91ff12d42598ecc91a704145c947a18f4212e42568ff08f433f742598fe08edf24cc3d0871082eb08e40ba46bf8fee1fd436f87e2896301ec079448d88aa1faa0bac24b02e910fe3b789ce87431dbc08689ce848f4b9c9ee417591fe18141ea83db0c1607cc3598ac302ea1b94368839b14b21fcc3fa8835106e076c0b8417583e61acc5618247087e123447f824d0ff21fdc35f869d02ea3f7401a84bb1f5e1fdc3fa83a10fc616a446943a19f1a017c7ff93c711460e84a474175943e12c4524817514c61bb45644a638fea298c5a586050c161f2c52c8b1e94c70f6c1ea8a8094b33d3c2da417587be0f543fa8fc11f3e2b243768eaf05aa4064159817514c61d0452c4a49943e12c43fb87f50fc61f942c585a906be29249bb9340943f1fdc3fa8f890d9a2a4c7f687e30fca162c2d4835f297e4eb49cc8a1e95273e241ea83db0f820dac540c39b152510fe24688ff049a07cc12386b315021afc21f8ec495033ae475e83df07aa0f6c36886cf07363b6c16a8f411da910fe2348ac31d923ae43fc87f70fea1a745408edb087e52fc543c5a90fc510fe366806d0fee1fd43f1843f0fc92a067648ebd1d721fe41ea87f507b61f041b5839b1a8a2a0469686ed150d35162568ec895871fe43fb84631d3129260c58f9091a7062c7f8448d94923f1435f848d0da63f22246ca491f8a1afc1268ec1091a091c37286d10d9e3e9c7ec94a91146234c9e78f4f1f9929261268ec115863f242588f8507be0f543fa81f3048e1acc7d38a490dca1b9c36782d51fa60acc0ba8d419a8a1d046a04a499f4e3e143fc83df0fee0f543fa869d1e8a0b547e982b3149205d27a2c77b1d5f1fd47574d2d87be0f543fa873d056605d416a8a4994c629243a086ed16712b0e3fc87f703e6118c3598e9891ff091c47f4a878ebe3b5247fc3db07aa0e6412686050c1652ec54386e50d9e1b4c2df8ac31db63f647cf8f5d1ffe23fc7a7900895870f541ed8399158634b41ef83d505aa3ebc7c68ff91e830daca5c4d2d87be0f5416a87f51a5a3d047cc836d0b2a34cc6e487431b8934b61b58d2d1eb234cc1598f449a5b0dac2ca8dc695870f7c1ea82d507b60e647d38f851e8e3f247e983770b2a34b2543c1f307b60f541cc824d0d6652ec3fc87f70d7e1a74543846307b60f541cc939f1586530ca628edb1ffe12c47f654c595260dac1bb8f46a9873ae47c684b11f114e7e3768f4f8fe61fd43368834959b3e147a38fc912323f62543c3db07aa0e645438ec11e8e06047e64a878c0a182c23185bf159a3d047c68f911f3e16341b68a86959b118ca5f8acd1eba3d4c9cf8f4e959b0da45494ac38c0a182c23185bf07b60f541cc87f515022b0c56687cb1fb23e7c1b48f5ca97f52fc7668ff109623f82a5fd4bf1d8a12dc7ee54bf895e12f476454bb8fee1fd496c54a99f0a3f4ca548362a9730acc69954b78aea) (q (ReplayFast.packedGroup 6 0x17f43f987f505aa4b1c10d86890742140c33987a113fa2b2c5238f991579086e00b83df0c1e02941e68175053e1fe43fb802b0d3a012435786ad0f42086c158836319cd0db600b8149011606bc11883db07aa0e6ca0c86d106561fe430787f70bfa1fcc3fa88350f02140c33987a1158a1ba434e42b18ea23eba118c0710c0a182ca5d94c10b6a05cc0098090835f01c419581750c1e0f342fe87f30fea0f6c305866d1e9e2afc41c85e50f020d5428186730b0e011412181170f7e2a1c5894149811618141ea83db0c1605249ce8243073252eca3985be8293022c30283d507b6182c0a494bb20320e6495485b68293090c30586050b7205241ef83cd02ea022c195829f046201bc04880450092182c2fe85810c0a183c488817507b60f341a983d5073a1fcc27f87a1035e2b34158908b1ec10ac6158836906da3e7a0d7cd71183633546d68db1035e36d2158cf531e3e4eec7a5423187aa18140ea860b0b720f6c045839d05620f7c1ea82d3079a05d4045832b053e011411880908ecf140c1d0c7810e6d08c600e801b008a05243fc860f0fee17f43f9860b0462051c1bbc017047e15fc35886730d3a1b9439b85028463005c04581750ff21fdc1e687f507b60d549f082310d3a504c37287a11122298c5408ff8865705d41ef83cd0c0a0f543fa83db0c16010c12180910032006c03a807100de0e6416981d50ece16dca5d82b103624f4c0a091ed03be078427293e104d60e8441994130f4200dc05888911fd10ac61ea83db073205d41bb82b11e8e3cf41958f1e856305d415881831e660cac7ba42b187be0f541698fd91e263f347d38f850b220ac4480437782ea0f6c1e6835307aa0e6447f8fd91f9a3e147a3859106ee35ca47fc8ff02f6060c79948ff9e3e06247a947678c0a4e7433694bb29cd156e04880450379123603893e888874c94221436382ea12341b18f78891b09e413b8efa874305d41ef83cd053e4f644f0408b8482022a1b1c27d1dc9086e3d0860b0bfa15fc0ba860f0c0a49ac2ad90f11c11022e3fc83df07aa1fcc3fa821b01161b4c432877b0ec220dc18182d2811712340ba83df079a0f543f987f504aa094487582d50542273c0458ed5200e40341b184bf0ee628a447f8ce4811705d40458f751f223b341d09002811705d43b8808b1d723ad476882b304f2330450d88fe811705d425f810d0ece3e547bc82b30d8e017ca4b808a8ecf1dc430785fd15822b0c35886e909fa38143b34ac182ea28a4523827905663d824e7c25104aa3ecc7dd8ebd1f6e12fc3b68ac51c3623fe3748ac28ecf05d47c48fe51d8a3db47f483a184f20e8210dc48d04351d467c18fb71f761d447d5421b8fe61fd410d877b2165086e84f821b04aa09443fa87f30c0a0f7c87589cf07aa0b5430585b5074a1d9c41b889112660ecc1da88fe939f05d41ef83cd0542182c30285b51f763b548038c8106c612dc67149339266273c6ad87411abd273e3a687451d1d24ce72c8d4d0e86395247fc7f51696123c47f82b3139e3e4247fcd571a5625b469148919266350469f4767802e182c30285b50ff21fdc3fa86e50dd223fc34e8ac115962af4523874d19010d8e0ba8f7d04f2403210dd09f1f1a3ffc36581751ee21fe43f987f504aa09447648faf0066017c8758ff50d4a09e498c88910ece086c1b182ab1ff21dec92150eb8f0242ce22a8836a13f181430594bb20320e2c24685b6a0331fdc3fa86d10fc52a1e3fb83d50fea0f6c1cd83990da22a1a55fc1750fee0f343f983db0d5e2afc11f5009875a25727f8c54b0baa15fa7f6c1bd0b02160c02786bb09e2121a7f0c9d1245a2faa7eec017054a0a8404c92b4989f005c217825d062e493c79881a307ba3cb40159383189d32562168c949fa70f5c1e483528917122c84f880a9f93005c35c893c816f005c05b80049f8b004c9be4fc1802e4e8c4f944e79f8213ac27390c29f83432c27491f49f33164c91393089ebb0bb45d94f41862e09d2778c661107134d6330883c932f10643218619132d1a3e1f3868e967b0fac7784b3988ae440a579c42715e52ca61d792e0960f190c4254b0388520bfc93e4af3875e52c2573c3f51f1d156e0ba8f751eda156c7bf4ac9909a200a4f0c3df13c11a6630f8547025a257a00bc699165219b400b4abfa96e0d4a550c815243a5002528c41728f928c620a844693df198441f49e182ea0a824eac425121527060ba83df079a0bfc15049b985fe2bba4dac1852249265e1f69302930b0f9c1d6896892bb511c9168a2a92af105431f85c9260523f63309284917b17240aa93968d0f10dc34348bba6021112433c6ed0121218e47e92808d3326d42928b0285770c4c15d4695941222ec2b2468f875a1112283c50712ca0efc4c24333917a0cca343c75905b1119e394886688cb10340de402587f60092231c59522f5118631985808053497c0d54025862e0ebc1ab401f87da402a00bcac90dda218c23184611672005c26a8abf0a4e265a00bc9b508c2255c31684650d0e13fc012801715e61ccc06481dd0486119c3f9819d0c26194c34c88230d1e1f8c12a8029003e07640b7839f0d2a1d7c078825305ae2ce405387030a4e2a845188a5105da34d47a846878d1e255c3f9868708c6118437784d504a63e6400f801726a200124abc95d13721fd441589571f31) (ReplayFast.packedGroup 6 0x194420b83ad07ce07d40fb868f193e3ad446c8a9514be10bc16e4ecf88323b3660886f0939304ac09689c89cc3398425a84bb2289398681d84ad20712c264dd8a7f161133c61f88d669823259442a868e94cf0ea41d58a6688cf0c042334c09833a1fcc2069268980f1a440fa869b03f20e641cf84330fc52fce46c85e727192f4e348801d257616ea5e5c6511d692dce0ce8b72970b1914328864f1cc12df621781f503ee0b725b9c42707fe49a25aec9e3015628f21bec31306f927f6217825d05b2067420483e3063a0c7c66880bb018200aa49ec759103d181e369941a8a6b14d45e58523179114d629b85350a3a2f722bec22125c109be608943b2035083e5e98b7d170a1c1c5c440e581ca0fec1ec826f23f5074e303860d0b6a19b466740e581ca10a492582f913fa10a407283fb24d209bc14d83590d6a074c38c846a83a710a41fd826f13fa0a6c1ac825d181e1ad407281d30cc2083c2be8f3105ee031490b457d85360d6435a880724d23cc437a877918121cd451480c703c1083e16c893d05a5074e4fe826f03a6083c14d8fb8841f10a407282f92495074e21480e524960be44fe842904ba03941378f3105360d6435a820f018a1c7c0e982f6841f09bc4fe829b06b21ad43cf870319e2029c21480e5249e09741fd8c0f1e621cd434586f505ee030402780090f6e15f401881db0cd620ac1a88b5d041e301c6108c5702ba311a5aeccb11baa3a9c0ae8e908afb2d740ed866b10560d445af820f17fe2eec2be8b7296bb2fcc1078b5c99e327f4053842904ba0fec60780e524d23cc441788330a7e218401892ff05ee03040628f291e322fcc5ae879f0e06083a4fec25d24b927ae3998834937f14ec2928c968afb05745f6426f84ba03941fd842904de3b8c1ee83e284df09741378203244509be356842901ca1c0c006825d00963cc417b86f503a71b3c4fe40e587f60f6c3f987f702ea0d5407289e10d6a1edc1fd83db02ea0d4c21483df01ca0a7c0d88f2d06aa278435a81250f3e1fe43fb87f30fea04dc17b8ecd0f4220d40ed81a903a63cbc50a8dd91699074e4df8dd913d506a6367869c81cb0fec1ed817506a604941aa879f0ff20f7c30787f70fe61fd421480e503ba076c419826f1daa1edc09f857d026e49e476781af181a3cbc68f8b8918ce33c448b887b035103961fd83db02ea0d4c1aa87f907be183c3fb85fd08523b940d880e5019e0b6416987a103a61aec27e4ee58fe61fd441a83fb07b605d41a983550fee1fcc772813f1dd53b961fd83db02ea0d4c1aa87f70fe63b9409b8eeba7c21eda772c42907f60f6c0ba835507be1fdc3f98ed50f6e28740f0877b19d30b646748a289dab0fec1ed93e09d9f039417b87a105a53b360ba83df13c20a7c3bc82f69d93006400780ca95ef2bdc0e24ec78c5211d494785db0c121602762c625015a46aa75ec733129d3ae63f7861f11993ad620b82e71df23cda758c26528d13ab6916930892b70b844ad4eab8d5e4a42704c089032938162e486629b6b18fc5664db18aa605842dc4dad8042006c55f4d718fb61f5434e4d418b920dfa69fc6451e6d34ae0558f1b29b5348e1f69017088d33961f580ab1f02515a671c40d0c7604eca6a484d8c86185c42686f08acb50ac2b24cd588321a3a668c25d05a6499c7e4829e99830fac0148b3c990f0494a4c4c838832229e1f386271acd1a5645381c4853321f491984fb24aa2002097d0ff1f1d039e310812f0d2900ce019805f01ce0872146c28d05320f8a640c6d10f321a7263ac4df01e502d604980fb016a457a60dc2ed196a5332600c129075a32d40d34bdb80f6128a589c6f50db21a72566c6170cc52b2e23c80c309fd19c6329867084331b0c10c4ac98fd243a43f146778dee02742714017802e19da560c01727292afe00b93b4957b005c5ed4a87802e4efa540c0171eed298e00b8eb09493005c9b24a47802e3c221b9c01706e527ce00b89f29143005c4504a29802e3b1a50fc0171d5527f600b8eac81d3005c07449cf802e3b3a4e2c01713890bde00b82f688d7005c235493d802e24f20e9c01703a5257e00b921290c3005c4304911802e53aa480c01729d11c8e00b872291ff005ca704891802e4a723dfc01726951e8600b93388ea3005c983469d802e1a72015c0170055181695d868b09c50e861d0911b0a1a48021d0c50b0a1e44521bbc6190c862b22072c04b01c90db630f895e86c7259c2c9432d822e507a11fc7f70bfa1fcc30587b90f761aec2c0408b81161e1450f414980a64f5a045c08b0ff21fdc0a4823f1e9e0cae00b93a7212d08fe3f987f701160cb411f817507be183c1e685fd0fea182c19586b10d5a15fc15086e9106e20d40ee84fd028a033c11881af19a10cae00b81750ff21fdc195432d802e05d43fc87f7079a0f6c9f0832ba74e1a7436a825685630eac64f423182ea08c47b48f7f065e3c8a118cf39065a0cc4795421b8d5a0e820d7c17506c63d94775827f1f6d0526121808b029206bc1ef83cd02ea0cac14f87f90c1e1fdc1ea85fd0fe61fd41ed860b04620e6c3e09419203205a41b6821b0ef6504c41b8a490d121ac49f0837703ba03543d082b10c3a3882158cc87180231d474b8c828437052404581af04620f6c1ea839b2032058c0b494190da201c41ef83cd02ea0cac14f87f90c1e))) (q (ReplayFast.packedGroup 6 0xa4409280a716321e7c920896510aa2d2c510844908060b7c14f4b4b804e00740b781f5074a4ec400f8a8e94db009c00e816f087a07d4442896516f62d2c1d293b114fa100c5364b4b910a25945bd870310fa236c0fb81f31442112416f9222963307cc1ac8b19074a28865108417141627c4472c2ef236e2392510c62707d6111446d923314422574505947513e12c6e78f89c91e5d2c660fc81f32809039e2a380e68afb0ec42be4b0f8c4e39c4a008acd8f3e236c6438358958b08cc2c98a5694fb07e40f98a3586aa3d141a94a21946a239458c473f88320fac313873e92eb10641f581f903e6189c4eb8d3d19811cfe4eb873f198107a64f183eb0d2207a434d87e314fa2d1c20c897516862c6c3248ac5025e320c59e8d2d13ae23643508967102a483437987c70f862882562c1f5074a3be41cf49bb8c4e306c4dd4a7d93c62d1c5548b3d11b2259c53e4aa987562a3a53ecb1b06522a3a48cc8d92456259c48c498b874e0fb44c5880094db29f41d58f32877f3b341df8f4894cf191498549e78c323ff24ebce750889255e0cf8f28825f0fac0974919978e2aa4a124293886207d40fc81690525224e20b841313ed1d9e3ac82d48e6f00144d8455fa4422bfa239c6190cc507060929234815f190c40a400594760e944ab8b7d1df602bc1a38004831b02ac0d34005824a00140d78a3d151e0fa41768d130826236446d88dd11c248ac43e887911ae157c0d8818d1e5207642398b46831b2a3c00e802702da28440a99099031a07022afcb5d034e278a239c0311dc2190c58781938b9a2b32057cefb14762df44ab8005074a06bc0fc81f3015e11cc203835b0f6628f45478b0f05da344c46c88db11ba2384915887d10f2235c7d189e303260764794803129422d1a0c9ca8f003a009c0f2816d1422054c1e1916703262c6c2ec8ac488e72d0c51d83a512ae2df477d81f903e628f45478d1311b2236c915887d246622e44f1840506b61e7c7fe85e70c324c2c59281d9142103361768cb508e502be77d8a3b16fa0e94344869b03f207cc05780cd147a157c176844911b621f441687b706b61014239c76708e6278a2afca3b16fa02bc51e81af074a00144ab8efb019a1a5c34881f5003a008c4c0844911b621f42af87f3080e49a4411875f0e6e076407882d708751cde0d78a3b002a008c06481df039e0954137455f835e260434b8689002a1a6c0fc81f300461edc39b835b080a03245368a670abe1d9e4eb88b916291cee12a84d48ceb1a4434486ee8a831014a4140cd9e7200c2057c5c11df62df400281af002a07e40f98023015e079c0f28031080a18d450e835b019a1e7c3d985411c2a022c32d854b09ee16022a0c5c108ea224c1a8926921f22d0c20882ed072b186473d40af8b823bec5be801503f207cc0118629015e0d6ca1b8585080a101c51e8b4301920bb41ca84750e763c4456f43958d2e1a2400a8767090d02be31485c11df628ec5be8957000a0e943488689002a0074013869b06921ecc05780910dde0e54329854b0b02121c413808b0fca13dc5e9826f039205b21cac5c1000a1a4400e869b0fd228f425382ed16862c6c5a592690822129446d88e1111e21f41ca88b903b2278a1cac361142102be5be87b314760d243cf86290b823bec4ab8005074a1a5c00a8023072a28f417680af0c12182c2b592690822129446d92330a820324066821b2765150650e8ec715be150433a89e6815f3bec1768957004e2df400e81730d221a6c3f484ab0f6607d400a81f30046160416d84c3019a1cec7578adf015e42b484c891921753ca63fa843924d10e56314869103ee0074013869b03f2194c2a5839506a13bee0d78aae872b130c33885b70fca0e549aa4b7d92ae28ec0d783b692af06bc4ab8aae94db3cac8eb4a67a256424c13f91369393272477d8a6c92af28ec1d88005074a06bc51e83e905da2df453387c112ae284420b84a511b2284420b922b14fe2bfa4abc1f503ee07e421881d918120e8c5928b43039205a430c82711636255c52d4a6783ee07e45338b470fea10cc1f18c0903663ca479ec1d9164a3ce62928afe9e531a2434d87b905da07945088417094a2364915944716361f7c91a8f2723b5299e20c84a511b2259ca148b2503b2299a5beca71002a009c01180c916ba278c0a081292125299e9158a1117d62df452d4a3b94762b1437689b1166a149c57f4a3ba74e005400e940a935b16a42f144658c7611924c0ca671476260417789ac94cf264c55582f1144929965338a6494fb28941d58a2294cb29941d68a7c835f113c0d74ed38c620f541e9854b1fe2194c0f541af9e723ca451e89b1002a008c76980c9035e1c0c48189e29da73ca43fa81d7168e28447698aff1f32296a79ccf290fe62d0a794c4511e513cce54a870915193cae795827f04fa4652795d0ab04f242e2794c1f703f200141f14f2796863c7e78f8a709e4746748df827721813c7e3d28b0e800b005400e8023033a03240024f1b83ee07e41fe940727fe0f8a789c7330816501a784c6970d1207dc0f981cd0e6a0a9a10bc3fd002a07dc0f98023061a085ca034efb8252275a77cc1f5003a009c0fc816f1e4e05ca584cb0914313bae39a940694770bb41798a3a9dcb06fc0ef437d8f960df2771c59314013b5620b84191431327e1898f4885bb) (q (ReplayFast.packedGroup 6 0x2cf620190e896771c1c31184191a452ca60fb81f308120a9a592d0cd09d92c6e98489a29633152c2ea85b8900b194c4024b15886a078a57fc20721ed2bbe1f682b095d318dc4054ae58db60b449e04097900e025a566c31d28f12b2e98f8496958b0c049334a89881a5082541c013001e05ca53ec3f705de46dc4014a71882e51f45f9947483d307a49404a6da27e05e4835437b87ce0dea4bbc2e112ed0a360ba828c94d718e45654a5787ce4022434c19f10d1292e1e78c4a85cb0b9465f496d875225b24ffc0d5287527de0fc8c8093c71ddc99746718baa19c24f0c65b1b6124f621b893c93bb004c6d649cf884e2ca24e3c6291fe10cb6025832c933318dca32495d8d5e4dca33bc3d112b913ce2798676931f0f344f0498d8e3e2662458c1751ec907f620d81fc86df106c1b7446b8a7e11aa36fc6df116106e60ce81b886f70e9c1bd4977882a3d424b4c3d925a525761ef89ce91770c7c3ce4467882e3d721a3c54f0b010ace12e91a0846322ec331403b94ae07dc0fc82df00760d1c1fe94070e060034118844f03c508c61fe82df280e07dc0f9829f08ce031c4ae82b316e6008c0ee93d3164a1a2434d87b9136214c453583b304610ace16f8703001a10b400e802703ba075c0b6901112d20acc4c78a830a622a22159c977056627fc4be8531140d25de4db8ae50a622caa159c70302a6106c15986190c8a07144449233131a25dc53542b383ea26ac59780d71bde0acc86c498d8c8a07142988889131a48cc4bbc3f3100525a64c38a4b0a62294a4aec46705be07dc0f983fd053e031c01193d308aa0a4a216c1f703f21fd421683e288cf119c52f8217136e0bac59d446785be07dc0f983fd053e029ca0387030fa6271c4bb821705d627721a3c03b155e296c17389b083c71fcc85b403b8076295c1a381a5155e07d458181e3042e1fd47aa4347800a295c34b869103ea07dc00e81f305be0d1c58181e307fa2bbc3fa829f0ebe4d340eb8216868f00ec52b86970d1207d40fb801d03e6008c16f89cb0812501c14f80c70e6a1de416b82d5086a03c201dca57068e00ec00289e308120e941d681f903e629c4989813d06a500ee1a383a5087a00540fb81f300460b7c0d2846712d2100c911895d053e00ec53e4969875a29c2233c1f308cd0d1e21e81f3068e06944fb84678816119c4b449f7868e069421e80cd03cd0d1e34b868903ea07dc0f982df000a278c2049407053e031c39a83470ef20b521a3c2df0d2e1a2400289e30812501c0fb81f3053e031c39a83470e0610bc21a89f714da0fb45a149f7942a27fc4fb801f0c463cd446d4005800a26c2554cabb27712a3621b83e294fb26dc1798b3a94db07d4515891911b62ba45a692330c46491248cc9191455295e16f8736947718948d549bb9e3606ba19bc3a706260cda3b3c767137629121a3c1f503ee0d1a511c40b08cd239652980db15e9157e2af80db01b227d22afca4f01ae28020f1c42905fe3c6a002c55f0fe6001420588e524d2078c22b8f1a91cb113c51188e50abe20f2511c00508161ca4185940691cb001420589570abe288c21688e4944700142058957144528ce2928a9c91cb30240f04005800a115c4728a238abe0792472c00511ca302421a8785061d23960f3855f905a288c2af8c0914662cd421a842f086e2aa420882f30892236491589671612239457f4a338abe302451984311046104451d8b47166a42245084a3b93ea298452b80f7149d28ce2af8823144610f460481d90875288e4188aae94170d341db49bb884227e24c0c407125525a600a802305be25a44c08f130195157e4118831105a1fcc00a81f703f2008c0ef819f0abe0324065840b1e260f8c16f8411086a278c57f89bb07d6111c46c8967158a149c59f49bb8a4e2aaa2afc831155e20b44b489e307d626ec2af8b349377208c5a3497587d630024b4c1f703e60b7c4b4898108160a7a4b4c1f703e6100414f81ae91cb29fc1198a0a8ecf29144c98aab13f2422455b473f8c32348a1a4c0cd16550d1e21b8766852707e40f9840306a507a643e891d1a8103360f489e3019a2d0c149834703ea07e40f983490e7e29f447283c507361f7c4dd48e583e61cfc4b48a23152e23944138a8c92d30fac2098969159a275a1a4caa903ea07e40f98a7d078a2dac1cd87df16ba29b416f8a3a868f2d0c0f489e30d120054013869b16950a4e5a181e913c61a2400a80270d362d2c5a180cd12ba278a066c3a503d2278c3448015004e1a6c06687b9028248d458d8292819b0334a0a4293852604bc58a40cd93c607a41d2819f0d221a240fb869b03f20d1c5a387f50872255c413833d157a0d2458c8a41246a03344db4347874a106459e812f11b621f45a189b1074a25d445c8403068e0d2491a8a3296bb104c20c8ed502d22a5a4ddc9bb1a390a4e20b8419082628545a68293152907063cf81c096971ee40a0923516352c661d28403166a239451e4a6f887a20da536c62707d6111c5668e7a94cb18846724a2191b20b7c223495d880629f20f4c9e303d22d0c4ae8a2112ae209c3138b3514ca28f42018a7111920bcc4d84a658c4e306c4d84a2192ae0eb45388403147a209c59a88b5136125764138027003a05bc21e8a2112ba0e946038a6492bb189c1f58a11082e25746b38a6e944307dc0f98a6d09f6) (ReplayFast.packedGroup 6 0x225e2928e689127287409e8317080a0ec4809835302ea24ac04d889306de018a449c3170762404c42d8022888710643f8825b07d2110a448c25d078e0c741508ac5009a008a443c42f04420b5448c83d7074a2e42430c6350162161a3fec8871fc51bc622e845f1199069e1f3812921fe069a2f7c6311e5e490409289630ffa508a1b6c5cd0de20db44b185ef11ae064a407c3a9075636023b3c62d10151d466cf8e770f4a3a6a39bc2fd04e11c8e16880991e491b7e2138303099252bc11083d70f82203c16a44c1898216fa35ac72b12f50bde18e82f68d3b1154072469b8b2216348b54697831240d2348c96704650cc68b591710b1a45b2100c331112e0802344c6b50dee009a002c005162519d60028d70835300140d445ff800a27f22afc005189d11ae0028fdc889b00147e04017800a005a216c0051581103e0028ac2873700145434373800a291a1b7c00506e50d2600286de85bb00144f94293800a228210bc005145107e600289c483ef001423541f5800a257a0f9c00510c107360028910835f001448040ef800a1c8a066c00511fd02c6002889080770014490402b800a1d42013c0050d39008e002802a803b2b7430482da802b05f40c39042800b005400e873703ee07e400283fd280e1c0c006842d089e078c3c08834800b001400a81e6800b00740f981f70e6e102414f9407000a1e042af4015800a007439b80150046077410b4023955e008c00a801d0e6e033450d840906de501c38188270076009c5a6403b807602c4923840e816349143118ade804f26dc50a82dd14ed008e00a803b003a1cdc0fb81f903e6488c20187030e56009c1d2802306b61e7c2ff844911b648cc9908b428047007439b801503e607dc911872b24ba008c9e9402783ee007439b925d00464f4c1494015803a1cdc13586910d1207d400a80270d3607cc077855f0162095c37784ab039a1ee40a0839b07fa1134a038f0913760d2427c84e5035d07360fa81f3003a02c412b873701de157c06685fe8163007439b80ef0abe033405881cd0bff0ed4557455f803a1a5c3448409018e3baa0e6c6890d361ee400e80ef0cea12ac058873704d600540138023019603340a084e50c562abc1fe844d280e26ec27c81af8c16161c2ff40ef803a1cdc0fb81f301dd02c600e87370d221a240fb81f30dde134c26880b101df06bc14f8409073502c63488689003a07cc37784ab0e6e1a5c0fb80b101de073439a948081df1a2434d87b9003a1cdc1358015004e13940638ad30bfd02c63488689003a07cc37784ab00761cdc135869703ee1a6c91182930e6a06c427280cd155e076c07280ef0abe439405890fc8abf157c4d1897d01be261a2ffc6890d361ee400a8027028207cc4e48f27225e02c48a541af803a07dc0f993f5035d17f675692dc88a74c2c9169218857f104ca3a401d857e0c1400e440f889250041d68a78803b115c00e8005107d007622b8005106e0afc3fa8437003a115c00285fd07370334557401d800a2d0c002845707361fd40fc8691057e10dc344869b033a03a41f281f70046007400a8a4903b228f459a8457057e26c420783b714222abc1d28709086e07d40fb81f914fa29c42f3814d245e0e8c06a88172929103e5578a1103ea07e420b8a7114a251d40a688d90bce4dbc9158766873703344e58a251556264c45a8ab2857f115c002840f106e0b7c00282bf081e0e6c22985ff08ae264c5558527153917fe50d88930bfe26dc52f8a15152a035c41dd21902a63bfa2ffca1b11260fb422388d9245617fc2f3876794224c2c54745ff87da111c46d9233019a348c3818b29018e2cd44688ade88a70afc22b93c912ae10240f3439b88ae114c1cd81e688a7115c15f840f033a10243b3839b000a20ea1cdc40f057e00141cd84530bfe077c0ce8409106e1d9e3fa843324d10e6e002839b03b617fe50d8aae873707d400e802703f217fc219839a8bff103c0028ef3081e001406684570ecd17f60ce840924d1103e18582be86df031c3958b28869317f42ff9268857f115c15f800505be0d241b78a33000a4db416f82bf06920dbc2af840f101a27e432285251d6a293a1a4c2bf000a0b7c1a4836f936e264c4be898725ba23649158b1a86930c3c15f800506920dba207ced5088e2364915896716122f1c77189f486df1a5c34886890d36289452089f11d6e209c5214349861e0afc002834916562a9c1fb8a068693209c52d8349156628545a6936d17950d261b78ed513a223649158b0910823f8450042bf857e0d2422b830f132628945228aa7153a21044138ab686df2adc4208a9c86930afc1a4845714650d2622b8992857f2864002834905be286c52992dd11b222b451b825b082a26ac018843d061e007401180f315ea23944208b2f0872255c0ff82bf081e1cf41b792d51499286e0ec80cc86930d240ec8b2a94333ce44d849f992fa27e421e830f000a4db450c8a010a4a209c50349f194363f844f8436f8fde00149b682df03f23cf45178a6114324b7412d80d711b22c841b78a96945f00740fa802703f228bc1cdc39b07321f7c0b74a2f912628ba503ca53140e2bd43278eb4945f4db422388d90abe2d1c5828a4f150a280451787ef04b60dba5a3d36d088e23649158a7f0a4a209c5034b3f8c9e036498e4b2592ce48ac3288b250389)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12a636e84a8932b19d4402499387d6402a254d2990952264603d81fe931333ec1b7498388661f5c40f497f8aa23aea3e7ca4d0a9619740ff87cf0b7125f63ef893c92f3105478543bf875a0efa4abc65b039a07524a5cc1124890cde92c83368bdf51f42f788d8921302f40618022919b1abc3568a88910f524c27f41318c6a059c0e680b10261141e1f686190a0e279a43ac49d125519f631a854b0cf9214641781e48de3152c31a86f10f66352409e8a1d27b2161a402c6590a9610e40e68a4d03aa4adc3e7c5bf0bae2192378c63b0a961ecc09e867d8bae160a33dc93d107d188e2a981610266516a2f7c2211649000e00189b30a4a2c022b3c7591f39000e0018b268a83137401341c1a46621f427d81c12481144e3298b1889431ecc931400380062b1c4d98521160111ee045861288bf12842518681001e121a22cc487138d007636e937a80170bcc78240038006002c00e845f08b225fc5018527105a283222cc0030016007422f81d912f220b422c445f942e07644f4445993be149c4e9413188f60d4200ec9b3001600745a28823169100760058b45003a0fac4168b3705e64884580400b801619ec2ed85c102622c42005c0030a8226cc289801d1366189c2f786530016000c22c845f14262d24588812b1f4621fc43e890911b6159c3d28a730872274400f8a5d15221f7c74f83171c7a05a416883a28bdf000c2a08b1d0bde2c442e381308bdf26cc289c00b08ba2b8428d899d104e2c2a22ec4750bde1e7c75494930e063b6c986400b8a26192422e86230cf62c440cc81a500151176289801d0006150432487ef08be11740cc86270bea21ec7d484fb05222b8409280a71661144e58e85130c4619ec0cc81a51622002c3268b008cf7000c2a046238006189c30f89d903b22812289c0030a26189c2a04513901a007421e87fb106e000c2898541942607644f24513883233946418513074a0eac51f8a731522080c80789a3161d144e20c83ed198207044eb401d8a26076c00e800312fd144e4ca801d803a20ac558445b8f3e200c3818ea88263189c22c845f02562b64267401d803a076c0018a12803b04c40018ab5157227ec54f801d0c9a116c28d8a9a88b7189c22f845d0fde06642fa887b09ca0fe431382910356029c092812b139104c64188ab0803b07644e640038006208c00e8b0b003a26f400e80030a4e20b45a0401d800620c4098801d132904c600e89a5026247f44b9885514a21d046f7845d08b619444b788510a26037c00e81531312260c7d0899082630074001882d135d0076001882d1602149c59b400b8fde117c22e85f510f6133c4f24003968a26ac4c989ab000607744db89e4800726ac0018ee503361fbc558801d0de2188c22e845f1d72105c1f6800b13762bdc91583ad11b2111c4d982ed15c22c4453988eb147d002e0aa819b0fde0074378862308ba117c75c923307da2b84588800b1639007620b83ed0cda222446d81c7038a111c4e28183036211642a0801d0262430a2a0c45b218e04c607f89b2803b0b7c26289ff1365002e23a89c70f3e06c43ff870326f1000e4d589b70fde066c22f845d00062ae4212800b119a222454f8ad51329002e4e6862f0cda188c30f8a9b1546269c78a895925662a92001c9ab000619b40df801d0016077a00ec4170fde066c22f845d0bea233446c8889138a00740e2400b8c3e2c44311862f082e26ac001866d0016223c0e28361029a00744e288d912ce201478a89a914fe2bc200ec45908b6060c0bf914f228e131481e400b882e0fb44d5897111c2111c00f8b49284a2d2416f866d0e7a2b84548801d1d8e031c4438703014e28fc4bb8a5c800726dc3f7866d033619f4005800308be19ec22e81250a8225f44dd8889111648ac44792331d721bc442788d912e2188c4d383ed082e007c57b868f031204c44ab887512961f3c9068b48934f273455189c9153611d416d80c70b0a1824513879f15ba0fdc774497d8a8226dc21e883303ba25f44ef8def0e82274a2a0c9b70cda05f40bc817b136211540be817902f605540a681250a822ac43f7866d0336117c22e83ed1456236446d89670bea3ae430a8623134e201422c845b1e2a11d416d89db23de41cc2a780bd018601d401149a7a456269a2a0c17b02aa053409287ef0cda066c22f845d0a823ae4378862313920fb451588d9245619b44b389cb134f2c5c5768ad5134d272e763880595d62b5c402920c93932a8c7638a9a8a8305ec0aa814d024a25ac46d89c515722a942a084ed0ca604b43e0938f154527161f68a2a8a8327342a08a68936f1fbc336819b08be117431383f90bea233443d88d912b2222427d8f8f0a12200498581250f3e26dc4dd815502f628ac5519235154926ee6e181c5082e2ae24dbc125136e370c53d8025153126de0be817902f611544d8c45908b647848ee84c520d526ae4d5864f160126ae4d98827105626ac5568527153d26ae41389ab01b22c024d5d31d166d268e1738a5c933b268c4d58adb0a4e26724d5c51b0a3226ba4d1cad115f214cc4d249938c9e194458549878e0e2dea4bec9cd105627b24afc79f0d81255e22f845b02aa165a495c65b0f1d24861fd933e9233246406d80d7192d24666a880d918dd24460d89271028d24063cf945c91ff0b7421648e5842e0752450d48d06b5) (ReplayFast.packedGroup 6 0xc644a4c8d92456328c20b894893a7176c7544949994629fc72b4917904e0fb462f8d09082e0bcc22388d9245629fc67b47d3939602b44998bed0fa6342c0ec891705da500474949278c3e49123e9cbed104e07643e9491791b621f445c8c468fa7279c623476f8832500434782ed199626ac62f45fd93f2317a1b8ccd70562317a18cc7d3088d02b65f689cb12660d8c056876f06e210f448b81df085e0dc41f6819f1f3a1cf4623831905be0bcc2fe872b131e3a4c64189e90c9a27ec68745fd87da395474784190c9a320c40a8d0f1b3225ac1d2840313a50c66313819f11920c6429f8d8d1b3a10643268aa0863317f431388c907da111c73d88db0f3e21f47d184fb024a249c6cc8403249e0c5c18c492787da28144fe808b249e36349108d9c922f2fb44e5893306c602b43b78371087a077c4ff873d1266272c1b180ad0ede25245f6837107da245c1798a130a7e249c3138cf11b1a36745068d72924f31246188a0d183d245e4e58363015a27fc39e89330ede25245f6837107da111c46c8967122e14fc50a862719e236344938d9c942b31244938c30942739546e28e8f141b0eac503c64d1a1d27fe49989cb06c602b43b78bed06e210f40ef893313960d8c056876f12922fb41b883ed086a281c16f927d13fe311c11c8aa8940f272c1b180ad086a24cc3b7894917da0dc41f68917088e0c0446d927d04722aec62349498832104c6e44917939624cc3b78a6e8f4f1a84348c7a7129219fa1b8c3ed056607644688a07088e2364915896706e21cf4348891714fe509472c49a98fee4b921b8cf9d03b2234415983ed140e111c46c8967245623443488371122f32941198c929097097417e894e8683067420480c71b220f8c1a082a68edf2fb44138e570a4e3a32056c933015a272c1b1884b17da10f43b781df0602212c468825d17da06742048ca3122e23644e2868f13fe3a4c4d48d9a922f48ac53f83711cb210bc48b476f91a20fb43b78a0785e63a3c65082b114073e846e948d18832105c652484b904e2fb4503876f0fa7105c651476f87da111c46c88db245648cc34888d11c4a29fc64446919caa29fc65040ad86c624cc5f689cb015a209c0ec8435033e311c2fe862719e227a428d8e328bfb106474940ad93960d8c0ec84351266212c12e8bed0bfa0b7c179876f1c623a3c62280ad19061f4c6cc87031e3117f62fe8a030832500478288d91c621a44712484b83b22fb44258a0785e63a32425c7f5033e097462386271192212c20989fb0892236c43e8fa91b0e2cf46db49fb93fe493c6cd484b9e0a38ca3b7c2df05e60b4c7188e8f188a088405684191b8a0eac51d45fd9852311459d8c488bcf179c42543638ede24cc4e589fb1aba281c5f68827141a0b9c4e885fd11b20d8c6524a07940e357249ac935119d281e5f6882703b2274446c88db12ce21f45038fa3142627f472b85930a42385a509ce730b263922503cc490b2630c24fdc76f12660fb44e58bed13f6281c6ad8d4d249a31aa506ce591fc2324a503cbed13f60b9c72b85fd194527ee4fd8d5c940b39249108e7293f72fb40ec8c4713a2236c43e84fb024a189ca0680a71f460b9c20a8e7b0f3e348c381862b0a0639bc33694368edf24cc4e58a0513f5000e001876e925f000c49748cf8006233a33fc0030cfd210e00188429093000c424484580062112502ca0517da0fb45038d471c4a1054173844711b2259c2c988271c69281e5f689791ab928165f68a071aba274446c922b1946035c4138a04940f2fb450381d90a3630c24ffc3ab1b8d27ee49989cb17da27ec4ff8e8d141a0fb4179844711b648cc4688e3294230a2c1ad4a0d882e105463549fb97da27ec5f6844b1c6527fe4ff81d9188927fe4ff83ed05e6111c46d923311a2281e0ec8c2893ff10540ec8c1293f738c44bc8d5a9267272c4fd8df1106624ca4fccd0d15aa33da4efd1ed27d124ce4e589ff12663a3441581db17da22d44fc89df18bd27e665182c11d25277e45a89df01ee3432499cbed13fe272c0ed80f510561d944998ca313f2281444484550cda21f4887911b031213ea502cbc71abe4c2472c437186e2447c56a8dba86e337241b88e5894073a3c2258e349403096c171828493ff272c4198c4513962fb45008c05186203dc4ff4a0183b6272a4ffc82b189114fe21a819f0e56100c12e83010a7e2b8c607898f018a07cc7988ce893fb176c22e49fb939607746f849f981ae03646a649f58e56031c77b42b386020aca4f9c31d042d0c660ba835a841b0c0412e8409086a067c29f8c0f041a07cc16c8ce902663cc418c860b272527c60638fd0912b0b9c20a825b112a12924f6c41519e127a61808d8d080607dc101871921ed277e4ef8c3093cf342c45a8e8c93cb11d42f1943693bf395445a8cf693b7303c56449d987562e9a22dc45b1001274e18b84d8939b14ec87641fd87ee07f24e5ce8917da149472b41fd84b607f24e4c42503361fc45f580d704b618743e08ff2937b03d486d49bb83ea22424dbc40304060c5c51a484b88320ba490f884a9367236c00f41738e5e0b7208ec11d02e526c620c83e90b260b8490f417380fa05ca4d7c79503e60b624d5c31707622e424d4c25d085e493c6ec8c0f131e08bc0fa49a784ba0bf475e49a5826a0b6a4d1c25d054d267621383af1e81)) (q (ReplayFast.packedGroup 6 0x21d2559c5cd1ab10d061a08ab18a4a286a51ec2f305ce35a2509c80f147927be0b5816300451c8e101830b24450d0633081e5142627bc1a08083101e0e9432c84090cc220fc555830b147a3a7c3ef8e3d02d21c8a51ec3ad1aed0d064f780830cc220fc1a087df14790d06330808313de20fc1a08a3d947a28321a0c08313de0edc330883f06822832391ceb3073e0f5c39182a4947b29343bf8659127a18e40638d91147a28fc0b081fe86831f6c3ea84390fea031c6c882b3068228fc12f81ff12ae16a4022930e955b0eac6df49ef810627bc555919b14190d0653c83409427284c5564aaf8efe0a92556cd811bfe0db46f64aa79b0237fc3d28dec94272a9c5094aab8e321c9433a8aa98ef22932553c661018e20fc3958fe2954b40542df4aa38cea16fa550cbdf04773e645ce4083810608ec28bc51717a91da6204819d07c63d7c12e876890eb18d43118ee1143a294c43a89168a2f145c5ef4a9f97f61e945d64a9d86a24dc433e4a9b8b9a2f92548cbe117520db45ec489987ae2262542c6e9004d29e6398871f004d24d649a80228983186430b8be68477198411d84c11de1285e15980f487131f843ec83888ad306742f2856909be02c2371c1c903c913fe12e82fd053d0bde18589f08477031c330823a839f364409985eb081206740e7423d8e66498c95882a6839f01ec0e787bf181d020e33082f70106031c11dcef10e663f8c41e41cf8bd6364406386390812067403d83730f7e137c54782a70e621c7c013849b0116072e27f823d0a05020e33081e514f208ec0e582f70c462a1406081cf1de202ec01181b10406285c3d581e50cb607541e884090106127c41d8f172445020e0f2865b03aa0f3c1a987ab07a238f42dd92070106093c9999222839f08ec33081e505ee188c54280bb0182008c32d81cb033a073c03d85bb0b6e182c2a88ef1142e1ec496c83170fc22af211dc66103ca0bdc3118a8501760304011865b039606c453c84090bca127437181d5079e0f447788a170f56080c1a9808d010608ac11d883b24451b8e77882f70cc2285c53c81e5039e17940ce87b10f561fcc29d85250a6238a439486e30f0a3dac55e4a85950a11947784a8594f2198454285e505ee2a4477881e5039e06743f98a17068a1eac3d88abd0dc620f254cc53b152f14942988e28950b19840f281cb05ee188c54881cf150a3bc254ac7bf00f616ea542c19d0cc21fcc50b8a85068a1eac3d8807b157a1b442dd4a919de219840f2865b039607541e882f70c4629e42048a1725623b62547c1752591072e33081e505ee188c0b381cb14a63bc4542c19d150a1192543c167039a1efc0524a858272285c3df834503c5294e05d8a5294f3198417b86f1107121d62a5887521210bde3308a7905ed29f629b85251c250bde33082f71071239621a88e4947b10240de814700a2011450a8a3f04dd0db6096836c946b14947334a29881206740b08167039607240e683910f7e02ec97642f785ee28d2512c5251cd50bde17b84b18bae4fb217bc63b0cc207942048a25037a285c41e8a29017603040e6863b0fe6196c204819d0a964adc49587af0f5212c40dc86dd004e1f9421a825d06020bdc7af4a258c7619840f28409033a06c451e8a17107a289451484b18fe6196c2a592b712561ea430986dd0fca00ac71e84e1096128f63308a3d03c928fe4f38fef147d29ee008814694f3130441c4a77a9e22632539c47f291129a60b381c9039a24d63df932689833644063863903ca196c399926314be279c534883d126a29dc53985e50a061824260850094ef537c9088e03007638f463a928894e7196c4f085b925be3e1a534cd9103ca297c39980c702c2298696f850094bf498c3f98d910c72196c0ce854b09ea15d430984df09ba0734058802b093e24aa51ec16102d2067451e84f502ce1efc0e584090392073405d80a50c1e0f8ca488a1694bb152c32d892b0b7e17043e082fa94b718d42a58409033a01ec07980a10c261fdc0ba808b26b6175c24d81f5265929460b381610f7e2942529c0c1039929460b08409039a051c05d81bd0bf60292513c25d05fa289a527d2a910ca49f2523c0c1148b01142324a43828e008c05d84649483279c51fd42d028d28f63308a35107128ee18e8398946f15443ce4a358cc228a40f24a338042154c1574a29942e20f431d865b033a1ca41858a2904c2097c2719311145f23343de4a298812067415082a5040e02ec3de869309c64c42513c40923b1245e05d8916944b1ca45624a1b8b9a393a50cc31d03c5285e54487291079285612e8301053d284e29285311bb9283629285311c5528162928d9293ff127426a452f97aa14bc5fa49fd893a16da4fdc3a9193d27e603d802290ef080c7e9887706b127a6101925d0546201c76549e78036003c0a349a5a67a3a224a4c0ad139620b44a48e8c92d311d42ed84d492932fb42938e56823b04741694935a4c6288c35e825d033e10d40f183810f2a07cc4c68026922f030401148d18a9e269241dc72f0e3a009a3e9c42f27210a0e1f6828314551e661c9879918d90dc635083708edf1a14a2945fd92d20f8a1b8c93527cd0d8e43e92248633105c41d40ad9d2202b41b1893317da272c3e9831911a20dc4176894917650dc61f68d0d06e21dbc46c922b0bf90c661f6891705da) (q (ReplayFast.packedGroup 6 0x2411f830907fa05a47f78e5f072e20d43b28733131a2bc403c885b073e1bac4fb439782d2196c74f87df1d660e7c1eb807915ca11aa004c23f0bca002455181e080130c240b4867d106a1ccc7818008847f03d4184857316362534667844f07fa196c0eb8fef028608fc2638397106a498c43b94df1dae16fc3758aae872f196c227830907fa0e5c12b86e70dd6080c5298aec847f2cdc41a926310ee380c54a823e966f196c1cb82570dce1bac1018aaf14a616e22b9c5e50ae52cd696685be854b1e04372839d05492cc603b81c90f024bda551c1d701e915ce57a894d0b76091612286d10b4915a63188b2f14f6022c2a58d91286a15cc2b480c10a0201d441a8731154529ee2a58b2914f60242597c65913d63d9a11fc23f29392cae3c082a2965301240228580854f0a9c3b14a7b80e201d43c74227963a20d493187331e062a7c11387e114f600aa593c6e700552c9631987d90fc220ec2d2880b072609840154b218612003c10293ef04ad2b0e79f85a493d30c243998f0324c638f42278b0b03c236444f488690546537c5618207162d2c7632c8e9f0fbe2c7454f8226963b3c0c36793c096370c24007820509f92c6618481d71b224dfc951936700fa46e21cec3d704c20e7458bc7d9004d22ee2a888ba89fb095c37392a6844f0e7c113839c80130c2441a92630c6e1ccc91f84fd0c12180c58785bf0fc20022113c31d044e16a258ac537162714947074af5a52a2bd2588c39f073a1b5411c83d7063e20ec1504b0fa5522bd23c1c39f073a08dc3c14b01810619845848a0d06121cac7818b0106121cac137824d05452c2e0628b009613149429d8e62960b06c4566c16315992c0605f80c715a52be695385a495eb1b4c2d248bb8fb222ea2d2c5a504ad1ace12b86b328252bc63df846a942725ec50982a095db2abc2df4ab595da035c55a4aed9936036c6394aeb8042004c7f789568ac315848e94697a68a4cdc0c5869695c341840c1904295bf07240f04adb88aa020a56cc25d09fe334499382051eae008a56bc1a1257d2b4e0f0844f12ad2b460f081c9256d2b26037946e958f061486a46b9854a1ae414f4ac3828e2a7c7804ac1935229e255cc60b1f620f8a55bc023122e029255ac0d91aad2abe2a88fb11ebe009a555c0db01ae3262550c313025245524cfc99f032528de0668a3691db17e44764a9f82d6058c2d44a978f42512a546c413082a2e32543cb7115422ff253dc765131924a6201892894a7205c5294a738f6a29ca53bc54b0b6a01fc9c74a698da616ea52fc6370735296e90e89d094a7263433a4a3185ce28c2528c6c11e8a18f2523cb570a3a2d624bec65912f928fe30d8617184519f63ef867c8ac344d42b091c68b4b1acc37741738b4a05ca514c25d16291e0e1eb8782942701349a9487590ea2fa249aca9f17c921d65b18bb11d2e2ffa3fec3ed07d62d823bfc1a123311b8e3de87930b69020e04193868b5324d42d1c0bf004514465a88b5b02522eaa27ac6450c822db2153c261054904463fa825d1519030606387330a01020e33081e50222198404180c1033a1fd432c854b0c6a184c27a840908722aac15388eb1dc2287443a80bb0bae138c3418f5f090e161c1858f6a854f020c0608111054e1f7c32c8439155620840ce87f50a9618d430984f51452144453b8ab48a23102452d84b104ba0c0416a82390541044633081e501820444330883f14be14ba060c66103ca020c0608511054e20847558aab0ff914460888083018220840e7cbfb17ca0db45d640c18cc207943308083018207fc0e781110a5d073e6c8883f039e269c51f40c18222020c33080c1153614440f2459f8efe2932288caab02d2294c44d8fe30a2216a4153451182d20d041db82a70b664784886881723d214445ef42a78ef62932060c66103ca044404186590fea06743308161142603042d4859f149a20fc31d85a329e20a9c0e7852e854f051c00884e3134e498c09cd4df0ec50306509816702d2294c0b0808308720444204819d0cc214d406086e30faa1f6c52381390f7e2a3c153883b107d291e204819d27aa3d7c33a88cd107d1b8e529816127d61b8c543804500a61352060c1610cb21fd40ce85ad0b66126c526883f0c76184ca788763134e030453d84e29427294c3308465107d19f60b985ba847b14ec29b8fd682e7293443281fe822319840f28083022205cc52f867c82e719840f28ab1010604440b98821047a2a62434c71d101f4844544423d9042031c6c889a724c628fca6f921103fe38f43b18a5106820edc5268a470b524c3a0b9c661101e0792060c6230cb205cc0608a5311c905ce204819d0872097460787f510d218ec232823d113205cc526480f810604440e7867d8a76208454b44b18df63fea11ec7d50fb620ec1cd88991ebd073e31184390c76196420480c71b221ccc93185eb14d208f43d881ff04c2073c33a8aa48223198408881e48683284c40741118812020c32c8341087212c40ce87f50a9618d430984f50cc220fc55b8a290142201427187df0d063d7c9b993d50cfa0442514caab087210240ff895714a628a412f8aaf1499296e204854b033a296c7f780a1039216fc9668f5f09c52ade0418341033a1fd432c854b0c6a184c27a8a7709be201455ac6e90ce9203e4078daa8963198447581e50962) (ReplayFast.packedGroup 6 0x3e456c80bf039a19f2146c631033e152c17f825d07fa2abc26f8af51f7a2012145c08300120bfc34e808300120504146882505162a64931921129be1d7c7ce428b95360bfc12e828b1d7a14ba146c141039d0a2ea388bf517fa190c331891b123a259c43e8bdf067e2e8c5db8a0916a509162b4897a847f20045dd422d969e3e645ac422b97422dd406f8be2826748cc09941d3a456074c5b840c1844e2dc2004c0c1010600244148141150d050e7cc8bde8183198404183fd00120c3421581d7018211543768e3d02d2196c0cf808b15922bac72f8143255201e4a7387bf0725050e374839f15da1acc3f0832b03ea0a944c68ec915e1030600486ed0282020c00481431052075c5fe80c128e208ac0e4949f14b908ae04180090856196c56d814115d607540b3830d04562c842d4852884574fa40488205165508a62a58a77258216d2060c41f0181050e0a180830012198422a81e104521e047f181b1125108a60a08009010620bc0e74143810600240a0842b15d620bc18683fd08aa075c3c081cf1fc624a417c8f2d0285089e5ce80df17bd074e5ce930917bd04ce44f83628183108c5c64057922e06c4a3c40098106198454c8057018204cc07a830907fa0ecc004808f00de3fbc1cb89eb15e104ce06080571532020c33080f50012333c047806f089e0c241fe865b15563fbc0798af1013227ac14f925d0d7208fc146400981ea115400440c180ae2a640418661018203d418483fd084e0ecc0e4800900de08a40484009848a0022060c0c11592015a060c0571532020c184866108aa030403c86d515f10306227845506122b0c12b85a5106a080c931857329bd015e54c805701060c241d984270cc22c7411389e91069015e58181d31532020c330808f011a16a42a98021089e2c2c5698aeb1b2204cc951813500ae27ac41a8a891c06030459785be8183131406040578cb21bac52980570b7d074e54c8b03010619840e9830908aa2c6c1168765131a27ac41a9263164e0a2c1018a5f045613f2145d2630516537c953801915a50a2e93183091b223af412f828b045602c4a6f428ba54e00ac4f3422d889e0c241fe8659128a08ac3758239045a2a8a0e9ca991606020c330830907fa11542278b1b04ae05d410386e7054e1d944f58835131a498c01580271dae1e54552828b03a60f8c12f8ad28517127426185a90a020a2c7ab4aa58c6e031c58c8b0d23062a92586c4c301810a9e18483fd054d2c0e0a08534960301c4a7342a794a6325458582a6958719645614aed8fb23e92116c22d0ec52b9646686ee955701bc5c74a99828214ba527d10102064182509c7451d4528368478107205926ee0a98dd29373398c6b4874d1d4520262e88d4289332aac6a980d918e109863668498845b098477340b7845a26ec05b83e28e3b09747de825d11ee088c16e8f570b5115a6062842904ba0ff46678b0b03c227cc1f14141941a020c0a086610ad227ac17f825d07fa0a8411c8a0d0106050417f825d0cc215a44f5894f08520ff4150897b018a115458580e503c2072432d89c1042e2b5c7ab867d160623dc0f9467d906a498c35e87bd0c7a293c93d94e68bff0bfc4dc822d0bfd0e7622a81d71c7a05a438e839d03ea19f21cec22f07391c7617f825d07fa284a157c8090e3a0aba2b4c0830282198432c8a990ad23a7c3ef875d109710a417f825d07fa11546678ae51352078453c894e8ad32a6404188290fea050421482ff04ba0ff43308455199e03940888ab915da078442586391b22031c38f8aaf01f22b5c9ea891109be325436080b10ad2088c3594aed81060ff43308ccf0282097421482ff08aa039455c8a990cb22b640e48aed192a2bd647b8a5295db196440b85bf0b72131c5274ad988520bfc1fe92ff161607540b38ad895cb38f40b482d1073d2a660418829153127ae39589ea93770c7c11789ba95a308b44dc4aaf8fea2c3235cc3fd00f6126c3df82a70d722a8e4c68675192911862a58460952b149473142a7a7820a9a43bc6591d3d1e462a881ea8f071a1493b467d907620d20a0cb01028203d211fc94d15722cd20a0c661199e2c040a0806f0106113c56d830907fa072433e823f1592023c7f780f30f7e2bc404c89a903ea1f843c1467d960207240418661199e0504037844f15b60c241fe823f04523fbc07987bf15e20e5c04c829f135220d411b883b073b1f841cf4229840a010c14f82a307ae3acc1cc883504521cbc1ce423f9602072432d8661199e05040378083089e0c241fe8ac9011e3fbc07987bf15e2026414f925d15720a3496685b9098e16fa0a0c66101062b6c580823f02821bb458a4141828215ce07a8245999e152c18483fd0cb6075c0e482450bae1b0456885b70f221b747f78e5f00f629e45784245848a19f458794e6828303d42a5830907fa196c0eb81c90ae6175c2db8ad100f63fbc72f8af10f7e4d4c92e81411c16130c2c245738392196c667844f06120ff4122867d162215ca33ec08b0fbe2c9441a45738f9e20d2122caf5048a539a11fcb0101062b6c3308a0d001215cc376823e8ae7285c0f0423f87fa0c24004872b047e2cc478186e91fde2bc403c885b0d660e7c4c689f6847f002411f86ed0bc908fe4a6830900121cac781882907fa03d432d8fef15e201ec2dd85b70dca15443f2400981ea)))) (q (q (ReplayFast.packedGroup 6 0x11c60219374872f0e54a3685f30a820e5c47088d708e2185c39fc5251c9d11c62928a1b0a7611c473188211cd517ce6a48a1d0e06029c4bb85418a4a33f2239c61b0c2e30fa1cac47328da0e5400480ad080a2fec30c851715ea1504475891d17722f9448387a2872b4cd420a8bfb17be2e1c30c864105c2145c1ca93030f3e2a6ca0e86c122b914c667f94db187111cea368473109618fc00482e7082a225c30c83ed0a764c0c292853121da4cf470a89f51c5511ce17384150cc211cc4e5863f112e18641f6873f072a4c0c29285310e061e7c2e0933d1c2a3aa47154473932e0b9c20a843d033e198428b865b112e1fbc1f689d10e7e0e5446c88db11c21c0c3cf88a911ae14945a48a1b08e617cc31c8405033e39ac67e87f50872096c465831107c634a428180a7036222825a4c54b1dc2287431e808b1f95265e29282e70cc22d244e5851716960b9c44983270c320fb44e8899711b6170470a8b4da466116a193c3271ba92d2629282e70a2e2d245a5ca1b132e39a25a4c65b0a4a0b9c20a843d033e19842a58ee1143a18f40458fcb0f3e0e547344ac598b2347ca6d8bfe8faf148c5f1478b8f1607c4321881503261d2c3484541875618fc20983ed0c322b1219ac7dd0fae03bc2a0427386260fbc46d827311820cd220dc67705a90cce189841b066509ce3f788d911b6232c9198272968f189ca3a4b458e063d0a2a0c50125c611fc2a04b43878e467a5a0c053090d201e4038e88802b4d0c00a9121030240d24d2cf0f13491cbe39787af15110cee1f3833b08892cf637d87a0967700ac3554b378a962aba595c26524fd201e2e58e188a0b4bbc282442d8cba1c6c3968b2b085a0b74403912c966b140428184811663137c01141c5838a48ac46c947c965f21f446d947c96571c6c39681f8964f0eb492d8b0c8283103431d935d02810be617c9308874f0e9c19a497f8cea25fa2c1c6290b050a661fc8298964b0b841d3831308850cee92c833a964307e440f4a398b6e16ec2a8935914712c76205872f0d5e202a58dc40b0e5e2bfa50cc25d085e286258cd2a905ad2ade36984d4938b0e944e248d5833a102408846a988062ada100c6a904010c9e2e48643083e1f2c19385e905f51f1e22b92ac864f0ca40ab83268ea71fc4211945111aa1f0c3e387529623098c0114b0d875a0f9c22042f9a45a0be2585c37303792c0e0ab815518ed2be63cf892e81070c042188409033e09740414af785d20b9c5fb4af58c7e3812561c19d02220c745614af187622daa36dc2f119b9065e0cb87630db6273a576c15702aa2da20c8c125027604d40c8814d11c903961da80e495b72a845ce4ad9a5022d7a569c26314892b162e482308a53088413882d71022099429447a3862e0ec4101835325f61e8a561ca27042e1ae23a9c7530cfd2ae63e58bb8956f080c27f498f97ca22467d18b5e81770c5c1d8901306de1322041c08313521c940fa81f324a5020e180825d086210240ce8ac50542263c05d808307c60b4c0768890956b13ac81343278f960c9a555c1d716e12a961948bb8954711548b848bda79a36aa212c42511792a8621088bc9533106420b8c90951f1d046f7497d92fa20fa4ecc41713b12a1e5ea80f71c5517d62a285f494bb0eac5dc4a098962282427146df87661b7a39cc6f70e712046182875710211c3e631870f195d2916217933e9413099416a49e982ea020a4ebcde906da378a4adc70f1d49220e0cc88832999251643e8ae684231ed409f82108e0f1c1c3858c668bf741840bf91bc84572ad411545a78f7e2ada0d3c3ad034d02d601780b48a6b18242fd423d847a14d20b9c5a702e524be1f88aa0869f0d3c547489988062262494c5c31b6924862138920913f0fa49fd46998b8e1a621bec41f06f90e361c692a4909700244a44737898a518235cc25d0e6d15f6217857c81cb0bfc07240038d42000a35ac3eb13ad1a7637a81a88cfb105c57b45fb8bf63fb22ffc6c7125d07de18281f686fb055c1be457387ea34aa2afc4030abd15c62058729101515a630c85688a5f173430b852e8ad30fb411845178a2e38ac2928bd48a5f0eb41f382308a2f14c428b4529805613f63bc8a888857080c55d439d8b9a30fa099c40302650e5e20a82e117650e4e2e6884c86c704ac6be42f987d2256a152cd190e0e347a146cbdd17261d0c5f1426799be34ea122c4e104cd084e97c8a4c839f02dca2f4141842601440268464816f010c522408384ba02da004c08300120bfc34e8661010605040048245051a0a9417f83fd04ba1cac15089c10d6a0314417882908522ff40e782f90ae20b446ec8b7085f3152c0cf865b042e0f8c1908ad7262a3f2a152cb0b0d690a360a0851685172ae455742458106002417f869d0516198417c88350fe6020c004828d048a05040f082a50bfd0be614680830012198432c8e9f0fbe1d744258a98848b10a412e83fd033e075c4d482a7106a0e743f9873304890a9e0b487df0f9d0a36041800905fe0974330828d15320a9c41a8ebd03c10a9e54c828d0516020c00486610c62152c21482ff04ba0ff422a8ccf03c204445578d9109be510407c80b10d1a1b047b782230b490a9606a8bf517fa2dc49148bde851b0a2c041800908520bfc12e83fd0cc2067c32d8a99051a20d44f581e324c625ec87b8f030f52) (q (ReplayFast.packedGroup 6 0x26521a4c5d70c7a0a3c31142e58a9610d47e7816102ce196c0cf85d705ca1b041478a730fa21eb401383491a89188e09b80228c2b297c396802686870d0ca184587923a21f47278c3715ce33f2298c2d324ea49cc36c8676884b4e1410f436180fe12a20b7c32501be19844a4851702de079a147c54b19d908b60cb8a3517f1065e29d87d682df10d431185eb042e24dc4ab414b936a412206fc0df0b0e09d405485170b920fec2c586610f9610840aa8aa10bd2186430d814b0f820d842138317075e08b457989cf23520d4c7e2807d02ea05bc01081a114c610943d98197106a31544758694832f20a42138197103e180c1478c530a4630e2147ca1d051e2b7411e4425875e0c5c1fd8425104a20bc35244258c2a31046c8842486c31f2c550861906c220bc4148327864e3a9a1b0caa10c32145c2c586610e221d4c412853108420d8444789711542186c2c58b0718ad1d4e750853b17f51c462108361111e25c455086170c323a0c4128e7d15163a1234ac829075e0c5c1fd819d143a04f477680bd230a05d449082690d16500c11c89ce8a6304f450e8d490f66115427cc71b09f20a4c2c286e70bc510960de8f0d0d2643d215cd389057108b609284210c7e162c55081550bd21a540a583a50f8252c499192e08457198499e85df22cd089e41780ac81bf252406f8808838f294470740df8b0e09d405481c7015209d44148517105e089c298878b0c32037ca0e863d14a204f41168b6281bf10843228cb90cc6037c212822a8a63145c41780090c8a3cdc444887d0e22186429b85311f32388c3a38ac48a6314c47088747827a18f2388c6451e6e22249198517105e002433093570a4a14dc2e087c30a9618f4a0b8e1112023382113c275105220bc3a98711044d037e2108cb901be52145da422784ea108454d822719711c4641788290ea62ac49ab46a591321c4435241c79142071c54946a58e8e1a945fe8f990b9a2f62352c53b0b9a1a92450c66103c21bc40e388999132185c352852317b24b4472948998e8e220e55888a08e8f10849ab8cb901be08ac14689d485cb18f41a286c0838f145c33081e1038e04f431e823c838f209417281c68e1b52145bc42e58c321084172870d19720e565588a9a85cb14ec1ca41c7801210843228747038e48ac48d81931cfe39441728d06908752cc013480981521f2e5b887c58a4a32623e1c13d03c11e3664b853b16d91e2e5f08f9917fd1d2e3a58e508ea7186430b867f0e973e64743474781be035c5f047118c36185c6218f99185d1c3648c80df17b91a967268f991d011a4630d8617187919fe30c86171ca1183e4df8b6f0a462db22f9c7c50d2109d669380a904ea161a212c99d123509d628b866103c217cc4178c711ada186413a8cc3109620a42128d6e84eb20bc6b686190c8a0fdc3078d33062e0ebc13a891b12b2064ca2e8ef51ab109d62138275105235ba307c61914ce521444485c110122d3455945f393622e722c3d0ef015302a42b9c5f317390e1e346838686471e6c19140a981520e5a254c4a9219e29322a4c6090a9107c610593a8815302a427d81f08a9318c44f2858689f720a426dcb09132d0e562918bde832f065c37e892086ff14941b8cc2f29b233d20f8c395035502a6054839503e20a065af8525186d07c60eb81ab9782049e2928de6822b183c49640a9872a02a428b81150a4a2ff42c9897111ae1904291866103262fd441788991779045628b852517fa1d342c9897111ae108c30d866115ea242c4e58bfb15362944a0e40a98a2e0e540d580a9105e379a054ce6b09ca198405485c91096272c08a812717c217342e88bd903df29445e4412784b60fd421186430fe21dac30d94db01560b8c441887b110221f42b981f112ce22ac48e8813015e0a04361878d0e8e1a9442189310e221e2c790411599fe17342e8875319e902a621186430fe21dac30d81991216514433187470e96247443e9233022a212c0f789a117c22dfc1fc8377133e0a4427d88010e1a02a409387890cfe233c2a484db25b507be321861b0cc62474919887d034a536429883f910021e240f741158c36108c485874b0e8e51443b587c306e22f8408a81ee86e3190c3b594d91cd207be321861b0cc62474919890b0fe206641fc8377100207bc1b841ab9cd606ac1bf85cd0b9217445a587b312921b0470741ab9cd6108c33081ab0f9617342e485d113962af45a5cbd90a76393255ecabd0a762f7a55ece6514a238323e5c6430c36242ca6c828c835739ac330837f0b9a17242e8884b139606ac67f875394a233821bfc4230c36242c3a18abc8357340c29d8b80822b108c3f8825b07ea186c0cc837f121651441bb891b123a24943a387cb0e1a232c43e81ef0ea604540d54945815a18fc5e2837f29b224744a28be6932b120423f89949133101c44c4b4982be018a583cb071ba60ca46224a13942639aa12fc25f264d2af63a68e6291331ecc355883c872b0e5444c8b9c936314ec6b44899872a17ce2928d52872f28145d64395872a2eb45028395872e0e5421e85f31132265e5ef852317e92266410889891432a6c378915c91332f7c5c389b117f91e8e29d852518690e5e1cb8395087a17ce330946d0be6145c3f9819f0e66498c0638d91107a1eac3d894cb1132197479f8abc8be751b428b87292335) (ReplayFast.packedGroup 6 0x1ac27a84c116e2198c65c870d123a10749198dd31c3a2eea035c10b06aa427201cc4ab0bf652cc381835d0072099427a84c116e2198c65c891d077210749198803177500e68359081209241e4813905121061b14035803915960252132c107217e05fc84e423f82fe4182113c26505861a04a1785a4827f065c06686590cc202ec0f085eb0c72079422a882507f60c9406f84370fea24dc11f8659064a037c21b80bb0cc20b5c169875b102e09641eb8227027e023403a8b00827f02ec0118373157e51e480081bd0f3e05340fd80a7027d089e40b86590d661bac2fd855112fe16e43cf814d0c1e07c43228226832f033432c86610176078431c81e5199e0c9406f85e5032e0b0c11182d1257a4bd42ce8aae85871bac132c3fb086e1fd418187d107c619d404f8c94832f033432c8661017607842f581e508aa20941fd832501be10dc3fa8937032e08fe11182cb06e62a047fb92f4832f198405d832501be179406681e508aa209416b881709a60c9406f80cd086e0b4c12c82d70eb619842f286590176095c37584cd098e17ec4f181fb0aa225fc28085bf0f3e029c0a6813f8c1e191409f8197044f13043319397123a0ee420e9233047d065e08285250cfe4a7a09fc645027e13043868663272e24741dc92ca827f149429d867f290a374a066c0bb0cc2079422b866114b2033409f80bb064a037c0f08ccf0bd61a94973836a819b115c330883514b20c9406f842901760ed40f08ccf0bd6065c1118225059a24dc3968abf04ca03320cbc0bb027e2524330832501be07842f58ccf106a18dc52c87e702e2197c99e85df08520fec0cb829300de01ec1134293a5ce008c95e82630bf9089e74c80bb04120d5408685bd0525065e05d813f1292198419280df0fce05c499e85df085214c474c832501be0b5c05d82c302aa055c1138b68827f115c33088350696220c19280df017604fc3308835069606740cb82cd88520fec97582d1044a303c7588614832f04fc1a5832501be198452c88350c6e17ac05d92e7033a10a41fd819700de008c9a6809104c606f460783e3068a2ba438d85fa832f0c9406f813f0cc229641a5819d0bd602ec41a863725ce0dac44d83b501aa10a412b82cd05aa3ac41eb8263004601ec1a187c106aa183c30e929f032e185c74043438b7617943738a370bf50b3621483fb059a1b3c1f192af06850dae21483fb075e4e0c5888a4486ab0d543c681531ba614ec5da43558a4a148c4dd8b6e869702ec871413f864a037c33080bb03c224dc2f583b5106a10a41fd813f15d22afc1b58223197a0b5a09fc661106a0c9406f87b10f5604fc1a582d7044a19da09fc661106a1eac3d880bb064a037c0f08a59085204fc165c2cb04462922161c0bb0e7a0a4e14982c3032e148c6f78b6c85872dbc6f78bf8852726fc292853b1bde399a113cdd305e2316a108c317148a05d41aa41f784ba1c8c38c81f684134214824859520f107c6a1c8a4e82df17e480a413f85ae0b4c3678676816b412486f80b521390476408840503e20b4c16c87550f421ed414940bb8a2e136c19280df060a02ec08e8893062e05bc2c5832501be19840f3845509920724113411d8176136c19280df02de162c330813f03ce17ac50e811d042e528c031413f886a20a422a87e7269e034c0e48063042e04fc108820903e63f4c16a822501de210a0f8c3d703e219da069c3fb0ef60d2c16b83d704ca1b549f080268177136c19280df086a198406980eb01da02ec18382c30fd61cb40f340bb864a037c06980eb09b202ec19280df01a610d407680eb09b217ac33081d709b6067c2028a810fa2085c0e483730246155431c81d102de162c1cd8839127a3cfc3f4439b8e4e1b941cd44d9864a037c069866103ce115426d882f07f605bc29f8435033e1dec26c82c9044a303c07794b304860caa26cc63f0b164cf462086630b0e247419280df05aa0f5c2928b5f09b21d4a069c0d3064a037c26d8305064a037c0b7858b0cc2136c08ec405086a075c08e81ff10721aac3d887ab03e60b644088676823b075c49b85eb080a10d40cf836f023a1f442fb82d700fa0dcc675824106a517de3ac87570ef2297c41c40d38cc2136c19280df01a60c1c0f340d389b60c9406f853f02de10d406981d50bee180c2c5863f0cc2079c4178711267a310433185250b0d1c4699e8c410cc62474919887d16be1c4405385030e062dec3a940d382de18fc2c5933d09b619840f3882f1882198c22a832501be0fec29f8435044e0474541858701a60d5c3cf933d1882198c48e92330a4a2d7c9208753928a2e22396c5eb14911a962be822124a20b5a2fdc6e70dd6009a298d2970a620b5a28ec19f1ef50d762fd916686070f5c18d82dd05a90b96046823c844f0c0c1da83fb062e32ec110827105ae098c9828988823b0f5c08e416f82de136c113851d0a2e196c0b7832501be136c1838435033e0b9407580ed0692022c63084dd076a07240318217027e08241ae8fd30f6a1eb40f98fe7004d0b9628b851d0c6205bc26d832501be0fec32d8435033e0b940458c6109be13744ab813f09024a4c3da87ad1022009a28ec16f09b600240eb88290d4a149428e86ed17991c46148945717111a961ca882f1882161c33186431cd51a5632d817326f61b7493746238a96067c3188aaf09ba))) (q (ReplayFast.packedGroup 6 0x2e740a1822b0013000c0048396876b27bc2dc43af907643da1d3cbaf1b163ea460c425f84be0264857439b8c8a064a1bbc6171252151c2e1856486e730dc6a9861b13d9064626e86748013002441084da817b4854188811480130dcc149836d06ee064427d8661001200e44be83a70a2e00241da83ad0cba18640ce87f50cc2152c63084df0736175c4d681ff01da0ebc3cf898b017900261b683b50a2e18e40ce8009074f1cfc5f2400980120eb432e83f30c32145c19287f5054e31841d384df088a252c31188db0e0648cc400879f0a022584949419186ee1974149836d07e618641b9851709f61fd433089490c7e172457a891b123a247c492890d246621e442a880310021c0c3cf83b5075a0d5c22483b900721f040c88be50a760bb473e82b31a09064631c819d0322152430985450a9e16640a688e50186140a1dccd59173a28f41768cc313ea36446a181251c110ed627d81aa875f152c31188608737067c32c87f518c2188ca49839b25350e9e20a9348873704943cf850686ef13ec877437389f64e1a1b5cf9d044211321b4c25d05fe0ff44bd83dd15810d9630c8ada85f30be45ce4363860249f21aec35d06c50d161a28e0086bb04a40968c2286af0eb420a856886ab1be4407434f8c622cd21a5c40915850d162c588bc84cf331413342cb8d7e0b2a1a1c3e7074d0cde99e89a48657068450c4327833e28a2191c2751a49037e19280de86070484191425f817e097a17dc2d10e390abe3f982ae85cb24440a242cd8c6a2a72165c3d70f310b0e0d08a3284030b84221403d807a0802152c541170d0a4e44b8bfa84cb14ec5b8423f847e4d7c13e90a8847f469c58f91ce844f190c113423d866e104c7ef42318e12391a115cbe30a462fe2113c419046108462fa829881cb03947cd420b851a1d343a08b9a8397379c69c884119b9065e2928e52823b0ca490e8984822b184408a40e985c62722072d22d08cd034e1528cf2819b26ac5dc40bb8cc614ec348406b83462b4a031c3050d0d00e632e867a800702ec33081e500060c9407280de8007000c28b40258cc22142001c0630696000c2e485d112920e5409e863d16265072001c34b0bd601ac30c8039064a037c18380030c8a198c48d891d246603341d783c1060e0ebc4148317033a0fec68e8bfd28ba1e7c012821113ba06c41ef826300460dac91b807104dd033603580030c32521405ecbb9016b14946df4003869617ac0ce8039064a037c183842907f6000c18b83af0fa202d450e8eed017a1eb4264832b01a627bc97440b5807220a405d8cb300720c9406f830700060ebc18b834b0bd60674035861907f602ec33086430cc624749198c6516e251743cf8025042227741ef826300460dac91b89ef21ae02562ef81f0800700e405d8095000615640358619064a02ec3218663123a48cc6328a0f18fa0fdca2e841f06ee326448582fb0d421c143a485f2800700e405d8003012b20a4659400380d6186401c832501be13943b580bb0556190c5b88663123a48cc64e8c65141e31f41fb945d083e0ddc48582fb0e0a1b0c001893b0a4a1d3a035c039105e0d2c03585c90b9a02544a487471d0501ae01c806b069602d41d7832501be0c1c18b85eb0852033450e8eed017a15f426487ad0f8205344f7811d1292035494f85e925f9033601c806b069602d4322882f064a037c06681930cc62f9c292867e819b0ebc1838829105e246c1e08ea6816b20a441780b51d0604f419389490c7a387c29b8bfa816b185c2e6882f290a225c5dd40958ba2387a035c039105e02ec65840638cc202ec0f240398a2e0c9406f80390cc202ec0f28ccf03c2287409e8a5907f610a422a845700d620d404a80bd0bd6018c05a823c80c7008c9a6806306ca05c205ac2230dce1bac18180e90f5a3bb204ac6310a9619645578fcb09ba1ed43d6867505ba3252035ca1d027a35243d986f109f100e605d86612792033419280df0cc2333c05d81e508aa0fec41281e10bd601ac1ca803880d710dc18b836521d208842be8af104c6005c7fb4039817600e40b889490cc2177c0f085eb0c7203340f2882507f6333c19280df086e025406a80b50446089497594f7269a276c0358e98816b02ec973866103ca0fec667832501be10dc3fa80b500de008c149826310360b5205ac0bb0cc2079422a88251292035405a81710bbe0fec667832501be10dc3fa82570c0e082c18187d107c6086c04f819724f619842ef80bb02e2065c75585fb0f0e072c086906b20ae4204824908320fe0da435085fe839719842ef91bd047e08aa0cbce99021a082205ac4c116e2055494f4095817600e40b8866103c217ac06681e508aa20941fd832501be24dc04a8223150202d204ac6610176078419280df126e00e40b885eb019a079422a882507f610dc16983d7012a0b9405ac02306e62afc09187931e19025619280df019a0b5c01c80bb02e2252433085df03c206940f28455104a0fec27286b3095602540d880fd016a04fe0aa8b70812b0c9406f80cd086e0b4c1eb863f01760d5c3cf860f03e21304331870d123624749159233078651745dd4039819a19642c58661017607842f5863903ca115441283fb199e0c9406f84370fea065c09f80d51136089c11192eb05a24d3495e8c0f07c606f42d5834f068a072c121803880d7) (q (ReplayFast.packedGroup 6 0x7a4056851714a207ba0d5c00918ad065e20f864312ce20546288741186d064e0c98643028605744178197016a1e8a0cbc0b516bd02ee00480b518ad009605a8025188202ec3218663123a21f494080b5187e009405a80bb109a315208ec19f085e09741fe897b07c6031405f831d042e2b4401140bb804a02ec00480b510ea050c32081971cd902ee05a800918860db462c4025816a064c3218025023a212c05d83e7075a089c30b837f28e102ee0c98643004a04740a1884b016a06ac30b8a3f28e23074417841f0d2202ec48d896711660dc20d5c15d105e064c3218025028602d462886430cc6246c4b380b518420cfc61b411d835607a408e84190c8602d42978c1c835707a432180b50356246c4b38329184106ae05a892918462d6c41780ba804b064c32180b50cc2050c91e80248287186c4318662804b050c0c98643016a06ac51f9471105e02ec48d8967004906ae0a181930c86198c48d896702ba20bc012c643016a00944a48c511a621b7c0b48264828707a405a815d08e6145c2c581ab105e02d40a2819316be162c05a86610bbe30fc3218663123a241c05a8547025a050c2b18c51181a1e7c22b846905e215820d5c0b5004a0024330825d24c60bfca6f827128060ecc56f94ae832700240ae882f0459057605a9386817b438c05ac0bd016a000c50240bd816a000c5d640b58a2e009405e83ad0326071c0e5815d0c86106466a88d911b623844b3923311ae48343e080b50c3215a47fe8af50b821e7c4a492b70a96059c0589416816b06ac05a8896835702d45fd419786da065a05ac0250a2e06ac05e866102ba190c66a88d912ce48343e0819319c602d44a481af038e10d40e5865b12ae073407692c129cd02d628b81ab004a02f40ae8643075a0f9c687873d1d62064c0938ce319aa23644b3920d0f8210f4330896d03ca072c10e80b51549087621a836f045e45844f983a2832702f40ae864319aa238446b81930e7e02f40ae8cd511c2235c321819317c907be53e8bfc839703ac49b41c791fa02f20d5c0bd087a08aa093c40d167502f605e81ab1556075c3e240bd824e0fcc0ae836d0356009405e8307105e10a40e381cb0a4a393c30c85250a2e00946df9485055a14dc2e0895903dd072e0e38025017a06ac093815d07e60db4183842917ca186428b80251772521415685c1283a256422d41c7835605746988024824f02f40d58127105e225a093c1ab017a20bc5fd40bd824e2a5405e41278a7602f60d581d702ba00240128b710b7a37bc0a98d31177102be31e8ec30d8102a612e842f135207cc180825d085e26a41b1822f13d207d415040258ae602bc29280bd039620bc09380250b9202b42e88517072a30dc0e38e68804b049c012815d015e149405482018c8630dc0f494d9109633f20e5cb09015d049e01281d7017b02bc2928025015202f41b98de6817b08ac0ae80af0a4a145c01280a9039602f42e085c90ba225240938de707ce335446d923303df39a4707861908b5049e0d78e0e817b05740578025015202f42928643024e0d5c73440bd839608ac0ae80af0a4a145c2118643004a02a40cf87f3081a1c9c67186ab017a2524425865b0a9606bc63084dd09be00ac0e681ef07ce3354173930311b217b44b388130a6e1f0467092b70b7e2c9442e8575093e36bc566890883df049c05740bd8a2e08ac20687270396057405785250846190c3f88025015225b40f785370cc617b46f38e0f1b7e33544fa8add0862236c05e8cfc83df249442a8cd51bcd072e05785251436057405785250c86009405481cb0cfe09d433141cb8456057405785250a2e190c01280a9064a067c3f9840d0d561e7c90881ef1292212c0e581930cc633f46f185ed164a0eb46dc8201086238f41888f8a839702bc01280a902ba14940f7884b124a215466a81ca83df050c72740df914a0872057c15d004a02a405782b9105e037c28b864328e20a941b28af50cc62fb42e085d103de164c4b5887d24664a0452383df16c107be5ac81ef17c10d9648d891d12ce21f42c9928116b10a9632182a5250221ec43e8967123a164c0c98bd881bf037c15cc0250152057415c859317bd09d648d892512ce21542c98cd513ad02be1b2815d08460094054800904ea02bc4b5887d15b10d9601281d7001205742118025015209d405782b992e6215466a8bc0854b2d841b68b5a84eb1d34146422b801234d20aec2750455050e096837681bf075c012c0250f8a2dc4012d0e30ae605744258949028634fc44492330a2e009406f82751f3214dc15c8619054a51744af8e0e857309d47cc8e6884eb0024512425b80123a9a0a1c143045700245fe415d8456009413a8d3f057205747cc85371116213c44688af01ae108432285c9154205542f486190b2e096c68d42b980122a8430c8ea684b70b8c12d82b88457037c11582750a6e0d947cc851713ea383a1b2c0df0456002428b89f514f909d6012836517f5037e01280df072614946a5827506da35521c9c02501be14941c9839b0c32286c9ab439b80121d2a1c9cd3f2456246c1cd40df804a0ee406f83c104ea2e541c98b9e87833e6454843b980122fa45ff80df06da2ec2012c02504570ee411587c487732dc4115c22b077235a2115c22b078214949688e6287bf0fcc22d43c180123a8c1dcc53b0457) (ReplayFast.packedGroup 6 0x434a02ac457085e0ecc11085f9078e0f5c18e82d503c22b7c63f86d7102e03b410b8a2d08d617a43bd92730ebe49ec37d808f04ae015466480512512034c10745f995be17de1d984c88beb164c1b840a584c6539405282d324e649d459e45f39d4615dc6e945ef8d0a52922f6cea309da32b22f5c2d316560b5a2f4c77b10690a4e1498c0a8bcb42fc84d8181204517461db851088b3174422c45d38d8e509a2e8c9c700a648d22e6c6e5150914463dd81450a2224d48a145c98b9245dc8f0817f20f117262e4916b030241a22e4c1830316411a2e1ca5d17810e462ea867107221e3a26dc3ab075a136a22dc3e50846116c4fd84d88b7b102488345ab85ce0dc2191c32305ce0f922d2c12b07f500a61f58029146116764cc87a911fd1666398847726f1165e34d91e48b0f10cc5904575878a3ed22b9cd530e8235ba012c025004d084631387ef0332236410888da8adf10647cb45698a96154c0a3452386de3c0401144f9809e461a1f0d1af23ee0adc8884345917a0d146f943cb832e075c1cd43978d5e1eda118c68107c1083e107912722de0614825420f841e45040bc906c841f05fc0bd903e8297083c0a5818b031240ca107d04522da061c89140d392f6083c162883110560e5c06983cb0e1608c21e5c95b1c810e5e39e82c503ba03540ed83970bc21c1c6018c5d116a323a1cbc5e10e1e322a107c20f106213e41e5870b0a45055e0aa815718f50db628d82a0858b4da41cb851b06d9025641f8a4d033e10cc206809f012a0b142b4409583fe20fc2068a4d0eb61d740cf84330fea292c1f1826306de02dc46682dd004a025204fc40d149a067c219809f0ad326a446682dc8acf10c471e8aeb148115961fe830d1f59158e14083ad07be1586018837e8a93134402484888007000c61d45478006201a2a2c0031ac1150600187508a7b000c596453b800648ea29bc0031ddd14c60018cb68a5f000c6b24525800614f2291c00317dd145e0018e9a8a0f000c71344fb800638e227cc00317a113d600185d289b7000c6ba44d9800636a2260c0031b9d12c60018dd0894f000c71644738006370222dc0031bd511360018e76888b000c73c4443800631e2211c0031bf110860018ccc87f7000c6ca43e5800635fa1efc0031b3d0f760018da0879b000c6d143cb80062e0a1e0c00319b10eee0018cf88773000c66d43b5800634021d3c0031a210e760018c168737000c62643978006396a1cac0031c950e4e0018dbc8703000c6f2437f80062fc21bbc0031a9d0dce0018d3686e3000c6b1436d800638da1b1c0031d290d760018d8e8543000c72e429d800632a214bc0031a290a460018e18840f000c6c1420587ea0632075c78324f502a632884170756054c158930b07762412019c5db0b0900361108f9d05fa0034019820506ca10241fe83cd07ba097492e86b909620a5c075821706de2d0c14882070152051408d81d128c6079a102c20505210a5e0068f9d05fa00cc1b2840907fa077a148c329054502a636b856f159a0b743f140339f3a1de417e800d0546081421783dd04ba3e7401981f313520ff41c083070ace0c7c3b486b9096220e40ef82170cae1554335861280671c94615400d85fa1ae404c8033033a1024148800d15fe02a2148c033052210bc204825d033a26a47ce82dd0d5a2bfa148c033009b20dc0ee8834806709ac35c8f9d009a0ff4201829d052e0bf411092f104ae0db401983a507ca029c1ae82a105222aec44288db12ca11241b1898705e62f521b1cbf51c7e146c73142a1854221f446d84491d420bcc5fd435d98a22d7c2998c2c8067309441f93530096013c97883cd079612c41108371106e0d7c32a875b05ba07e401986291bbd00ce1ae8aa70f760d8c8989153208244bc8ab86a30d9600ca1b8d3530096013c97886eb10ca0dc40948e611bb50dc66bd8ba50a3635e21b6c77b1f390a865e783a6809b1ae404c82fd04ba0db400682a1009a032a006c7030e4a0034054436d85fa3e7435c825d1d923d34194846a86cb0974846926686c7051455387bb22950d5e3ef83b4867f11d431e8117254615ec4ff42d983e619dc16c43298d5a50fa183c7f70ff2009a170c3c528ed0ae6185872b1e050ab603a84a6854b000c74e429385be3c8c13c827d2149050e0a186db1bf90a060018df684eb416c08490b084cb040c87d42018402096e0018cd2847b4dec58c422fa9460b5a116c003249108ae28691ba844f0414086902c8403000c5df8b8305c22e620f7c4090f7e245c14f41e980063b7a0e3c923004d06ae57b8b9e832f000c653419387ce08f20aec0031b99056e30f947482870bcc1768d16823b10642f74031800600c205ecab917f902ee001815a8107000c41688211bf5002631d8571010603e41934003800600241cb40b593820472004c0bb001202d428b85c9015a0e541498a51162a507205ac0b5050102ee0ae8009017620bc05e85c90a2e050c1ca928110fe230c584941d17722be436040bd816a0e740d585c91096145c6238c0d07de17446138c2106260ea40cb88bf015d02ee0ae882f02ba10043f980090b8202ec28b863702860e544cc854b017a067c0b4865b0c264e3c26e87e1162d050e4e68bec817717240044025805644b2004c0090c86050c00480b516be14941004009804a064c05d825b0012))))) (q (q (q (ReplayFast.packedGroup 6 0x96e757825b214e09e4864425b84ee09f48d240ef8f2203ba127c15d07520f7a10ec8390ff60022104c10301fe408a0f9c1050216423a0e8c7810a0106be0f592aa807b1e2401e4127833e184c05081d480e70e04012c7fb0ed60024218840d0c76067c2b086ab004a537c908807313ce05942328d91024e06bc245803b0f2a26a41d1822321e906be39393b6824f0594007801b242210c4206819f0c0623940ea8acf135228ba039c561081a1aac01294df0ff61dac004843110421fcc03986090c06137c0e89403024e11940d78ad7022e0c740ea83a3059203ca093c0c312120dbc09341d1804a01cc26f87fb0ed6002421885611c7a05a407981d1160a24220e8c40d0d564844a6f87270ff61dac00487f308ca06bc18e8ad705920e8c01d8500835f11943938a6080e71c9c20686ab0c76067c2b087f300e6196c3bf9311121238ec3de40738ac21034355921129be1fec3b580091042500c20686ab086218ec0cf87f30a3a01cc0ea86132622155c08d812108ca36441f183a3059243d2039c60100e62424093c1b1288501ce3938f66804b1c9c3fd876b001218ec671802502ca057c1b7890928650096093840d0d562084a2a81271292338c39387fb0ed60024218837f004a07543018add03ee151c2f18089035e51ac3fd876b00120dfc1048073073e0e8c12783d70a523af412d8e98835f128c0488208804b103435587af19c61ea439384310c76067c3f981af03a200940f980a1013214120f9c0f303e60872012c7af0f52009426e8322835f103435587af00f20e8c1eb86e5004a1deca344127881a1aac3fd876b0012067c3f98e3d02d2196c2a58c61035e0a3c26e8589024e119456687e1297a24221a1c0a113f10ce62028b0a8533113c22883e2835b18c431383f910fa48cc14c81ad16f618245a242ed89e2524a147c1691c7a24ac00e92b682cf3d347df4161833e19543fa85d518c205840b3828f16610a461d889b6840f106434788d912ce0eb43288a5709da081c33e423589020732116c3ab08320fb4453812f1a5a1ad42b7822d1a1d081e0a687c10a2625220fbcbcd067238841a18ddb046a309c1f581f71c363d6c70741f78686376c11a8c2707d60ce4710829103ee321432884fd1d6a350c1038ce7105a1cac70f86271c1e0e7456a80a7111248ac57188d905063612103c3430a6e376a0fbc235184e0ce471083431bb6106414881f719ce3394313857083ef07dc1a18ddb046a309c19c8e21052220b470f82071a8612147074207852220b470f83431bb60ce4710853f190636120fbc19f046a309c19c8e210686376c20c8e07040e25e47828d4305da10d40fb8ce6846b383c19c8e210522169470d80f7046916961488235067238841a18ddb09fa3e640728d430566339a1a1c291068620cc70d439d8672388464281ad11d22b521a1c291068620c470f434385220d0c0ed8c8486870ce47108bcd05224b446a1834305820e721a1c291179a339c45a839c86730ce41a1423583b23212103c3eb046a21f446d841900163d745188625132636cc67882071b4a3484663882d00190e760ee8c26831f171c095818f1f1d000e00185a5073914c637e8a9689fb13f470385310a66386a298c2910a62209c71045319c0e0a442988571905a387a29bc0e51c1d14c66348fe119ce3e846a144fd852236cc27e82f31c36209c4168e2115de387a27ec4530c9e383a242ca5b0b25106e137837e8703098c1bf4377890e2f5c2424343979a386c2938e0e8673209c1484327886e4a2a192d23f0d7600ec97784dd090d0c8e3188307004e03bc977921a83fb1fbc0fe4311902e0b5a180c0551c7908b63c486f30f921e9a106cda51d421e9473e41418ca2114a06dc34324b22612041c37105c60e9a004c37f0a2e106c1b180db0012020c31d8141104215c4298879f03ca0a04224803111be0edc439836d0622049423280a7021e05e418590fb0392458a0a0c28106da00c411683631042057413183130a6e2c3446f887311b6230446c88c5075a1034355879f032604940968465014e043c044817911f602ec22680af0521020e20d81e68013145c20d836303ce002414082ed074d00260f28009010608341ef408380620c8a004c3250c7615c43cf85630e520b7c092800903620a8c0fd85ab09b2020c1b98313067222fc4b385930701036e28b841b06c605040f3830103ca0b7c3948a8901aa0c9c2d580da864f288c12e8435064e1af44d7430186020db601883de8603079c0f28301024a0c966c8826286030c941db872915121e7c41085630622036c180800922650c4629b8b0d03260f9c46c84b1164e259c18883270bea0e4a0a0c517083605043c2836285b30a4429082a084c70db427d40db8702036c1b9414183ca0d8c4108141020a00c405d85630fce0edc8e1414183ce0d8c06a82630cb600c41bb803102821034100836305b2158c1db916309fa372c4b086ab226605e482d808d00ea539c3728ed689fb03fc85842d985b20d8a1bbc14106c6059c16cc3b727de0dda131c65b033e1fcc21a88111f9e059c0b081e7006218ec2068263119a1bb416c86930aa2184c27187270d56242442e4263881a1fcc13194e507c6524427e437784ae02dc43340d781ae03641bb441b86c60f1e4178516841f10dc16e841a81db01dc9b540d38202) (q (ReplayFast.packedGroup 6 0x2542261d07f096a47fa255c4bb097e47d2254c68308fe138a24cc3eb07d2303224bcab520fd018603091c70976418224ac9390b39124e094836c864720bc213832289231a4ca208f5e88df1eec00181450a82450a1b0c361132212a2220c33515510f9648481de8753137410d438f8a16143488743858c62221a1b9c37f04e20e6a1a6cb0d08820fb41ee41c783ea071a1a1c4db09b20ea41f2426d823e15ea082c105068609b42c88595222909b613690dc8687445c88e858f21c10cf60d8814a865b148c17a850685a3031c0ef41338266369214cc4b320f905de91a81770b05083651e8d3905d637f20f4c6290a961e3c1a1861281c707a41b182eb06e502ce10682f3154d019e0c0909880cb019402f8061097e418c35886d30dde13d43b5824120ca414c01a937b2055019602f86d30d3d018625f835b20b9017e25984bf20bd00d628786c700ca0adc4a0402f902e02ca000c067209a00048ad82990302463a000c0670532463c8268001231612f426a8299231e019c8268001231622c47b1807f030e062c8959189006a428c2748109005d00d608b804b065a008c04d833d070a50f2017c067209a0a648c78001231612f40c591890482460402f80350226019c8268299231e062c8c48187225600048c584bd006a216494686e108da11bc8ca85590d460d349e291908003019c8268299231e0e3c0008067209a042408184ab21450006261918d00ce41340308299231e061c0c5912b2312045c12091810d9a00bc47c800110be15641688112805f019c826806109261254286858b27ba4392000c067209a0a648c7818b231200bc8cb838b030e44ac08b806111e623d447c886f1226217c24b81130b1600040b893dd037e439428680e2805f0a648c78067209a061c8958857279e163401788f52146244c9d08559092d0e3e25b94c123190b4601793a12145019e1c784d100cd07de2dd894880cf462c168838f0532463c03390a303ee463424c849111ea244c24b85590aba44ac9d0873b21e51246168838f0532463c3be849122b61434255d4a321c912660fb918d0d9a090c8c041f789960e3a033c38f0996462c03390e505320e3c168918d0e76090c8c4918100da1b3424a88f9114a4eb4389891506be0aac4a6915a80cf13a405382d1071e428424c80670a1a12ac0fb42d1871e0b4424cc4cb23190b462c5803705320b448c7438f8532463ca3984b323190cbe3298c6085a3163c974915a82cf06c40b342998932463414c904d09a60b44256918b094a01242ea942f006d0b4614c904d09a612648c682d1095a462a168c299209a4eac994912b232a0b448c48359065e0f7a168c29904aa413214cc66d0932463425a86e70a7213348c5803500c20d8c1bf81030a66149c01890e50532124c478928d08de11b435186a70ab246449e29194853322c47b186c90d8a1b348cb91932302205c1689409107a1d841c786fd053112ae99884aa8a7312648c686ed0969131e0d8895489334e048ad84c727ee413425d817923164eac8954385870a0cf2198c331093247842ca91ea8933163c2cb4133911248ac09988d91389118e23184988a6f2f9c5738b608a5b0d6c835452b86b641fa1fcc94f03bd0fde1fc83f7181913d6358941288c713d4231920e8a5318a44874525847e12cc12d43ab8ca60eac3c744f58b1e16348bf44ab89561492236c4ab08d911be255846e892f12ac27a44958956125a249c4ab09291246255849083ef12ac2494087810e07da25ec4bd03ed148e29681f68a3f147c0fb45158a2a07da290c53903ed12ee25d81f6897f12fc0fb451d8b9607da282c5c503ed12de25b81f6896b12d40fb44b3896607da257c4af03ed12b625681f685f70bf417d439da5720e72214c4310a450d5e32c835686d310a41b444fd8d2a2f6a133c267171513b640b85e88723194c1c842cb87b20b2a228c63308a1019603285d286531ddc19444b9905a1582252c6b10a91114e411856085f710dc17d42af8e660aba203c0a114110eae31486530a26152c91a86dd0b024aec007832486b712e40fb40a98b9e07da04bcdfd012e3a841f689d90c9e398a04bcdfd0756054c0df84ed080e13f47518651223e48ac44788d912e2129468b8bf5172e17b42298def015231442bb82df147a1cf410a86f1134e376412e82d7040649741e7938b06b6025c91144a5a23e48ac46c83ab083a12945fa44fd90460d8a276cdfd1b4a0f9c1b1882305623a8a10ec21d1079128e74c858f0b1a45a224cd209240645e42dd85911291123e8b28e990b224732105c20b17e9022604481f685eb14840fb427591761f6498894d309be27ba132c05b01c105f60b78f670a0616e426e8b168297052c0be4227844e099482d417b82f609d2085c697021605ee08693ca82170434085818927b5042e085901c829705ec0a5420984120bd4847428d97820eb45d6420b84160a343a28ba081831264060448b8ae61d0c509417d829629b40be8181206d11463d4899a889f2b840c5817f22cd0f3629581f6825739f40958c5082f705ec0c1817f20790eee6d283ad1bf90a5e14b8f9907750e7694b941b05a50c3624781f684e320bc1b6827106e2145c53a887b12ce0a842c98829054909c618681a504ba015413843239976088402a85ea8593164c1e64277817a2fb210ec76b0439) (ReplayFast.packedGroup 6 0x115c2b080fb02124dac03e82688213077403383ff037a18d42ef40fb81b60ecc033808503ae06c41238227030a097a078c457021a036c0ee83b303ae034c01880850f8e061489081b104d2426411080fb1379036e08681d703ba019c01881710a7a093c3e340d388aa077403385df01121bb418481dd0ac20214069817f02f205ec05380c7021a036a069c30900ce075c0698171021a03c40c287c681a70c240d28067010a034c0c280f10212097c6c8800d128d042609a81b127ba09ba078c10d224204240d8909881a70c240ee81a506c6019c042822702f6031c0068371128e0bac8b1406783ba158403380f101a607740d285410f76115c08681032209034e03380d301e3175c04440d383ba00c40d287bb0a82075c069912913ce03c2069c45508ae04348e08185227501e603d92bc80cf077401884570112034c033808503ae0ecc03c827102165124134c26904ad042e1d98457010a07c40b5810b26c64d841108e8a84e3021403380d30112077422b803100f206940eb8245801a03d203cc1d700f2031c07a86e706d101e631c83ff03ae0ecc1228acd037a2424061807929690916122826980a2529a122c3b32892095a07ec08501fa062c122406783ba115c03341f1810a11540a5406783e2226c13481b10212043403390b484d30214086801484bf040c08690d081a7115c042845501a603f40d8869702022b1c9a340d388aa115c0c582450362034a122c0850e2a040450640d3810a061c0c580d30d2d07c6042841b03e206c4081810d030e43420e5ca270446008a0d2c831105e0d8c41281a507960a8407b82a483234bd40c885b0838b028404c928e8357154c78e4195970e2d1c5af418d83560b9c1798d6a82cf0f342684165847e139c677415f891626e20a2c4bf09660d6c83841398a161e0412285cc821f133493d40e7882e0712071c2a3170d02d653d851d17d9026e20e893e80e709f480f405587263e64258402585920d72001c025000620a402a40038702026c41f8073004a079c32e8003081a10b424a8ae8813701cc01281e70396000c31a8759060a533c69787d301620f5c1e481bd0392231c4844073800600940f3805500e607fc0b2815f07022424220834e80e70a04001802503ce01542b1837f112620841b882e7082a0d3446f887301aa01cc44a873d149a098c06a802500060dfc19a80a7021e1bb40444073800600940f3837f00aa0dc417382a707020d841d3802500060a9c4a4830b13ea031c2f183350392123a02ac37f00570d8c29382a0804b00940eb802b00e632ec02a882f09da533a039c07301ce0dfa039c0250056075c1b9402b8702009441a840101c60c2400186330136202c1d980b51e06097c3b2836f00e62634368802a81c700941bf883503ae038c19180e7854a0a841d3884106e1038e22b802481b742c40b391328137026c1d3802503ae0e6c1bf827113d60b141bf409b86fe00940eb839b01560fd4381809b110222ac500845706e232ec02a8221145a0b5a04fc0ab04d62bea04dc39b09260632012c2a503ce20f404d837105420dfc14084850a36145c01284fa81370a042b083df07ce158c41e82a10c9a08841828431140e15bc39e87c105aa533c1eb81c9074502569f4855a80e7531c214400381ce036c04d834b00e6000c1bf883f01c6205c04f8e3d066e0252071c56107be01cc073800306c60dfc41f856301360a04179844911ba21dc19b8533089a19744c18879025a065427d80891d6217ea04dc09b01c601cc1b1856101b6039c434865d028a04e44668586828b05141bf413980e6026c071856101b621a409c4145a4c64da2071c073000620fa04dc073000620fc07387f50ac2036c218819f081a09cc23280e307c6026c0a240e381b6000c073856300e61584187837f01c60c7413442738006039c06d856300e60dfc0718561081a0c3c3fa8431033e44a40a28ad707c609a61348273277a2932139c7df07060cdc8ac42698c76067c9088a890dea1bdc526887727be128a0a2c35504d1039e00180731079036e0f3800388ae075c1cd856106fe0db4001827305e2036c4a4833701ce113206dc07303ae051400180db0a2d0bc603983630ac215040eb814500060dfc06d83370bbe44d417582f1074e0dc402a86b881b70d8c41281d706fe0c042a2876522720bac1b8407380e6036c1cd8561000609ce3fd85411e5d036e0eb801e80e70f1c00fc1e703ca007c0398838803f20a40f2882906fe158400f88210a821eec06d897d0fbe159c2cf827305021434226427388460f74222852f025a0b9c89d40db9042145c2b083df12921a64226401f8ed600243fd856110520d0c1bf83b70a821eec2378fd5003e15843b580090ff620a422d401f8ed600243fd85410a1a11cc1ca83fb0826007c06d851b04e607ec25382f7076914361df83de8a171334a0945078b8e2f9227accab2161128e3fa865d0c25123e251848e8927124c1cd44e98c5650ca26dc5210a4638fa13fc27f19dd0dd61e2837489b33f1498b426198fa37546d58dbf167e374a036c06d04c1134e13f9020841b08345e08b9d05d22fd2059c0b31269134671f852317e9133637484cd0dd62fd417a8e62899b1bac089c51f0a422f7a02dc05b022512a65a085790d0212a400c92ba8437140494786f70435037e33c86cb01be))) (q (ReplayFast.packedGroup 6 0x15401c8025076e052c17e840929061acc11740798006194c317819d1e3a01e430940758ad216e202fd3e524cd00e602a82fd0006009401c8005081209740ec8083012a499c87b8b2304920b4c21b805f00ea433a04ac0830056102412684ff018e0ca2041c003081209740ec82d7164619ba02fc34100cd00e600180050072102412e81d90c5e0674329805f008a15a42db85b900ea4f5402b82fd053e499c0ba8a2d0c264af416b405f85fa000c204948303b218bc5918d910ca6001401c825d033a0b5c16992f9079e0f5421b80570c2601d42a8926d0b7500e6001840904ba07640b8826d0af60bf4329811725ce520c16b82d307aa06e2015c003000a10240ec862f033a1fcc4d3802b0106194c17e8055007209b42bd80710c26045ca41934d25f20b5a01cc003134e208c04182fd0ca602dc01c81cf285e28e201cc003016e023402f948b098a126c01c405f8006194c3f9862f00bd020e0018025076e0d04411882d03b225240b887e700c60bf403ec7e702e201f48b891c316060bcc0ab407d82e20d142f980b905e6458a015c055000600ac0028025076e0d044d3840910460764317819d00ce194c58e8a2705fa095c03e80830ce2152c36887e51dae11444a9876702da006415740838006194c204936729060a6c5448e030dc501f600186530356052c3c7814680cf25240b887e7066100ae001882d27861b4c001802b000a00944d3882303b2015451382fd076e0d0401c894902e21f9c303822700c702f457691708073000c3f9862f0ca6127401c805f90d20b0c52140398006194c3f9862f033a1cbc2a5845106a2184c01384e1016100ae001882d0da62b92002c039065610bc0ce825d03c610244d48f9d144e1ae417e8b1b000a00ac43481a88057000c1958a270d723e742048823105a1fcc0ce825d085e26a40159251073e092c36783ae800b000c204807727ba11ac5218005072101563368002808f136c0b38bd480830104a434039833a09742178409135200940068f9d056623dc16e8836806325a4001402b8006194c2ea81e8804b0774001c00306fd007e26686ee8013017c83084b52391000e00f80470006002401281971a620a92004c003032e00ac3b58009054200e4023853b14fe222443e8031073622e41d340318542011c29d8a7f11122304031802b0ed60024001801f006210f4033824f07be015449983f302ba0c4c60a851b025a13ec22680af05e9018e1528047803e20a40154003803e075c1cd836d037e018c313850910fe230c43d88c50ff6000c015882900720fdc018824f05420574152851b062624bc1be84fb0a82252405782d8804b00e4018801f08ae011c012800303ae0e6c127836d02520e9c22a809e804b00940cb406380561dac004835f0006018c03e40478072020a012c02b0ed6009400481bf01ea035c0cd801f08ae20a422a8371170a011c04a8f3705c607f487d4025806200ac00f8427105211541b88b851e6e223c4b88025012a0fbc07482a4812b00e414b4063803e06940f04039803e00e400181e10056109c22b80630766098c063826f057236444f891a1046e0f5c1cc8a9f21ad018e00f8039000607840d2802b142e091201cc01f005620a401c40558062093c00f858b0a7a05c405d87e7154500e6131802b0ed6002400f803100720f7c1f981e1049e1fbc22b8d9113e20acc8d0812503f60dc412c80470666066c0cb404780aa110a01cc01f0062093c015876b00121fbc0eb836d07360fc453a81990c4e0a940ae887b0576107c18981fb119609642b28380803f07942b1802b0ed6000c00487fb00620edc0238839003e079c31a80630a8e178c044906b0be229549fc93e9012a012454185bd0792161401c81fe80c71bb401540478ac600c400183b70fd600ac3b580090ff6007c2a5865b008e175c031843903ce18d405181ff0f9e049c49582cd00f602c2051c19f0a96196c31a861308720724098809d014607cc27a859f059a06cc7e3406380060872023c003043a067c015801f0a96196c00187eb03ce18d43098047036e06c429a817300c6226ca7387d5065a13742e64063813a10e40ff8957135a030c10940478ac600c400183b7008e08240f38063036600ac00f81350872067c2a5865b0062000c3f586350c26226c27e94e7259a1f6c3ea83e30dfe2a12031c0470056007c2b1803100060edc0f38635011206f4204806304021e1482d4063805600c41db8563060a05ea023c1e70056007c31a865b0a9600c400183b70ac617c452a8a7b002204ec02485bd012a21841e4803903fe018c4d682010b3e13d201cc5f1008e10e4015876b000600243fd8031076e158c56483050eb200e416a87c11c16085414983b908420dec1e0407d853a000c260406788ae019c0eb80ed02e2115403e8085029606c406980da81db01f404283b301e2062c0c280d3036207c434b810129464352069c1850316034c03e808501f606d4076844f020e427207dc0850d2e041c84a40f1876602140bd83b301b601f4033808503ae06c434b8101048e44340c390d281db01f403383ff03ae03f407681bc81b7034c03e80850f8e0cf408385e481a701f40ee8067010a075c0a6817f0a7a06041d98457067a4fc48de407d83ba019c0d280ad03ae01f40aa819680fb075c03380f101b6034c0ee80850766) (q (ReplayFast.packedGroup 6 0x11f43c2826f097e46d488c920b295a432a02ec059298245cc02e817922910176960946b0022016428084ab01ba131a008c08700b2001c954801123621b4ca3592c129824dec00c9113095601f427186fb00b9004622f80e902a2048c008800f25761814340848325de0432043cfe50d62103a02ed1f9056e1b1c081917300ba021c0bc80e12292024c9e990c480fb001c03e859a80b341d435886d301fe016424340ff8da61ac4768800728d64b04954937b001e4164818848902ae13c481480ff08fa024c0ac908682a312a4423414982760154902413b8292060c03f813b020251aa09dc183001e133409d848902a206020c1d2c1029304ec14c851d011212dc0c384bd17da45448f980fb029104ee2e082550a3a4fdc09d807103ed04ee04893f9009204ec25791e5031245420c0c35b20ed054625e8181298245d209dd1df030606248ba9435229902865568de680ef12cc2e4401781d2034c2a58613014201dc4f78325002e04ea00ec01d0201053e82884b523450386070814f02a21092070c1ed10922114451886d043e054c07041a580c64a6c59481170045011e3c0804682cb01540b281a909cd059602381a500aa19cc3c2824d02c9069602a8145259e011c3c281a4835319cc02a8497098612d427590c6834b14941518cee820b0bd428a8bd4816b03a40698a7a815305140e88043048601e428587850f02069405484ad016a0294a17809113be0934038837503a902d659182d706b647241d082b511a64452054c1450152142c3c287810a02010c121942f05ae12cc8e383e105524442054c949015247bc05e8063028a01e43c28781238a049c476850129260574a3f9455286a041405a40a9835202a48f741a9a3de0514129850b238a47c43b881a50f020d9a0d2c14501d223b4280848d0b6d02a6054851d1cdd05160a281a520e612b483c41a5896a12ec8f741a39bfa2fd471f8f0518a103960728d16807f47248d991e12346453c9009205007e238c10c402f81d21824a6986fb005e16da0b2c2a302c9027606480cf013a049a0cdc0e90b5e3aac1ac93f302fe4b5a0ccce2b1cd2398c2258c36832f126479d418b9c9e33f461b8a651bcd061628f82f517e905fe03181a324c905de2a5815c821f043c25d852c821f419c25f91dc803f007c0878a6880070714001417593a6000a0b9c4e9000505b610d800282cf522c00141618a52000a0aed4670005055e1978002828f07a4001413b82ee000a09ac161000504c61d58002825b081c00141278bba000a091c3770005043622c80028217166400140338066000a084c1c100050406289800281fb3b4c00140fb8ce2000a07cc9c7000503c691a800281db4a3c00140e98ca6000a06ec5d50005036e2ed800281af176400140d38c52000a061c82d000502f641380028177195400140b99046000a057c657000502960ec8002814720cc001409f9062000a04ac82b0005020e0ed800280fb19a400140798cce000a03ac62f0005019e316800280c718ac001405f864e000a02bc6d304790136001862b0d9e037490d876280573d640014005800a088c17e8a27005608e40f7402b80060014110802b009a015c41392070fee1a4c32982b30c5e0b0a02bc003009a194c015800504460884513840903b2015c02f9483122e154c2da86ed2551017e0018653254601d202bc003009a00ac41680050446289c20485d500be1eec7b98917028e520a026c02b000a10240268239142901360018005005601340ec822102e2088c0128409122e015c03183b70071018e1108171044a08dc87b81f50aaa0c849f2812280af000c416805700bf08940fa823921ed015e2aa83210f3a0a1c091404d8006209c9e84039a7ca052a015c003000a089411182fd0442289c012840904ba07640ce8341076e00ac02f804d0c12182c1f182cf0b4e154c08f85550fda00e2026c00303b2009417e802b000a08841128223144e018c3f3804d00060014015822103b2009451382fd0446089403192070fee1f9c32986930c5e015c2db92a302da364416140578056001411087e700be088c20485b300ae08e427f406380060edc1a0806302e24a8c0b6865300ce16d49e1883700061fcc6c886530c5e118443482c280cf01340014063800600e432985b90b7e17640488b0e80bf000c0158005044200941db8341044a088c17e840904ba0764317819d079e0f6c181838d00be2b5c9ea81cb122e0b94052851301424a5c332806680bf000c17e840903b2520c48b83210fca00e432985b9009b176400f4039929201f4031402b80060014110840903b206743fa843702220c0c1c6802b290600e4165804d254219b403c404d800619543fa81b88073000c32a87f503724bd2015c003005606742048111086e195441187f5000a088c17e822104ba2b5c9ea891706ca4bd2015c003033a10240888655000a088417d8d9127aa4bd2002c003000a00941db8055007200ac204825d03b218bc0ce82fd00be1bb40418d91029605c402692390516101c16940838006001401283b70072017c37682fd04ae05d42668a27081207649f29267000600940ec862f005601549f28005081209740ce8837247204442488ad701f21cd40a38475110d017e0018005004a0edc01c82fd0056102412e81d901061acc16a92390f02017a041c003000a) (ReplayFast.packedGroup 6 0x1544a485050ef60e82000c079007600ac2ac92f327ae503c05181df0392270c15c84a50b421b94374830701de014c128826f170e000403e405380f21564979802b27ae00ec05181df02d2017425c86e50dd20c1c4e180ef00a6003c009819b00aa03ea02ec0a3076e0d0408a403b81461564979940f0076137438b8156807701e401581df138615649eb8053281e12942d092f30dca1ba418385cd00ba0c6c098835306b20f1401d879303aa07ac2df8e5f00aa01cc4a48305020d04c601a82510ab2503c2d082f50f020154071405d80f2173401581df13861564a0784a50b424bcc37286e9060e04c41288241076e10c418f83a300ba1e5c02a8073129207ac083c15900121414071810720f104c603c802b03be15649eb8115068210c418f81d50992397a08ac55927ae014ca0784a5005604545a8913d096a40da08ac17b04120c1472f402b818600aa01fc03f02e1019603881a4803f10bc00f40618a96018200ec01d00c9037606e828e81f3034c59b40cd833e128a044c0db11a1021e06d82da80eb018c90d406b806a398a032c0dd02cd015e069857e807f036c19f403d875a0cea01bc0d3042100ae0a58010803f08842028af107620c5c035901313dd004600b8011017a2ff200bc0a516e1004600380250022078c5ce40118ca22f945e08bfb1d9e0fb45d689d90199001e02a8007014a005c4a480730a3a004483c84d9006a45dc17a813e8023004400380171292147400f873700c9007ea3580a88023005c4a4851d00e602f400380470022007ca3581650ef61e14126824304aa06c48f7858528aa00fa00fc07328d641e2008c01f002e01d402389490a3a02f4003855908d24b3c2b6856b005605940de873700221024813808720a100ae96780730e02013c34085ef005650bc1568037229e052401e92028057414481e9083007a04ea00fc017008e252428e801f00ae011c4a4851d08be059200fc15d027a06c427381ab1b11005e061801702ee03e40d8802a802f005c2a5801f00af06c40278160803f005c06184cd0056043200bc079033a152c05a808b000e00943c0801708fe120427b817d143a0d041db906b026e530400f401782ee06c40e840078f0201e40428089029e005c0ce808b02a24aa406e80750a9611ec26e80bd004a029400384cd0ef61e1496094c10452015c1c4813113ee170c21d813d0366045402e84bf04d646b48f4843f23790546042814f01ba022400b80750a96030c266810d005606c40c38580805701e406e8a1d12ba08a200bc0dd028a1b94266877b0f0a1e0400b815102f1005e03c80dd02ce152c015808b004a02940ce848109ee05f400b8a1d0b860edc0c1414f811202140528bed00e6147402a946b0ef61e143c080092402001c0d781d9222a285c1238b870b9209e4125814e835f1e040e7418f9d4e3a141488e971b4d04ce2e18be51c7a063c4a44123951e2f7a08bd22b11b22224141813281cb0394731406780ce1fcc2a581d701f103ae2bf80330a9e1c82059c4630166123a074cbb902a62dc203dd4c1258201ec08140cf83762f6c08140af80ea0ce2032c035289e2f6c840850f205d0186057817f0469006603080af033e014c954918729824b04a3586d327ae1ac40808083003201ec71e854b060e188c0d784f704de504c07585c3006a0774032824b097e46f2032c25700ca048a047c08f011a008a025c0cf23da035c074804b12c2152c018834914e6126c08b41e39f3200d20f0cb2f15cd05f603194330a0627bc0be87e129a505560aa80e683bb40ac2879064830700d41c7818323c5076ea558dd283b3143c01a404b8096516406441d78d6e02bc0cf861303d61ce20e7c15102c901ce4a4830d006901b69d6939900d9000602c84b5000209e4269400180e600020e5ca2b082e3bfa0b7c0c7037104de09b906881f703ec015940f02dd02ee05d93a4816f00140ef4045808a11e40218a6b016e36441d48500838b000c91841c18892491c49341b980c6009c53c949a836f27840ef41ab814a02f45ea81ab15321a3c46c922b036e32447cd8034836f06ac05e80a515321a3c46c8bd5191a06d69158ad5006906ae0518de0828b13540a241a9820a00d20a5c2f5006904b607b8ea680ef1a4c7ed40358146379c0618e69006a30dc31380bd1cd610645ef8ce519fa229c6c98291061636fc21589b2806b030c73480a31bce0fb405e8e6b014a32641588dbf17be3f846a980771c9e04b401a40778146379c05e8e6b014a32640618e691fc2354c1f682b11b7e0efc01ac9ab1b25007e0a5810f00ee12fc2b68ebf1d824aa4a35905501d200740f5850b003e40b402c906f0ed600d20c4c5c3066102d606e80b4827704ec8424187809e0c520c1c50f221506062e18b8716e22f7c17c8bc082470a8c0914179a59e038e29280e282b3056425f84b32049056686384b5204d055e031850282a313e40a24137896641aa091c23f170d045e183817e820702bc0ea4051822e014401140ff89ba137c013849f004503860698137068d020618b808123a22daa043c4eb04fd01761db87d90b99001e02e8007097e130a02cc00700ba12fc02c407d8546096c5c3405d800e41ec259805980aa130a003c00700aa11a4255852a800f01749548011010e016400386d328d64b049bd800f27ae03740ab84f12786)))) (q (q (ReplayFast.packedGroup 6 0x174015843d0022004c00d87f510ee020401088190172170c0ef8aeb1e621742010ca4d03bd006e03c8013131a0174015843d0042042c2c3801b037202040ef84391e7d020600881a100ba364420480a30232044200dc07900221554346801300ba2634010810b0b0e006c0d087f5009e07ac0008079002601744c680210216161c5f68055005610f45fa85070b86020412891e70eda47a2040c079005610f402e8013131a042c2c385c301720a8c17082390496080c93e80a30a21013e000929917da0154015843d17ea537439d82530a0e170c8de877123d10086000807917da004c008801b034201743fa8055005610f40318bf500421a342aa89832532184c27b814509e6094c12a85070b86479c3b991bc8043004c4c685fa8027004400d80130342008402a805d01721fd4015843d102e20740278081018e06dc5f690cf0132024408d8121072e000414480b308062844531409180f20044031805d0fea205c05c881d009e0684048409980f20684031811f012353c42fd408180f201743fa80b90022205c40e804f02163cfc0dc404f80024ff47b98f310f750046000802b00ba10f4040804f00220244280810b26361a749fe8a1f016d0246008802b087a0b42008c05d00aa013c40e808101220d840a2801d002203142d14011802203b2048c00100aa02940cf805d009e207440b8081017200ac21e805f01161404076869d005e4ff40b48a1f0b861742045c0c5017e008c0e68f9280bf00040858edd018a02fc10b8956809f01e4040805500ba1fd4045817f00be013c526809114a6042c39880c5013207344fe409186c2023c0a2405f80f2263402e80c70216161c02f80a313ee2352045c08100ba182447680ed0e62031c048408180ba11dc054808b010202460488a4d009d0206054808109de017403180cd009d022e015805d01520204277843d00c6022c06681de811711dc02e80b505ba097402a881d102e020438f80b90c1a1e4c3cd8551143e04445f68935052a0e7404593dd08c502d6000805d00aa205c04084ef0e3e018c3b193fd0db2022c96380f50b76155c06640a980f2020438f847700ba1fd40ce80a51b2207ac96f809100be287c07a808a80bf01e402e858700be028e000802b087a02942e18bf5173a0ba422481d311b1024652993de810301e423b805d005610f4040898d0b0e02445b88417009e031c6c885c3024a4b7c051881f14a62fb4283917c8147080c2ba4099804616a404c8172812301e423b805d010226342c380b90fea00ac21e819f014a293499d85c314a64f7c94884f7113a1742040c47908ee015402e8063102e0204349868b0df606e40b780bf0046024402780cd200a155a048c001278501f6000807c8103000403c805d103a11e40458081042e3cfc3b1408b80ba207423c85a900f2000479f876304ba0bf42a14081805610f407a82c704ba0fe203ec43d0419017602e8bfc80c3264c11688db0c9204244a4405d8002018402e407b97c200d45ac40618002018402a802b17ea2f7c44f807308ea2e1c228873300ea17ea039cbdf00df00040c2406180c22ff4015800117ea2e1c44f8bde80c300040308bfd00de082c5b880c10bc101be015843d03be003e063800e80c32f7c000802b014a2fd45fe823312d621f44c7802a80bb29bc015405980022fd45ec8be1176a2dfc30f82be80a700045fa8b77172a07845a7404fa82a00aa01dc00117ea1c244938963014a214c448402b805600ec5e0404981ae05ac7c9404782c60f9201dc09517fa2f7c0418b711a6208ea015c02b178202545fe403581b61172015cbc100022fd40418b7101d2048a00cc00117ea2e1c5b88b9d197e2f7a008c4df011d003e3548004801308ac87d40078fe62602000c6ed0146052c00885c300aa00243048001074a001c0ef89c301160374146831710b610c40408b490f0200d408280a909be003c1a7401180aa01e400880190012182400089c3000e077c04580dd129201cc218814b0f0a1e0401580a902fe137424084f70b9a0dbc071831f049608e41cc402b8a3a478412a81ae8033000400381df01ba10c406740098002001c0ef80dd0862033c03c800101a6270c23d854d000e077c218814b001200749f48091003201240768046803b01bc038810280331e1412680e280131e140a286e90dca1e043bd813900b2071c7e18b87001209f40ac401180f202f4000814b0116001c0ef878500aa00443c187e7016a00643c7814500c21e04967870101c5006603c808b1386000406980bd00221f9c2a58613016a1e0c3e0814b00aa030c00381df0f0a506436e801d1dae040c078810d01fa0bb4208843505c2006402c8267170e00d413d864d1fd615bc4b58b5502122f0a008c07900020154114814b017a0154039827728d6479412a9205097e41f2000c14b00022f92007c079009e13dc06540078186004405e8001000e003c7428001014a001c64e84170f02030c0da88d908ce1a3c00080a5000e32743c28e831a0a365c7f08203116e3562007c001000e37b2000c00f0002015405481a8801f51ac0d4807900021b94374802b0ab2018c96094452982006c00789550f021404476812723da184407f830b0186028c02a81df0b7209d403d929106ea23bc1258341021d00062ac93d7001e4b04015803b0146077c0e480350002) (q (ReplayFast.packedGroup 6 0xde0008ea080630004599402f800239f2016c0011bf900ae0008da48053000468b402780023142012c8710005008e17980028043149c001401d800238fa00bc001106d004e0018001002a10f4656806b01ca004c7518f991ad2025c50140138006000400a8cad00d63e6c91588d901ca005c62883eb002602e475040178002000c3fa843d012e374c05c80051d4227446b44015800200540108cad003a314403580231d46005c04f8ea080470254010c1df003b000400a80251bf9006e00d8002802b000c00a80250037149c6f3401583be000c00a85271931005600180950036005407b80d90c9e315c010809f00390086001800101ea057c6b7876505d62ce200ec00300f23a9c2258e4507fa097417f837911121f340e1809b015a05346eb8fbd0bee1ae40c7831d07b20f6c02a8146802b000c00d8095186e39ac9688d53013e0b0400a401b8036027c00c401b8006025407b8c571a3a22d404f80148033000c7348c37116a33f2002c19d0009005e001800115aa3e644448d6910fa0b0445c8d16802b000c734812d1961004e001800118a232b47cd80e5082e48ac5108116801b00044c9800d1ba5004600183eb0bce00a2004c001000639f40958c511bfa3bf46b4400397be00040018bd50a322fd2002d24f0009000e02e80b917f60024039800308ea00ac0088b8700762f92004c00100e6000c23a8bf50056004402e8b8705de02e499a8b71275e236c91980090e12249c5f2400980ba02e45fd400380ba01cc05c8011001205b400180130c7a06c4025401380e6000c02a8009028a127402e80b9002205b4015843d0026049c00a87df29a605a402340158002004402e8b8701722fd400a801d0e122eea00ac00100562fd4008805d170e0bbc05c843d0b86112446c922b00b2104c78380170035004e03c805500e600ac21e89c300ba02e4008800902da029c0018145093a2e1c3fa80630e0613cc35689e312ee1dfc43b819100250026000800300aa017403980b9002200ac21e80090936127400a850101da1c0c3b7868909be1b0400c81df0036104c00e87df02d2534a00ec00117ea00ac008805d170e0bbc05c843d0b862eec0e08bb680370004015801100ba02e499a8bf5170e0bbc22388db10fa0654008805d170e02e429b401980022fd4015801100ba2e1c17780b9266a02940578b71126a4ebc46d92330ffe2fea00ac00100e612745fa802b002201745c382ef00aa02e421e8043002a182426f83570192023c2e180a5011211245b888d9082e01649158f07176e056c5dd401580f2270c3fa80630c261dfc2d6890903be11c40ff4009800201e402a8073005610f400189c300ba02e40088b870fea018c0b680a700121c0c279876f0d5a08c49418977011a094c121877f01f221dc107801392122a34029400980f223b403a85b5099a19d2001c0790002004402e807300aa02e400a801b000610dc79f816d00861cec26682530486083c3b793a3013a02940b8801500e6071402e80550036000c39d825304860c44009400380e60054046800100aa005400d8073005610f45fa801100ba2e1c177830f17da013401088190012000c0ef80450e76090c00c89090046137c0764019805610f40088a3b0301000e00e81ff000603ca004c00100e6015400d805d17ea00ac0088b8705de2fb421e830f009a005401086d1010a4ba4038801917be002496280d10b0a013a004c00100e602940a68011005610f41878bf500ba2e1c17780b9266a0e2c0048bfb16be00d4099401980022fd40158011170e0bbc00c4021949a02ec0b8848e803700542658072802b0004039805517ea00ac008805d170e0bbc05c816d29ba47b40a28361036201fc00d82510029006e015843d00aa00e2009d4af17da0154015843d0b8605c4198401180e601e402e8055005610f400884750026006c01088191e7e4b143f4854d00ad0086008847500aa0174015843d004205d402b8585070a1cc42a6869d149a4f92010c0790002015402e8021103e10441e983d1078a293497a898d002211d400986af0f3e00ac21e801b17da02e4031802d156e009c2a6934f2622021c26b8125005e031c2e185010e060834000802b17ea112446c88db11be48ac919894316ca4c843ba874517c100be02a802b00f61ff4323802f088e2364018922b03260f0c5b3403196a600dc5dd402f800200ac5fa82e9031a00d45a7402d805a1ee447581de805b1534043824d04a64f9414f402180020154008847500261abc015843d00ba006c5f6881d009a097416e82fd0a9a0e7404380310e7603440c4401b803601e4219898d103e260c2c387dd14f21abc0ba401b8002270c23a80b90fea018c00d81df06c200c4026924f01d60954357836a803700040638a1d070a00141c380770ec5004e03c801100ba1fd4015843d0a9618f40bf80130fbe0a9c02480b103bd004e03c80110d8218f42a5847500aa00ac21e801303be4f9401f8a1d0a02382c2dc401380f20004015843d00ba00442e186c10c7a282c3fa8055138631842a5817f08ea156405c826b09ca06fc21c80130036205c017805f14ee2014045813527c6019402887b9005a4ff4155802120ce01048274021804242f4884809304ca21ac02d4021808211b487390a511ce024ca088264803729343578a52802703844ae89e08023) (ReplayFast.packedGroup 5 0x393c00280b9002a39a2003c00100d6008c00180a5186e067c20c8415082639ac6a98dbf0fea02e49278e692586364a002c0030002029461b806b1c5601e40058419017239aa000c003014a020c0028021001a00fc20c800f006e1fcc0008009003a01ec02b82df00fa0e94040855f00e5000601f800f006e106400183eb014a020c02f8029032e010c02988d911b625d43108967115200ac0178feb1a921ecc3818001050a01d412c800680130084002800d007e003c01b864d0832000c1f580830e66498c205879f001201cc0158d0f0252069c01e8063014e07ec4d140098fe6000c0528083033e12840178009025e493c040400f8c9a10640188627190608b4029802b00760a44014400d804200141f580b9006e003c00b88db00b6004c01c802b001a0efc017803500dd005e0108005017200dc43e8051099e0074017801580aa06b2009c993052200ea007c0b9006e189c001808300be00a4464804700920164012802b003a1c0c0408039127215f426681f8800b000c0528021004d000e00a843d03be000c0098015000a003c64c806700464884119889f077a25bc63288af134e0134638400f800a02e400280030026005c00f804b009e003c4d38d52803f007c00940178026005c00fc0211cd5005e0a68005000600540098023009619440278d53134e050467e8dbf07d2047402283a501aa343c2b7873d0f8237d2007c013002a194402780e719f9001600a843d002e004c0208015087a02144a48013082e021c734800519fa29c40ad814d02a6393c03b87df0201001600a80130046021c73483ed087a02144a480030812007c00280770632003c0604005802a004c01193af11b222b44a487f5101a000c1af87df10ee001439e805d0182354c03280f5057a05bc0e5806901be01b436c9116803f1fd40ce843d074a0eb40508d930fbe21dc00f90e900ba019429840878042004a042c0850c96005420b80030026008ca2381552456236422383bd07da39a468d800f1c5e35b2042c0130083008464c4003810a010400a8013010e390c0018e2a810f004c05c8a871c89021664680418082004a033c0b91965000e59f80028003000403340818002076a03fc18b000501ee00081a280f300040cc800280ef000c000826080eb00042f9407380020eea038c205000501960008edc80c700040af405f800600040a1405d80024ff202dca310005002e005800280b3306c00140579d8a000a029cce5000501467d48002809f03dc001404d9866000a025d2d1000501264818002808f31a40014045a45e000a021c0ab000501062998002807f0004751403b8002374a01cc0011ad1))) (q (ReplayFast.packedGroup 2 0x2940008c3707d601ac0118007088e236c43e8fa31c9e0024735800b1cd2102c93184a10f3e364c09481a7007a004405381fb09fe354a005c001001239ac00180a5186e01ac01183eb000e111c46d887d1f46393c57e8c8300c2364c1488dbe8013000400180a5186e01ac01183eb000e111c46d887d1f46) (q (ReplayFast.packedGroup 1 0x600180a5010600040358c3700460fac0028007003233f402189751b26114c73584191e7601fc46d87b310fa01c4089812508ea00ca003c0050006) (ReplayFast.packedGroup 0 0x6020c000801b0059)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39036 : (runProg 6 (evenMask 217) (s39036,get4 s39036 0) p39036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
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
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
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
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h40 h60 h64 h72 h76 h80 h84 h103 h116 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s39036 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3181 u64 64),Z6634,(R u1 Z4 1)⟩,⟨(R Z907 u20 20),(R Z4222 u103 103),Z7778,(R Z907 u20 20)⟩,⟨(R u93 Z1530 93),Z5063,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2318 109),(R (R Z5751 u60 60) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3455,Z6865,(R u65 Z130 65)⟩,⟨Z1116,Z4476,Z1116,Z1116⟩,⟨Z1756,(R Z5269 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2506 113),Z5849,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z359,Z3690,Z7111,Z359⟩,⟨Z1231,(R (R (R Z4639 u60 60) u103 103) u124 124),Z1231,Z1231⟩,⟨(R Z1973 u104 104),Z5489,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2731,Z6093,Z2731,Z2731⟩⟩,⟨⟨(R u12 Z574 12),(R Z3990 u72 72),Z7489,(R u12 Z574 12)⟩,⟨Z1385,(R Z4806 u72 72),Z1385,Z1385⟩,⟨Z2184,(R (R Z5605 u60 60) u124 124),Z2184,Z2184⟩,⟨(R u128 (R u116 Z2877 116) 128),Z6402,(R u128 (R u116 Z2877 116) 128),(R u128 (R u116 Z2877 116) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u128 Z3292 128),Z6719,(R u65 Z28 65)⟩,⟨(R u84 Z967 84),Z4319,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1567 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2336 45),(R (R Z5787 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3501,Z6946,(R u65 Z233 65)⟩,⟨Z1143,(R Z4524 u103 103),Z1143,Z1143⟩,⟨(R Z1812 u103 103),Z5299,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2527 49),(R (R Z5869 u60 60) u124 124),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3762,Z7176,(R u65 Z452 65)⟩,⟨(R u93 Z1299 93),Z4694,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u40 Z2037 40),Z5511,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2771,Z6178,Z2771,Z2771⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4017 u72 72) u103 103),Z7524,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1411,(R Z4825 u72 72),Z1411,Z1411⟩,⟨Z2220,Z5645,Z2220,Z2220⟩,⟨Z2952,Z6449,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3317,Z6761,(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1024 84) 116),Z4362,(R u116 (R u84 Z1024 84) 116),(R u116 (R u84 Z1024 84) 116)⟩,⟨(R Z1627 u16 16),Z5176,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2384 45),Z5813,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z290,Z3564,Z6987,Z290⟩,⟨Z1173,Z4566,Z1173,Z1173⟩,⟨Z1846,Z5427,Z1846,Z1846⟩,⟨Z2575,Z5988,Z2575,Z2575⟩⟩,⟨⟨(R Z506 u76 76),Z3825,Z7243,(R Z506 u76 76)⟩,⟨Z1341,Z4719,Z1341,Z1341⟩,⟨(R u40 Z2055 40),Z5547,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2795,Z6244,Z2795,Z2795⟩⟩,⟨⟨(R Z745 u16 16),Z4124,Z7640,(R Z745 u16 16)⟩,⟨(R u29 Z1474 29),(R (R (R Z4856 u60 60) u72 72) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2242,Z5688,Z2242,Z2242⟩,⟨Z2999,Z6488,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3365,Z6822,(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z4418,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5217,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2435,(R Z5831 u103 103),Z2435,Z2435⟩⟩,⟨⟨Z321,Z3618,Z7066,Z321⟩,⟨Z1203,(R (R Z4611 u60 60) u124 124),Z1203,Z1203⟩,⟨(R u109 Z1917 109),(R Z5465 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2617 113),Z6038,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z551,Z3877,Z7318,Z551⟩,⟨Z1362,(R Z4766 u72 72),Z1362,Z1362⟩,⟨Z2156,Z5577,Z2156,Z2156⟩,⟨Z2835,Z6352,Z2835,Z2835⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4176,Z7698,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1498 93),(R (R Z4881 u72 72) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z5722 u60 60) u124 124),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3045,Z6544,Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u128 Z3198 128),Z6648,(R u1 Z13 1)⟩,⟨(R u84 Z923 84),Z4236,Z7794,(R u84 Z923 84)⟩,⟨(R u93 Z1534 93),Z5093,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2322 109),(R Z5761 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u12 Z159 12),Z3462,Z6876,(R u12 Z159 12)⟩,⟨Z1124,Z4494,Z1124,Z1124⟩,⟨Z1762,Z5279,Z1762,Z1762⟩,⟨(R u113 Z2510 113),(R (R Z5854 u60 60) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u40 Z366 40),Z3710,Z7118,(R u40 Z366 40)⟩,⟨(R u84 Z1238 84),(R Z4646 u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u40 Z1978 40),Z5495,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2749,Z6106,Z2749,Z2749⟩⟩,⟨⟨(R u12 Z581 12),(R Z3995 u72 72),Z7501,(R u12 Z581 12)⟩,⟨Z1395,(R Z4811 u72 72),Z1395,Z1395⟩,⟨Z2188,(R (R Z5622 u60 60) u124 124),Z2188,Z2188⟩,⟨(R u49 Z2895 49),Z6412,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3299 128),Z6726,(R u65 Z32 65)⟩,⟨(R u84 Z971 84),Z4330,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1581 93),Z5159,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2356 109),(R Z5792 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z255,Z3528,Z6952,Z255⟩,⟨Z1147,Z4536,Z1147,Z1147⟩,⟨(R Z1817 u103 103),Z5305,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2531 49),Z5935,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u12 Z471 12),Z3767,Z7202,(R u12 Z471 12)⟩,⟨Z1315,(R (R Z4700 u60 60) u124 124),Z1315,Z1315⟩,⟨(R u40 Z2041 40),Z5522,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2775,Z6190,Z2775,Z2775⟩⟩,⟨⟨(R Z693 u16 16),(R Z4027 u72 72),Z7559,(R Z693 u16 16)⟩,⟨(R u12 Z1416 12),(R (R Z4830 u72 72) u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2225,Z5658,Z2225,Z2225⟩,⟨Z2978,Z6454,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3325,Z6772,(R u65 Z65 65)⟩,⟨(R u84 Z1029 84),Z4384,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5182,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u45 Z2394 45),(R Z5817 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3575,Z7004,(R Z294 u72 72)⟩,⟨Z1186,(R (R Z4580 u60 60) u124 124),Z1186,Z1186⟩,⟨Z1853,Z5434,Z1853,Z1853⟩,⟨(R u49 Z2589 49),Z5996,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z510,Z3847,Z7252,Z510⟩,⟨Z1346,(R (R Z4727 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2107,Z5555,Z2107,Z2107⟩,⟨Z2804,Z6254,Z2804,Z2804⟩⟩,⟨⟨(R u80 Z755 80),Z4138,Z7653,(R u80 Z755 80)⟩,⟨(R u93 Z1486 93),(R (R Z4860 u72 72) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u12 Z2249 12),Z5697,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3017,Z6500,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3375,Z6830,(R u1 Z102 1)⟩,⟨Z1091,Z4427,Z1091,Z1091⟩,⟨Z1712,(R Z5227 u103 103),Z1712,Z1712⟩,⟨(R u80 Z2474 80),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z325,Z3633,Z7085,Z325⟩,⟨Z1210,Z4618,Z1210,Z1210⟩,⟨(R u40 Z1937 40),(R Z5473 u103 103),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u116 (R u84 Z2667 84) 116),Z6054,(R u116 (R u84 Z2667 84) 116),(R u116 (R u84 Z2667 84) 116)⟩⟩,⟨⟨Z557,Z3881,Z7341,Z557⟩,⟨Z1368,(R Z4772 u72 72),Z1368,Z1368⟩,⟨Z2166,(R (R Z5581 u60 60) u124 124),Z2166,Z2166⟩,⟨(R Z2839 u103 103),Z6360,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z830,Z4183,Z7714,Z830⟩,⟨(R u29 Z1502 29),(R Z4888 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2298 45),(R Z5730 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3049 u124 124),Z6556,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3233 u64 64),Z6681,(R u65 Z20 65)⟩,⟨Z929,(R (R Z4242 u60 60) u124 124),Z7844,Z929⟩,⟨Z1553,Z5108,Z1553,Z1553⟩,⟨(R u109 Z2326 109),(R Z5766 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3488,Z6894,(R (R Z189 u72 72) u76 76)⟩,⟨Z1133,(R (R Z4503 u60 60) u124 124),Z1133,Z1133⟩,⟨Z1786,Z5284,Z1786,Z1786⟩,⟨(R u113 Z2514 113),(R (R Z5860 u60 60) u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z406,Z3722,Z7130,Z406⟩,⟨Z1254,(R (R Z4663 u60 60) u124 124),Z1254,Z1254⟩,⟨Z1996,(R (R Z5500 u60 60) u124 124),Z1996,Z1996⟩,⟨Z2755,Z6126,Z2755,Z2755⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4003 u72 72),Z7507,(R (R u12 Z588 12) u16 16)⟩,⟨Z1402,(R Z4817 u72 72),Z1402,Z1402⟩,⟨Z2199,(R Z5628 u103 103),Z2199,Z2199⟩,⟨(R u113 Z2921 113),Z6424,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 Z3306 128),Z6743,(R u1 Z37 1)⟩,⟨Z988,(R Z4340 u103 103),Z988,Z988⟩,⟨(R u93 Z1591 93),(R Z5166 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2360 109),Z5803,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z267,Z3542,Z6971,Z267⟩,⟨Z1154,(R (R Z4543 u60 60) u124 124),Z1154,Z1154⟩,⟨Z1822,(R (R Z5310 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u116 (R u113 Z2551 113) 116),Z5966,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z484,Z3810,Z7224,Z484⟩,⟨Z1327,Z4708,Z1327,Z1327⟩,⟨(R u40 Z2045 40),Z5528,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2779,Z6206,Z2779,Z2779⟩⟩,⟨⟨(R u80 Z708 80),(R (R (R Z4038 u60 60) u72 72) u124 124),Z7592,(R u80 Z708 80)⟩,⟨(R u84 Z1441 84),(R Z4837 u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2232,Z5665,Z2232,Z2232⟩,⟨Z2990,Z6466,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3335,Z6799,(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1033 84) 116),(R Z4392 u103 103),(R u116 (R u84 Z1033 84) 116),(R u116 (R u84 Z1033 84) 116)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5187 u60 60) u124 124),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u45 Z2398 45),(R Z5821 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z298,Z3594,Z7041,Z298⟩,⟨Z1193,(R Z4591 u103 103),Z1193,Z1193⟩,⟨(R u116 Z1860 116),(R (R Z5440 u60 60) u124 124),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z6012,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨(R u12 Z515 12),Z3857,Z7263,(R u12 Z515 12)⟩,⟨Z1353,(R Z4755 u72 72),Z1353,Z1353⟩,⟨(R u109 Z2121 109),(R Z5562 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2811,Z6266,Z2811,Z2811⟩⟩,⟨⟨(R u80 Z759 80),(R Z4158 u103 103),Z7669,(R u80 Z759 80)⟩,⟨(R u93 Z1490 93),(R Z4871 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u12 Z2260 12),Z5701,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3024 u60 60),Z6518,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3393,Z6839,(R u65 Z116 65)⟩,⟨Z1101,(R (R Z4458 u60 60) u124 124),Z1101,Z1101⟩,⟨Z1736,(R (R Z5232 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u49 Z2491 49),Z5841,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3644,Z7091,(R (R Z348 u72 72) u103 103)⟩,⟨Z1217,(R Z4627 u103 103),Z1217,Z1217⟩,⟨Z1957,Z5479,Z1957,Z1957⟩,⟨Z2681,Z6062,Z2681,Z2681⟩⟩,⟨⟨(R Z561 u76 76),Z3885,Z7351,(R Z561 u76 76)⟩,⟨Z1375,(R (R (R Z4781 u60 60) u72 72) u124 124),Z1375,Z1375⟩,⟨Z2176,Z5588,Z2176,Z2176⟩,⟨(R u40 Z2850 40),Z6368,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4194,Z7737,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1506 29),(R (R (R Z4895 u60 60) u72 72) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2304 45),(R (R Z5740 u60 60) u124 124),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6576,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 Z3244 128),Z6696,(R u65 Z24 65)⟩,⟨(R Z958 u20 20),Z4250,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1557 29),Z5125,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2332 45),(R (R Z5780 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3495,Z6920,(R u65 Z221 65)⟩,⟨Z1139,Z4511,Z1139,Z1139⟩,⟨Z1791,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1791,Z1791⟩,⟨(R u113 Z2518 113),Z5865,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3756,Z7153,(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),Z4678,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 Z2033 40),Z5505,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2764,Z6150,Z2764,Z2764⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4013 u72 72),Z7513,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1407,(R Z4821 u72 72),Z1407,Z1407⟩,⟨Z2212,Z5639,Z2212,Z2212⟩,⟨(R u113 Z2934 113),Z6436,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 (R Z3313 u124 124) 128),Z6754,(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1019 84) 116),Z4352,(R u116 (R u84 Z1019 84) 116),(R u116 (R u84 Z1019 84) 116)⟩,⟨(R u93 Z1595 93),(R Z5170 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2364 109),(R (R Z5808 u60 60) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z273,Z3550,Z6979,Z273⟩,⟨Z1169,Z4551,Z1169,Z1169⟩,⟨(R u40 Z1829 40),Z5422,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2555 113),Z5980,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z502,Z3818,Z7234,Z502⟩,⟨Z1331,(R (R Z4712 u60 60) u124 124),Z1331,Z1331⟩,⟨(R u40 Z2049 40),(R (R Z5539 u60 60) u124 124),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2783,Z6224,Z2783,Z2783⟩⟩,⟨⟨(R u80 Z712 80),(R Z4044 u72 72),Z7625,(R u80 Z712 80)⟩,⟨(R u29 Z1468 29),(R (R (R Z4846 u60 60) u72 72) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2238,(R Z5680 u103 103),Z2238,Z2238⟩,⟨(R Z2994 u124 124),Z6478,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3352,Z6813,Z88⟩,⟨Z1042,Z4408,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5192,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2420 109),(R Z5827 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z309,Z3614,Z7055,Z309⟩,⟨Z1198,Z4604,Z1198,Z1198⟩,⟨(R u45 Z1886 45),Z5449,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2613 113),Z6022,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z524,Z3873,Z7307,Z524⟩,⟨Z1357,(R (R Z4760 u72 72) u103 103),Z1357,Z1357⟩,⟨Z2136,(R (R Z5569 u60 60) u124 124),Z2136,Z2136⟩,⟨Z2822,Z6280,Z2822,Z2822⟩⟩,⟨⟨(R u80 Z807 80),Z4163,Z7680,(R u80 Z807 80)⟩,⟨(R u93 Z1494 93),(R (R Z4876 u72 72) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2273,Z5712,Z2273,Z2273⟩,⟨Z3041,Z6528,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3434,Z6849,(R u65 Z126 65)⟩,⟨Z1108,Z4466,Z1108,Z1108⟩,⟨Z1751,Z5253,Z1751,Z1751⟩,⟨(R u49 Z2496 49),Z5845,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3651,Z7100,(R Z352 u103 103)⟩,⟨(R Z1226 u20 20),(R Z4635 u103 103),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z1969,(R Z5483 u103 103),Z1969,Z1969⟩,⟨(R u113 Z2714 113),Z6082,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z567 12),(R Z3979 u72 72),Z7367,(R u12 Z567 12)⟩,⟨Z1381,(R Z4801 u72 72),Z1381,Z1381⟩,⟨Z2180,Z5599,Z2180,Z2180⟩,⟨(R u128 Z2868 128),Z6384,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4210,Z7759,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1510 29),(R Z4900 u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2314 109),Z5745,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6588,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3182 u64 64),Z6636,(R u1 Z7 1)⟩,⟨(R u84 Z920 84),(R Z4223 u103 103),Z7779,(R u84 Z920 84)⟩,⟨(R u93 Z1531 93),Z5064,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2319 109),Z5756,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z139,Z3456,Z6866,Z139⟩,⟨Z1117,Z4478,Z1117,Z1117⟩,⟨Z1759,Z5270,Z1759,Z1759⟩,⟨(R u113 Z2507 113),(R (R Z5850 u60 60) u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u40 Z360 40),Z3691,Z7114,(R u40 Z360 40)⟩,⟨(R u84 Z1232 84),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z1974 u104 104),Z5490,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2734,Z6094,Z2734,Z2734⟩⟩,⟨⟨(R u12 Z575 12),(R Z3991 u72 72),Z7490,(R u12 Z575 12)⟩,⟨Z1390,(R Z4808 u72 72),Z1390,Z1390⟩,⟨Z2185,Z5612,Z2185,Z2185⟩,⟨(R u128 Z2881 128),Z6404,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 Z3293 128),Z6720,(R u65 Z29 65)⟩,⟨(R u84 Z968 84),Z4322,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1568 29),Z5141,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2337 45),Z5788,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3505,Z6947,(R u65 Z239 65)⟩,⟨Z1144,Z4527,Z1144,Z1144⟩,⟨(R Z1813 u103 103),(R (R Z5300 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2528 49),(R (R Z5870 u60 60) u124 124),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z455,Z3763,Z7177,Z455⟩,⟨Z1304,Z4696,Z1304,Z1304⟩,⟨(R u40 Z2038 40),(R Z5513 u103 103),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2772,Z6180,Z2772,Z2772⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4018 u72 72) u103 103),Z7532,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1412,(R Z4826 u72 72),Z1412,Z1412⟩,⟨Z2222,Z5646,Z2222,Z2222⟩,⟨Z2956,Z6450,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3318,Z6767,(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1025 84) 116),Z4366,(R u116 (R u84 Z1025 84) 116),(R u116 (R u84 Z1025 84) 116)⟩,⟨(R Z1628 u64 64),Z5177,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2385 45),(R (R Z5814 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z291,Z3566,Z6994,Z291⟩,⟨Z1177,Z4568,Z1177,Z1177⟩,⟨(R u116 Z1847 116),(R (R Z5428 u60 60) u124 124),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u49 Z2586 49),Z5990,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z507 u76 76),Z3829,Z7245,(R Z507 u76 76)⟩,⟨Z1342,(R (R Z4722 u60 60) u124 124),Z1342,Z1342⟩,⟨(R u40 Z2056 40),(R (R Z5548 u60 60) u124 124),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2796,Z6246,Z2796,Z2796⟩⟩,⟨⟨(R Z746 u16 16),Z4130,Z7641,(R Z746 u16 16)⟩,⟨(R u29 Z1483 29),(R Z4857 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2243,Z5693,Z2243,Z2243⟩,⟨Z3011,Z6494,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3366,Z6824,(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z4420,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5218,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z5832 u60 60) u103 103) u124 124),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z322,Z3619,Z7082,Z322⟩,⟨Z1204,(R (R Z4612 u60 60) u124 124),Z1204,Z1204⟩,⟨(R Z1920 u103 103),Z5467,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u116 Z2660 116),Z6046,(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z554,Z3878,Z7332,Z554⟩,⟨Z1363,(R Z4767 u72 72),Z1363,Z1363⟩,⟨Z2158,(R (R Z5578 u60 60) u124 124),Z2158,Z2158⟩,⟨(R Z2836 u103 103),Z6354,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4178 u60 60) u124 124),Z7701,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1499 93),(R (R Z4882 u72 72) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5725 u103 103),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3046 u124 124),Z6550,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3209,Z6674,(R u1 Z16 1)⟩,⟨(R u84 Z924 84),Z4238,Z7823,(R u84 Z924 84)⟩,⟨(R u93 Z1535 93),Z5097,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2323 109),(R Z5762 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3463,Z6887,(R Z164 u20 20)⟩,⟨Z1127,Z4496,Z1127,Z1127⟩,⟨Z1763,Z5281,Z1763,Z1763⟩,⟨(R u113 Z2511 113),Z5855,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u40 Z369 40),Z3715,Z7119,(R u40 Z369 40)⟩,⟨(R u84 Z1240 84),(R Z4647 u103 103),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u40 Z1983 40),(R (R Z5496 u60 60) u124 124),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2750,Z6114,Z2750,Z2750⟩⟩,⟨⟨(R u12 Z585 12),(R Z3996 u72 72),Z7502,(R u12 Z585 12)⟩,⟨Z1396,(R Z4812 u72 72),Z1396,Z1396⟩,⟨Z2189,Z5623,Z2189,Z2189⟩,⟨(R u49 Z2902 49),Z6414,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3300 128),Z6736,(R u65 Z34 65)⟩,⟨(R u84 Z972 84),Z4334,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1582 93),Z5160,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2357 109),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z261,Z3531,Z6956,Z261⟩,⟨Z1148,Z4538,Z1148,Z1148⟩,⟨Z1818,Z5306,Z1818,Z1818⟩,⟨(R u49 Z2532 49),Z5954,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u12 Z472 12),Z3769,Z7203,(R u12 Z472 12)⟩,⟨Z1321,Z4702,Z1321,Z1321⟩,⟨(R u40 Z2042 40),(R Z5524 u103 103),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2776,Z6192,Z2776,Z2776⟩⟩,⟨⟨(R Z694 u16 16),(R Z4030 u72 72),Z7571,(R Z694 u16 16)⟩,⟨(R u12 Z1419 12),(R Z4831 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2229,(R (R Z5660 u60 60) u124 124),Z2229,Z2229⟩,⟨Z2979,Z6456,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3328,Z6774,(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1030 84) 116),Z4386,(R u116 (R u84 Z1030 84) 116),(R u116 (R u84 Z1030 84) 116)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5183,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u45 Z2395 45),(R Z5818 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3589,Z7017,(R Z295 u72 72)⟩,⟨Z1187,Z4586,Z1187,Z1187⟩,⟨(R u116 Z1854 116),Z5437,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u49 Z2590 49),Z6002,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z511 u76 76),Z3850,Z7254,(R Z511 u76 76)⟩,⟨Z1347,(R (R Z4728 u60 60) u124 124),Z1347,Z1347⟩,⟨(R u109 Z2110 109),(R Z5559 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2805,Z6256,Z2805,Z2805⟩⟩,⟨⟨(R u80 Z756 80),Z4146,Z7655,(R u80 Z756 80)⟩,⟨(R u93 Z1487 93),(R Z4864 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u12 Z2251 12),Z5698,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3018,Z6506,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3382,Z6832,(R u1 Z103 1)⟩,⟨Z1095,Z4434,Z1095,Z1095⟩,⟨Z1733,Z5229,Z1733,Z1733⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z340,Z3639,Z7086,Z340⟩,⟨Z1211,Z4619,Z1211,Z1211⟩,⟨(R u40 Z1940 40),Z5476,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u116 (R u84 Z2670 84) 116),Z6056,(R u116 (R u84 Z2670 84) 116),(R u116 (R u84 Z2670 84) 116)⟩⟩,⟨⟨Z558,Z3882,Z7344,Z558⟩,⟨Z1369,(R Z4775 u72 72),Z1369,Z1369⟩,⟨Z2170,Z5582,Z2170,Z2170⟩,⟨Z2840,Z6362,Z2840,Z2840⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4186,Z7716,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1503 29),(R Z4890 u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2300 45),Z5733,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3050 u124 124),Z6562,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3234 u64 64),Z6682,(R u65 Z21 65)⟩,⟨Z934,(R (R Z4243 u60 60) u124 124),Z7846,Z934⟩,⟨(R u29 Z1554 29),Z5109,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2328 109),(R Z5767 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3489,Z6905,(R u1 Z195 1)⟩,⟨Z1135,(R (R Z4504 u60 60) u124 124),Z1135,Z1135⟩,⟨Z1787,(R Z5286 u103 103),Z1787,Z1787⟩,⟨(R u113 Z2515 113),(R (R Z5861 u60 60) u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3729,Z7132,(R u1 Z408 1)⟩,⟨(R u29 Z1255 29),(R (R Z4664 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2003,Z5501,Z2003,Z2003⟩,⟨Z2757,Z6128,Z2757,Z2757⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4006 u72 72),Z7508,(R (R u12 Z590 12) u16 16)⟩,⟨Z1404,(R (R Z4818 u72 72) u103 103),Z1404,Z1404⟩,⟨Z2204,(R (R (R Z5629 u60 60) u103 103) u124 124),Z2204,Z2204⟩,⟨(R u113 Z2927 113),Z6430,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 Z3310 128),Z6748,(R u1 Z38 1)⟩,⟨(R u84 Z1016 84),Z4342,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1592 93),(R Z5167 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2361 109),(R (R Z5804 u60 60) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z268,Z3545,Z6973,Z268⟩,⟨Z1155,Z4546,Z1155,Z1155⟩,⟨(R u40 Z1823 40),(R (R Z5311 u60 60) u124 124),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z5974,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z491,Z3811,Z7227,Z491⟩,⟨Z1328,(R (R Z4709 u60 60) u124 124),Z1328,Z1328⟩,⟨(R u40 Z2046 40),(R (R Z5529 u60 60) u124 124),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2780,Z6208,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z709 80),(R (R (R Z4039 u60 60) u72 72) u124 124),Z7598,(R u80 Z709 80)⟩,⟨(R u84 Z1444 84),(R Z4840 u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2235,(R (R Z5669 u60 60) u124 124),Z2235,Z2235⟩,⟨Z2991,Z6468,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3337,Z6806,(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1034 84) 116),Z4402,(R u116 (R u84 Z1034 84) 116),(R u116 (R u84 Z1034 84) 116)⟩,⟨(R u80 Z1649 80),Z5188,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2409 109),(R Z5822 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3595,Z7042,(R Z299 u72 72)⟩,⟨Z1195,(R Z4592 u103 103),Z1195,Z1195⟩,⟨(R u116 Z1864 116),Z5442,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6014,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨(R u12 Z518 12),Z3861,Z7284,(R u12 Z518 12)⟩,⟨Z1354,(R Z4756 u72 72),Z1354,Z1354⟩,⟨(R u109 Z2122 109),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2812,Z6268,Z2812,Z2812⟩⟩,⟨⟨Z768,(R Z4159 u103 103),Z7670,Z768⟩,⟨(R u93 Z1491 93),(R Z4872 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2263 u60 60),(R (R Z5702 u60 60) u124 124),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3025,Z6520,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3395,Z6841,(R u65 Z117 65)⟩,⟨Z1102,(R (R Z4459 u60 60) u124 124),Z1102,Z1102⟩,⟨Z1737,Z5234,Z1737,Z1737⟩,⟨(R u49 Z2492 49),Z5842,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3645,Z7092,(R (R Z349 u72 72) u103 103)⟩,⟨Z1221,(R Z4628 u103 103),Z1221,Z1221⟩,⟨Z1960,Z5480,Z1960,Z1960⟩,⟨(R u49 Z2682 49),Z6064,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z562 u76 76),Z3886,Z7357,(R Z562 u76 76)⟩,⟨Z1376,(R Z4782 u72 72),Z1376,Z1376⟩,⟨Z2177,Z5592,Z2177,Z2177⟩,⟨(R u40 Z2856 40),Z6374,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4196,Z7739,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1507 29),(R Z4896 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2305 45),Z5742,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6582,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3245 128),Z6713,(R u65 Z25 65)⟩,⟨(R Z959 u20 20),Z4314,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1564 29),Z5128,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2333 45),(R (R Z5783 u60 60) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3496,Z6921,(R u65 Z226 65)⟩,⟨Z1140,Z4519,Z1140,Z1140⟩,⟨Z1799,(R Z5291 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2519 113),(R (R Z5866 u60 60) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3758,Z7154,(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),(R (R Z4682 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u40 Z2034 40),(R (R Z5506 u60 60) u124 124),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2768,Z6154,Z2768,Z2768⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4014 u72 72),Z7515,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1408,(R Z4822 u72 72),Z1408,Z1408⟩,⟨Z2217,(R (R Z5640 u60 60) u124 124),Z2217,Z2217⟩,⟨(R u113 Z2939 113),Z6438,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 Z3314 128),Z6755,(R u1 Z42 1)⟩,⟨(R u84 Z1020 84),Z4354,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1604,Z5173,Z1604,Z1604⟩,⟨(R u109 Z2365 109),Z5809,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z281,Z3555,Z6980,Z281⟩,⟨Z1170,Z4556,Z1170,Z1170⟩,⟨(R u40 Z1831 40),(R Z5423 u103 103),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2556 113),Z5982,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z503,Z3820,Z7235,Z503⟩,⟨Z1333,Z4714,Z1333,Z1333⟩,⟨(R u40 Z2050 40),Z5541,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2785,Z6238,Z2785,Z2785⟩⟩,⟨⟨Z715,(R Z4046 u72 72),Z7634,Z715⟩,⟨(R u29 Z1469 29),(R Z4847 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2239,(R Z5681 u103 103),Z2239,Z2239⟩,⟨(R Z2995 u124 124),Z6480,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3353,Z6818,(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),(R (R Z4410 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5210,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2421 109),(R Z5828 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z310,Z3615,Z7056,Z310⟩,⟨Z1199,Z4607,Z1199,Z1199⟩,⟨Z1894,Z5459,Z1894,Z1894⟩,⟨(R u113 Z2614 113),Z6024,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z528,Z3874,Z7308,Z528⟩,⟨Z1358,(R Z4761 u72 72),Z1358,Z1358⟩,⟨Z2150,Z5573,Z2150,Z2150⟩,⟨Z2828,Z6286,Z2828,Z2828⟩⟩,⟨⟨(R u80 Z813 80),Z4167,Z7685,(R u80 Z813 80)⟩,⟨(R u93 Z1495 93),(R (R Z4877 u72 72) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2279,(R (R Z5714 u60 60) u124 124),Z2279,Z2279⟩,⟨Z3042,Z6534,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3451,Z6851,(R u65 Z127 65)⟩,⟨Z1110,Z4467,Z1110,Z1110⟩,⟨Z1753,Z5254,Z1753,Z1753⟩,⟨(R u49 Z2497 49),Z5846,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z354,Z3665,Z7107,Z354⟩,⟨(R Z1227 u20 20),(R Z4636 u103 103),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z1970,(R Z5484 u103 103),Z1970,Z1970⟩,⟨(R u113 Z2719 113),Z6084,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z568 12),(R Z3980 u72 72),Z7380,(R u12 Z568 12)⟩,⟨Z1382,(R Z4803 u72 72),Z1382,Z1382⟩,⟨Z2181,(R Z5600 u103 103),Z2181,Z2181⟩,⟨(R u128 (R u116 Z2871 116) 128),Z6386,(R u128 (R u116 Z2871 116) 128),(R u128 (R u116 Z2871 116) 128)⟩⟩,⟨⟨Z883,Z4211,Z7760,Z883⟩,⟨(R u93 Z1527 93),(R (R (R Z4901 u60 60) u72 72) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2315 109),Z5746,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3158,Z6590,Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3183,Z6638,(R u1 Z8 1)⟩,⟨(R u84 Z921 84),Z4227,Z7780,(R u84 Z921 84)⟩,⟨(R u93 Z1532 93),Z5067,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2320 109),Z5757,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z141,Z3458,Z6867,Z141⟩,⟨Z1119,(R Z4482 u103 103),Z1119,Z1119⟩,⟨Z1760,(R (R Z5274 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u113 Z2508 113),(R (R Z5851 u60 60) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u40 Z363 40),Z3703,Z7115,(R u40 Z363 40)⟩,⟨(R u84 Z1234 84),(R Z4642 u103 103),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1975,(R (R Z5491 u60 60) u124 124),Z1975,Z1975⟩,⟨Z2743,Z6096,Z2743,Z2743⟩⟩,⟨⟨(R u12 Z579 12),(R Z3992 u72 72),Z7492,(R u12 Z579 12)⟩,⟨Z1392,(R Z4809 u72 72),Z1392,Z1392⟩,⟨Z2186,(R (R Z5614 u60 60) u124 124),Z2186,Z2186⟩,⟨(R u128 (R u116 Z2884 116) 128),Z6408,(R u128 (R u116 Z2884 116) 128),(R u128 (R u116 Z2884 116) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 Z3294 128),Z6722,(R u65 Z30 65)⟩,⟨(R u84 Z969 84),Z4326,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u29 Z1569 29),(R (R Z5145 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2338 45),(R Z5790 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z244,Z3506,Z6948,Z244⟩,⟨Z1145,Z4531,Z1145,Z1145⟩,⟨(R Z1814 u103 103),Z5302,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2529 49),Z5871,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z459,Z3764,Z7181,Z459⟩,⟨Z1307,(R (R Z4698 u60 60) u124 124),Z1307,Z1307⟩,⟨(R u40 Z2039 40),Z5516,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2773,Z6182,Z2773,Z2773⟩⟩,⟨⟨Z671,(R (R Z4019 u72 72) u103 103),Z7534,Z671⟩,⟨Z1413,(R Z4827 u72 72),Z1413,Z1413⟩,⟨Z2223,(R (R Z5647 u60 60) u124 124),Z2223,Z2223⟩,⟨Z2965,Z6451,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3319,Z6768,(R u65 Z63 65)⟩,⟨(R u84 Z1026 84),Z4378,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5179,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2386 45),(R (R Z5815 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z292,Z3572,Z6996,Z292⟩,⟨Z1178,(R (R Z4578 u60 60) u124 124),Z1178,Z1178⟩,⟨Z1848,Z5430,Z1848,Z1848⟩,⟨(R u49 Z2587 49),Z5992,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z508 u76 76),Z3830,Z7248,(R Z508 u76 76)⟩,⟨Z1343,(R (R Z4723 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2083,Z5550,Z2083,Z2083⟩,⟨Z2797,Z6248,Z2797,Z2797⟩⟩,⟨⟨(R Z747 u16 16),Z4132,Z7643,(R Z747 u16 16)⟩,⟨(R u93 Z1484 93),(R Z4858 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2244,Z5694,Z2244,Z2244⟩,⟨Z3012,Z6496,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3372,Z6825,(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),Z4422,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5219 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u128 Z2467 128),(R Z5833 u103 103),(R u128 Z2467 128),(R u128 Z2467 128)⟩⟩,⟨⟨Z323,Z3620,Z7083,Z323⟩,⟨Z1205,Z4614,Z1205,Z1205⟩,⟨Z1924,Z5469,Z1924,Z1924⟩,⟨(R u116 (R u84 Z2661 84) 116),Z6048,(R u116 (R u84 Z2661 84) 116),(R u116 (R u84 Z2661 84) 116)⟩⟩,⟨⟨Z555,Z3879,Z7334,Z555⟩,⟨Z1364,(R Z4770 u72 72),Z1364,Z1364⟩,⟨Z2159,Z5579,Z2159,Z2159⟩,⟨(R Z2837 u103 103),Z6356,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4179 u60 60) u124 124),Z7703,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1500,(R (R (R Z4886 u60 60) u72 72) u124 124),Z1500,Z1500⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z5727 u103 103),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3047 u124 124),Z6552,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3211,Z6676,(R u1 Z18 1)⟩,⟨Z926,Z4239,Z7825,Z926⟩,⟨(R u93 Z1536 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2324 109),(R Z5764 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3464,Z6889,(R u84 Z177 84)⟩,⟨Z1128,Z4498,Z1128,Z1128⟩,⟨Z1765,(R (R Z5282 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2512 113),(R (R Z5857 u60 60) u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u40 Z372 40),Z3716,Z7121,(R u40 Z372 40)⟩,⟨Z1242,Z4656,Z1242,Z1242⟩,⟨(R u40 Z1984 40),Z5498,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2752,Z6118,Z2752,Z2752⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z3998 u72 72),Z7503,(R (R u12 Z586 12) u16 16)⟩,⟨Z1400,(R Z4814 u72 72),Z1400,Z1400⟩,⟨Z2197,(R Z5626 u103 103),Z2197,Z2197⟩,⟨(R u49 Z2908 49),Z6416,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3304 128),Z6737,Z35⟩,⟨Z979,Z4336,Z979,Z979⟩,⟨(R u93 Z1583 93),(R (R Z5162 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2358 109),Z5797,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z262,Z3536,Z6959,Z262⟩,⟨Z1149,Z4539,Z1149,Z1149⟩,⟨(R u40 Z1819 40),(R (R Z5307 u60 60) u124 124),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z5958,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨(R u12 Z475 12),Z3771,Z7206,(R u12 Z475 12)⟩,⟨Z1322,Z4704,Z1322,Z1322⟩,⟨(R u40 Z2043 40),Z5526,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2777,Z6194,Z2777,Z2777⟩⟩,⟨⟨(R Z695 u16 16),(R Z4034 u72 72),Z7581,(R Z695 u16 16)⟩,⟨(R u12 Z1425 12),(R (R (R Z4835 u60 60) u72 72) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2230,Z5663,Z2230,Z2230⟩,⟨Z2982,Z6458,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3331,Z6794,(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1031 84) 116),Z4388,(R u116 (R u84 Z1031 84) 116),(R u116 (R u84 Z1031 84) 116)⟩,⟨(R u80 Z1638 80),(R (R Z5184 u60 60) u124 124),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2396 45),(R Z5819 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3591,Z7029,(R Z296 u72 72)⟩,⟨Z1190,Z4588,Z1190,Z1190⟩,⟨(R u116 Z1858 116),Z5438,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u49 Z2591 49),Z6004,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z512,Z3854,Z7255,Z512⟩,⟨Z1349,Z4730,Z1349,Z1349⟩,⟨(R u109 Z2115 109),(R Z5560 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2807,Z6258,Z2807,Z2807⟩⟩,⟨⟨(R u80 Z757 80),Z4147,Z7658,(R u80 Z757 80)⟩,⟨(R u93 Z1488 93),(R (R (R Z4865 u60 60) u72 72) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u12 Z2255 12),(R (R Z5699 u60 60) u124 124),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3022 u60 60),Z6508,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3384,Z6834,(R u1 Z104 1)⟩,⟨Z1096,Z4442,Z1096,Z1096⟩,⟨Z1734,Z5230,Z1734,Z1734⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z5837 u103 103),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z343,Z3641,Z7088,Z343⟩,⟨Z1215,(R Z4623 u103 103),Z1215,Z1215⟩,⟨Z1943,Z5477,Z1943,Z1943⟩,⟨(R u116 (R u84 Z2673 84) 116),Z6058,(R u116 (R u84 Z2673 84) 116),(R u116 (R u84 Z2673 84) 116)⟩⟩,⟨⟨(R Z559 u76 76),Z3883,Z7346,(R Z559 u76 76)⟩,⟨Z1370,(R (R Z4776 u72 72) u103 103),Z1370,Z1370⟩,⟨Z2171,(R (R Z5584 u60 60) u124 124),Z2171,Z2171⟩,⟨(R u40 Z2843 40),Z6364,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4187,Z7725,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1504 29),(R (R (R Z4891 u60 60) u72 72) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2301 45),(R (R Z5735 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3051,Z6564,Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3235 u64 64),Z6683,(R u65 Z22 65)⟩,⟨Z936,Z4246,Z936,Z936⟩,⟨(R u29 Z1555 29),Z5110,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2329,(R (R Z5776 u60 60) u124 124),Z2329,Z2329⟩⟩,⟨⟨(R u1 Z206 1),Z3491,Z6910,(R u1 Z206 1)⟩,⟨Z1136,Z4506,Z1136,Z1136⟩,⟨Z1788,(R Z5287 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2516 113),(R (R Z5863 u60 60) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3733,Z7138,(R u1 Z414 1)⟩,⟨Z1278,Z4666,Z1278,Z1278⟩,⟨(R u40 Z2031 40),Z5502,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2762,Z6130,Z2762,Z2762⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4007 u72 72),Z7509,(R (R u12 Z591 12) u16 16)⟩,⟨Z1405,(R Z4819 u72 72),Z1405,Z1405⟩,⟨Z2209,Z5633,Z2209,Z2209⟩,⟨(R u113 Z2928 113),Z6432,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 (R Z3311 u124 124) 128),Z6752,(R u1 Z39 1)⟩,⟨(R u84 Z1017 84),Z4346,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1593 93),(R Z5168 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2362 109),Z5806,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z269,Z3546,Z6975,Z269⟩,⟨Z1158,Z4547,Z1158,Z1158⟩,⟨(R u40 Z1825 40),Z5418,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2553 113),Z5976,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z492,Z3813,Z7231,Z492⟩,⟨Z1329,(R (R Z4710 u60 60) u124 124),Z1329,Z1329⟩,⟨(R u40 Z2047 40),Z5531,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2781,Z6214,Z2781,Z2781⟩⟩,⟨⟨(R u80 Z710 80),(R (R (R Z4040 u60 60) u72 72) u124 124),Z7613,(R u80 Z710 80)⟩,⟨(R u84 Z1450 84),(R (R Z4841 u72 72) u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2236,Z5670,Z2236,Z2236⟩,⟨Z2992,Z6474,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3339,Z6807,(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1035 84) 116),Z4404,(R u116 (R u84 Z1035 84) 116),(R u116 (R u84 Z1035 84) 116)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z5190 u60 60) u124 124),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2411 109),(R Z5824 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z300,Z3596,Z7046,Z300⟩,⟨Z1196,Z4596,Z1196,Z1196⟩,⟨(R Z1866 u104 104),Z5444,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6016,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨(R u12 Z519 12),Z3866,Z7285,(R u12 Z519 12)⟩,⟨Z1355,(R Z4757 u72 72),Z1355,Z1355⟩,⟨(R u109 Z2128 109),(R Z5564 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2817,Z6274,Z2817,Z2817⟩⟩,⟨⟨Z776,(R Z4160 u103 103),Z7671,Z776⟩,⟨(R u93 Z1492 93),(R (R (R Z4873 u60 60) u72 72) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2269,(R (R Z5705 u60 60) u124 124),Z2269,Z2269⟩,⟨Z3037,Z6521,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3412,Z6843,(R u65 Z118 65)⟩,⟨Z1106,(R (R Z4460 u60 60) u124 124),Z1106,Z1106⟩,⟨Z1749,Z5237,Z1749,Z1749⟩,⟨(R u49 Z2494 49),Z5843,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3647,Z7093,(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1223 u20 20),(R Z4630 u103 103),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1967,(R Z5481 u103 103),Z1967,Z1967⟩,⟨(R u113 Z2708 113),Z6066,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z3963 u60 60) u124 124),Z7360,(R Z563 u76 76)⟩,⟨Z1377,(R Z4783 u72 72),Z1377,Z1377⟩,⟨Z2178,Z5593,Z2178,Z2178⟩,⟨(R (R Z2862 u52 52) u64 64),Z6376,(R (R Z2862 u52 52) u64 64),(R (R Z2862 u52 52) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4198,Z7749,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),(R (R (R Z4898 u60 60) u72 72) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2312 45),Z5743,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6584,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3246 128),Z6714,(R u65 Z26 65)⟩,⟨(R Z960 u20 20),Z4316,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1565 29),Z5131,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2334 45),Z5785,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3498,Z6925,(R u65 Z227 65)⟩,⟨Z1141,(R Z4522 u103 103),Z1141,Z1141⟩,⟨Z1800,(R (R Z5295 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u113 Z2521 113),(R (R Z5867 u60 60) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3759,Z7156,(R u65 Z446 65)⟩,⟨(R u93 Z1292 93),(R (R Z4683 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 Z2035 40),(R (R Z5507 u60 60) u124 124),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2769,Z6156,Z2769,Z2769⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4015 u72 72),Z7517,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1409,(R (R (R Z4823 u60 60) u72 72) u124 124),Z1409,Z1409⟩,⟨Z2218,Z5642,Z2218,Z2218⟩,⟨Z2942,Z6442,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 (R Z3315 u124 124) 128),Z6757,(R u1 Z43 1)⟩,⟨(R u84 Z1021 84),(R (R Z4358 u60 60) u124 124),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1606,Z5174,Z1606,Z1606⟩,⟨Z2382,Z5810,Z2382,Z2382⟩⟩,⟨⟨Z282,Z3559,Z6982,Z282⟩,⟨Z1171,(R Z4558 u103 103),Z1171,Z1171⟩,⟨Z1833,Z5424,Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z5984,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z504,Z3821,Z7239,Z504⟩,⟨Z1336,Z4716,Z1336,Z1336⟩,⟨(R u40 Z2052 40),Z5542,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2787,Z6240,Z2787,Z2787⟩⟩,⟨⟨Z722,(R Z4047 u72 72),Z7636,Z722⟩,⟨(R u29 Z1470 29),(R Z4852 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2240,(R Z5682 u103 103),Z2240,Z2240⟩,⟨(R Z2996 u124 124),Z6482,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3357,Z6819,(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),(R (R Z4411 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5213,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2424 109),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z314,Z3616,Z7059,Z314⟩,⟨Z1200,Z4608,Z1200,Z1200⟩,⟨(R u109 Z1905 109),(R (R Z5461 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2615 113),Z6030,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z531,Z3875,Z7311,Z531⟩,⟨Z1359,(R Z4763 u72 72),Z1359,Z1359⟩,⟨Z2151,(R (R Z5574 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2831,Z6288,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z819 80),Z4174,Z7690,(R u80 Z819 80)⟩,⟨(R u93 Z1496 93),(R (R Z4879 u72 72) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2290 u76 76),(R Z5717 u103 103),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3043,Z6536,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3452,Z6854,(R u65 Z128 65)⟩,⟨Z1111,Z4470,Z1111,Z1111⟩,⟨Z1754,(R (R Z5255 u60 60) u124 124),Z1754,Z1754⟩,⟨(R u49 Z2502 49),(R (R Z5847 u60 60) u124 124),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z356,Z3684,Z7108,Z356⟩,⟨(R u84 Z1228 84),(R (R (R Z4637 u60 60) u103 103) u124 124),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z1971 u104 104),(R (R (R Z5485 u60 60) u103 103) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2720 113),Z6086,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z569 12),(R Z3982 u72 72),Z7390,(R u12 Z569 12)⟩,⟨Z1383,(R Z4804 u72 72),Z1383,Z1383⟩,⟨Z2182,Z5601,Z2182,Z2182⟩,⟨(R u116 Z2873 116),Z6388,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨(R Z904 u20 20),Z4214,Z7761,(R Z904 u20 20)⟩,⟨(R u93 Z1528 93),(R (R (R Z4902 u60 60) u72 72) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2316 109),(R (R Z5747 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3179 u64 64),Z6594,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u128 Z3195 128),Z6640,(R u1 Z12 1)⟩,⟨(R u84 Z922 84),Z4234,Z7789,(R u84 Z922 84)⟩,⟨(R u93 Z1533 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2321 109),(R (R Z5758 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u12 Z156 12),Z3460,Z6874,(R u12 Z156 12)⟩,⟨Z1120,Z4492,Z1120,Z1120⟩,⟨Z1761,Z5275,Z1761,Z1761⟩,⟨(R u113 Z2509 113),Z5852,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z365,Z3708,Z7116,Z365⟩,⟨Z1236,(R Z4644 u103 103),Z1236,Z1236⟩,⟨(R Z1976 u104 104),Z5492,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2748,Z6102,Z2748,Z2748⟩⟩,⟨⟨(R u12 Z580 12),(R Z3994 u72 72),Z7494,(R u12 Z580 12)⟩,⟨Z1394,(R (R (R Z4810 u60 60) u72 72) u124 124),Z1394,Z1394⟩,⟨Z2187,Z5619,Z2187,Z2187⟩,⟨Z2893,Z6410,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 Z3298 128),Z6724,(R u65 Z31 65)⟩,⟨(R u84 Z970 84),Z4327,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1580 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2339 45),(R Z5791 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z247,Z3527,Z6950,Z247⟩,⟨Z1146,Z4534,Z1146,Z1146⟩,⟨Z1815,(R (R Z5304 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u49 Z2530 49),(R (R Z5872 u60 60) u124 124),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u12 Z460 12),Z3765,Z7183,(R u12 Z460 12)⟩,⟨Z1309,(R (R Z4699 u60 60) u124 124),Z1309,Z1309⟩,⟨(R u40 Z2040 40),(R (R Z5518 u60 60) u124 124),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2774,Z6186,Z2774,Z2774⟩⟩,⟨⟨(R Z692 u16 16),(R Z4023 u72 72),Z7547,(R Z692 u16 16)⟩,⟨Z1414,(R Z4829 u72 72),Z1414,Z1414⟩,⟨Z2224,(R (R Z5651 u60 60) u124 124),Z2224,Z2224⟩,⟨(R Z2970 u60 60),Z6452,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3320,Z6770,(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1028 84) 116),Z4382,(R u116 (R u84 Z1028 84) 116),(R u116 (R u84 Z1028 84) 116)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5180 u60 60) u124 124),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 Z2393 45),Z5816,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z293,Z3574,Z7002,Z293⟩,⟨Z1184,(R (R Z4579 u60 60) u124 124),Z1184,Z1184⟩,⟨(R u116 Z1852 116),Z5433,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u49 Z2588 49),Z5994,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z509 u76 76),Z3837,Z7250,(R Z509 u76 76)⟩,⟨Z1345,(R (R Z4726 u60 60) u124 124),Z1345,Z1345⟩,⟨(R u45 Z2084 45),Z5553,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2802,Z6252,Z2802,Z2802⟩⟩,⟨⟨(R Z748 u16 16),Z4134,Z7645,(R Z748 u16 16)⟩,⟨(R u93 Z1485 93),(R Z4859 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u12 Z2246 12),(R (R Z5695 u60 60) u124 124),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3016,Z6498,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3373,Z6829,(R u1 Z101 1)⟩,⟨(R u93 Z1088 93),Z4426,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5220,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5834 u103 103),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨Z324,Z3632,Z7084,Z324⟩,⟨Z1209,Z4616,Z1209,Z1209⟩,⟨(R u40 Z1936 40),(R (R Z5470 u60 60) u124 124),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u116 (R u84 Z2664 84) 116),Z6050,(R u116 (R u84 Z2664 84) 116),(R u116 (R u84 Z2664 84) 116)⟩⟩,⟨⟨Z556,Z3880,Z7336,Z556⟩,⟨Z1365,(R Z4771 u72 72),Z1365,Z1365⟩,⟨Z2161,Z5580,Z2161,Z2161⟩,⟨(R Z2838 u103 103),Z6358,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4182,Z7713,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1501 29),(R Z4887 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2297 45),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3048 u124 124),Z6554,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3232 u64 64),Z6678,(R u65 Z19 65)⟩,⟨Z927,(R (R Z4241 u60 60) u124 124),Z7830,Z927⟩,⟨Z1552,Z5105,Z1552,Z1552⟩,⟨(R u109 Z2325 109),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3465,Z6890,(R u84 Z183 84)⟩,⟨Z1131,(R (R Z4502 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1770,Z5283,Z1770,Z1770⟩,⟨(R u113 Z2513 113),Z5859,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3719,Z7124,(R Z374 u16 16)⟩,⟨(R Z1251 u72 72),(R (R Z4662 u60 60) u124 124),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u40 Z1987 40),Z5499,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2754,Z6122,Z2754,Z2754⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4002 u72 72),Z7505,(R (R u12 Z587 12) u16 16)⟩,⟨Z1401,(R Z4816 u72 72),Z1401,Z1401⟩,⟨Z2198,(R Z5627 u103 103),Z2198,Z2198⟩,⟨Z2916,Z6422,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 Z3305 128),Z6741,(R u1 Z36 1)⟩,⟨Z980,(R Z4338 u103 103),Z980,Z980⟩,⟨(R u93 Z1590 93),(R Z5165 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2359 109),Z5798,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z263,Z3540,Z6960,Z263⟩,⟨Z1153,(R (R Z4542 u60 60) u124 124),Z1153,Z1153⟩,⟨Z1820,Z5308,Z1820,Z1820⟩,⟨(R u116 (R u113 Z2550 113) 116),Z5962,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z478,Z3774,Z7212,Z478⟩,⟨Z1323,Z4706,Z1323,Z1323⟩,⟨(R u40 Z2044 40),Z5527,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2778,Z6198,Z2778,Z2778⟩⟩,⟨⟨Z696,(R Z4035 u72 72),Z7590,Z696⟩,⟨Z1440,(R Z4836 u72 72),Z1440,Z1440⟩,⟨Z2231,(R Z5664 u103 103),Z2231,Z2231⟩,⟨Z2989,Z6460,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3333,Z6795,(R u65 Z68 65)⟩,⟨(R u84 Z1032 84),(R Z4390 u103 103),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5186,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2397 45),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3593,Z7039,(R Z297 u72 72)⟩,⟨Z1191,(R Z4590 u103 103),Z1191,Z1191⟩,⟨Z1859,Z5439,Z1859,Z1859⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6010,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨(R u12 Z513 12),Z3856,Z7258,(R u12 Z513 12)⟩,⟨Z1350,(R Z4754 u72 72),Z1350,Z1350⟩,⟨(R u109 Z2116 109),(R Z5561 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2810,Z6260,Z2810,Z2810⟩⟩,⟨⟨(R u80 Z758 80),Z4156,Z7668,(R u80 Z758 80)⟩,⟨(R u93 Z1489 93),(R (R Z4868 u72 72) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u12 Z2257 12),Z5700,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3023 u60 60),Z6514,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3385,Z6835,(R u65 Z115 65)⟩,⟨Z1099,Z4446,Z1099,Z1099⟩,⟨Z1735,Z5231,Z1735,Z1735⟩,⟨(R u49 Z2490 49),(R (R Z5840 u60 60) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3642,Z7090,(R Z347 u72 72)⟩,⟨Z1216,(R Z4624 u103 103),Z1216,Z1216⟩,⟨Z1956,(R (R Z5478 u60 60) u124 124),Z1956,Z1956⟩,⟨(R (R u116 Z2675 116) u124 124),Z6060,(R (R u116 Z2675 116) u124 124),(R (R u116 Z2675 116) u124 124)⟩⟩,⟨⟨(R Z560 u76 76),Z3884,Z7348,(R Z560 u76 76)⟩,⟨Z1374,(R Z4780 u72 72),Z1374,Z1374⟩,⟨Z2175,(R (R Z5585 u60 60) u124 124),Z2175,Z2175⟩,⟨Z2844,Z6366,Z2844,Z2844⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4188,Z7734,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1505 29),(R Z4894 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2302 45),Z5738,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6574,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3242 128),Z6684,(R u65 Z23 65)⟩,⟨(R Z957 u20 20),Z4247,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1556 29),Z5122,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2330 45),Z5778,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z218,Z3493,Z6912,Z218⟩,⟨Z1138,Z4510,Z1138,Z1138⟩,⟨Z1789,(R Z5288 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2517 113),Z5864,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3735,Z7143,(R u65 Z434 65)⟩,⟨(R u93 Z1281 93),Z4671,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 Z2032 40),(R (R Z5503 u60 60) u124 124),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2763,Z6134,Z2763,Z2763⟩⟩,⟨⟨Z618,(R Z4012 u72 72),Z7510,Z618⟩,⟨Z1406,(R Z4820 u72 72),Z1406,Z1406⟩,⟨Z2211,(R (R Z5635 u60 60) u124 124),Z2211,Z2211⟩,⟨(R u113 Z2933 113),Z6434,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 (R Z3312 u124 124) 128),Z6753,(R u1 Z40 1)⟩,⟨(R u84 Z1018 84),Z4350,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1594 93),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2363 109),Z5807,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z270,Z3547,Z6977,Z270⟩,⟨Z1167,Z4550,Z1167,Z1167⟩,⟨Z1827,Z5421,Z1827,Z1827⟩,⟨(R u113 Z2554 113),Z5978,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z495,Z3816,Z7233,Z495⟩,⟨Z1330,(R (R Z4711 u60 60) u124 124),Z1330,Z1330⟩,⟨(R u40 Z2048 40),Z5537,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2782,Z6218,Z2782,Z2782⟩⟩,⟨⟨(R u80 Z711 80),(R Z4042 u72 72),Z7614,(R u80 Z711 80)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z4842 u72 72),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2237,Z5674,Z2237,Z2237⟩,⟨(R Z2993 u124 124),Z6476,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3351,Z6811,Z87⟩,⟨(R u84 Z1036 84),Z4406,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R Z5191 u60 60) u124 124),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u109 Z2412 109),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z308,Z3613,Z7054,Z308⟩,⟨Z1197,Z4599,Z1197,Z1197⟩,⟨Z1871,Z5448,Z1871,Z1871⟩,⟨(R u113 Z2612 113),Z6018,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u12 Z522 12),Z3868,Z7290,(R u12 Z522 12)⟩,⟨Z1356,(R Z4758 u72 72),Z1356,Z1356⟩,⟨Z2133,(R Z5565 u103 103),Z2133,Z2133⟩,⟨Z2820,Z6278,Z2820,Z2820⟩⟩,⟨⟨(R u80 Z806 80),Z4162,Z7679,(R u80 Z806 80)⟩,⟨(R u93 Z1493 93),(R Z4874 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2270,(R (R Z5706 u60 60) u124 124),Z2270,Z2270⟩,⟨Z3038,Z6524,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3433,Z6846,(R u65 Z125 65)⟩,⟨Z1107,Z4462,Z1107,Z1107⟩,⟨Z1750,Z5247,Z1750,Z1750⟩,⟨(R u49 Z2495 49),(R (R Z5844 u60 60) u124 124),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3649,Z7095,(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1224 u20 20),(R Z4632 u103 103),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1968,(R Z5482 u103 103),Z1968,Z1968⟩,⟨(R u113 Z2713 113),Z6074,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z564,(R Z3978 u72 72),Z7363,Z564⟩,⟨Z1380,(R Z4799 u72 72),Z1380,Z1380⟩,⟨Z2179,(R (R Z5595 u60 60) u124 124),Z2179,Z2179⟩,⟨(R u116 Z2867 116),Z6382,(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4206,Z7750,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1509 29),(R Z4899 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2313 109),(R (R Z5744 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6586,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3263,Z6717,(R u65 Z27 65)⟩,⟨Z962,Z4318,Z962,Z962⟩,⟨(R u29 Z1566 29),Z5132,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2335 45),(R (R Z5786 u60 60) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3500,Z6927,(R u65 Z232 65)⟩,⟨Z1142,(R Z4523 u103 103),Z1142,Z1142⟩,⟨Z1811,Z5298,Z1811,Z1811⟩,⟨Z2522,Z5868,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z447 65),Z3760,Z7165,(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),(R (R Z4684 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u40 Z2036 40),Z5508,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2770,Z6172,Z2770,Z2770⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4016 u72 72),Z7522,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1410,(R Z4824 u72 72),Z1410,Z1410⟩,⟨Z2219,(R (R Z5644 u60 60) u124 124),Z2219,Z2219⟩,⟨Z2946,Z6444,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 (R Z3316 u124 124) 128),Z6759,(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1022 84) 116),(R (R Z4359 u60 60) u124 124),(R u116 (R u84 Z1022 84) 116),(R u116 (R u84 Z1022 84) 116)⟩,⟨Z1611,(R (R Z5175 u60 60) u124 124),Z1611,Z1611⟩,⟨(R u45 Z2383 45),(R (R Z5811 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z283,Z3563,Z6985,Z283⟩,⟨Z1172,(R Z4560 u103 103),Z1172,Z1172⟩,⟨(R u40 Z1836 40),Z5426,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2558 113),Z5986,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z505,Z3823,Z7241,Z505⟩,⟨Z1337,Z4718,Z1337,Z1337⟩,⟨(R u40 Z2053 40),(R Z5543 u103 103),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2792,Z6242,Z2792,Z2792⟩⟩,⟨⟨Z724,Z4122,Z7638,Z724⟩,⟨(R u29 Z1473 29),(R Z4854 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2241,(R (R (R Z5684 u60 60) u103 103) u124 124),Z2241,Z2241⟩,⟨(R Z2998 u124 124),Z6486,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3359,Z6820,(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z4414,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5216,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2433 u103 103),(R Z5830 u103 103),(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z320,Z3617,Z7061,Z320⟩,⟨Z1201,(R (R Z4610 u60 60) u124 124),Z1201,Z1201⟩,⟨(R u109 Z1906 109),Z5463,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2616 113),Z6034,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z550,Z3876,Z7313,Z550⟩,⟨Z1360,(R (R (R Z4765 u60 60) u72 72) u124 124),Z1360,Z1360⟩,⟨Z2152,Z5576,Z2152,Z2152⟩,⟨(R Z2834 u103 103),Z6350,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4175,Z7695,(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1497 93),(R (R (R (R Z4880 u60 60) u72 72) u103 103) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5720,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3044,Z6542,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3454,Z6864,(R u65 Z129 65)⟩,⟨Z1114,Z4474,Z1114,Z1114⟩,⟨Z1755,Z5263,Z1755,Z1755⟩,⟨(R u49 Z2505 49),Z5848,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u40 Z357 40),Z3689,Z7109,(R u40 Z357 40)⟩,⟨Z1229,(R (R (R Z4638 u60 60) u103 103) u124 124),Z1229,Z1229⟩,⟨(R Z1972 u104 104),(R Z5486 u103 103),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2726 113),Z6090,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u12 Z573 12),(R Z3983 u72 72),Z7395,(R u12 Z573 12)⟩,⟨Z1384,(R (R Z4805 u72 72) u103 103),Z1384,Z1384⟩,⟨Z2183,Z5603,Z2183,Z2183⟩,⟨(R u128 Z2875 128),Z6392,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R Z906 u20 20),Z4218,Z7777,(R Z906 u20 20)⟩,⟨(R u93 Z1529 93),(R Z4903 u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2317 109),(R (R Z5750 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3180 u64 64),Z6596,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39036 ok39036)
