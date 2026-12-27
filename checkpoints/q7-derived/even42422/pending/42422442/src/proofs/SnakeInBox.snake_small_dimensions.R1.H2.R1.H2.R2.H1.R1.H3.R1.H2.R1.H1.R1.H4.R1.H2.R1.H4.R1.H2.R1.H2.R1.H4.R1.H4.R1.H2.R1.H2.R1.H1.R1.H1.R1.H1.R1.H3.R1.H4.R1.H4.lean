import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s35718 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13798700558169410289718) (lf 127555697705016) (lf 57349)) (node (lf 48929945329673) (lf 864783498371137576) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651925158) (lf 963856087936253980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 1044920335231418382) (lf 1761367) (lf 1761367))) (node (node (lf 13355901063) (lf 3162391) (lf 9445624786226239815748) (lf 13355901063)) (node (lf 88255274414891845003001860) (lf 13423370312) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548445) (lf 95668786282536) (lf 1548445) (lf 1548445)) (node (lf 1827037) (lf 1098969578946330662) (lf 1827037) (lf 1827037))) (node (node (lf 95118293049477) (lf 3408207) (lf 95118293049477) (lf 95118293049477)) (node (lf 128105521160329) (lf 7895990169053459496976) (lf 128105521160329) (lf 128105521160329)) (node (lf 127008023044231) (lf 109962840309806) (lf 127008023044231) (lf 127008023044231)) (node (lf 106994141370981130044981282) (lf 7305586267904576503816) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 29139004465157) (lf 878297594512916496) (lf 29139004465157) (lf 29139004465157)) (node (lf 532521) (lf 8265006119719660945432) (lf 532521) (lf 532521)) (node (lf 14832738445) (lf 117661166649416) (lf 14832738445) (lf 14832738445)) (node (lf 128108541542600) (lf 130851414065166) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 1597575) (lf 140753864720572) (lf 130855172161606) (lf 1597575)) (node (lf 828746454143238280) (lf 819749693805658147) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719541) (lf 7084324430306089467934) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441649815) (lf 1098963531162615828) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 84122371432581) (lf 3178789) (lf 84122371432581) (lf 84122371432581)) (node (lf 88858040197222780681601030) (lf 14362001475) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564847) (lf 6641611587432091074604) (lf 1564847) (lf 1564847)) (node (lf 6241820701) (lf 1071964473856475204) (lf 6241820701) (lf 6241820701))) (node (node (lf 43433863536651) (lf 3342681) (lf 43433863536651) (lf 43433863536651)) (node (lf 3020201997) (lf 9664315408) (lf 3020201997) (lf 3020201997)) (node (lf 57730333745161) (lf 7527136372163099492404) (lf 57730333745161) (lf 57730333745161)) (node (lf 8929278100447367282850) (lf 7969732104954111623176) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117110136316053) (lf 878297595049787416) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325255864357) (lf 7084261378811794538524) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101141137) (lf 129752774959212) (lf 15101141137) (lf 15101141137)) (node (lf 13429720636300764741676) (lf 7231862348601457147924) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 4630683653) (lf 2105569) (lf 135255768875116) (lf 4630683653)) (node (lf 10478164998020038606868) (lf 878307492130979886) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499739) (lf 7527091324072197799966) (lf 499739) (lf 499739)) (node (lf 48934106603545) (lf 12349038648) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 1006739467) (lf 3359031) (lf 1006739467) (lf 1006739467)) (node (lf 8486322021408760414342) (lf 83572547584016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 680003) (lf 100067101294636) (lf 680003) (lf 680003)) (node (lf 6376054863) (lf 1098997066737025112) (lf 6376054863) (lf 6376054863))) (node (node (lf 783713206245908614) (lf 3178857) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3154436111) (lf 7526983234382605828120) (lf 3154436111) (lf 3154436111)) (node (lf 119310502109321) (lf 7822284278442500816950) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676933) (lf 9002902895471056437256) (lf 15906676933) (lf 15906676933))) (node (node (lf 47830836371475) (lf 878297595318222876) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702859460773) (lf 7084324429206577840156) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 972862740790706184) (lf 1744981) (lf 1744981)) (node (lf 1056879) (lf 118757322850326) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2617319431) (lf 3227913) (lf 8707755005684329529380) (lf 2617319431)) (node (lf 855771350710796430) (lf 12214362166) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 855787295240175770) (lf 10603839518) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 119311441666201) (lf 747687708499165220) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 24740957888517) (lf 3227973) (lf 24740957888517) (lf 24740957888517)) (node (lf 31338833158153) (lf 6715371526736136437776) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111478853765) (lf 7527082325669036064814) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585337444088905816) (lf 8707493781512778776584) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 7895981166252251250712) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132458639373) (lf 918839882334961728) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040927463) (lf 129751768203276) (lf 16040927463) (lf 16040927463))) (node (node (lf 118208171532423) (lf 878296495940796446) (lf 118208171532423) (lf 118208171532423)) (node (lf 93694038668630720082395158) (lf 98966515908636) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 117112149942421) (lf 972862741059141644) (lf 117112149942421) (lf 117112149942421)) (node (lf 1675403390463279156) (lf 129753378816036) (lf 1675403390463279156) (lf 1675403390463279156))))) (node (node (node (node (lf 90119) (lf 16577781943) (lf 140749837434936) (lf 90119)) (node (lf 10330573028832560988180) (lf 918826693899681832) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653868811560468630) (lf 123155772080156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 47834326425623) (lf 1107970730014720014) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 79790579942186610048679940) (lf 3424537) (lf 9445804930211334963268) (lf 79790579942186610048679940)) (node (lf 125905692598437) (lf 13690830915) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592287) (lf 7822239234749645635624) (lf 4362592287) (lf 4362592287)) (node (lf 1827027) (lf 891813891691561016) (lf 1827027) (lf 1827027))) (node (node (lf 6346382602072256233604) (lf 3391829) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1044936279962468488) (lf 7527082309176361648144) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8486466154191170060422) (lf 112161863598126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876163) (lf 101164197019656) (lf 1876163) (lf 1876163))) (node (node (lf 83418980840616371454885892) (lf 900827137522073616) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466419) (lf 112160387203096) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 116561923440716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 128108541313192) (lf 9445561706144642564110) (lf 128108541313192) (lf 128108541313192)))) (node (node (node (lf 1335443) (lf 17249001695) (lf 127557845188696) (lf 1335443)) (node (lf 972878684850667656) (lf 900814488306475052) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288719513) (lf 7895981169550786134046) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804653068487) (lf 747682760361295894) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 110512261111941) (lf 3309861) (lf 110512261111941) (lf 110512261111941)) (node (lf 100617059377319) (lf 15033983072) (lf 100617059377319) (lf 100617059377319)) (node (lf 8657575993) (lf 7822203208151649861676) (lf 8657575993) (lf 8657575993)) (node (lf 1843421) (lf 1153029267149291588) (lf 1843421) (lf 1843421))) (node (node (lf 81605370723237347941498886) (lf 3473755) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 95119232770189) (lf 5829873772398985314328) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147973) (lf 7896107282434980642868) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258181) (lf 9445471630853560107016) (lf 7047258181) (lf 7047258181))) (node (node (lf 117110136283269) (lf 83568118751256) (lf 117110136283269) (lf 117110136283269)) (node (lf 93091568025198314593337380) (lf 7895918118056491204636) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15034024080) (lf 698136016694919176) (lf 15034024080) (lf 15034024080)) (node (lf 15906676941) (lf 9445471637450629873684) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 140753863966836) (lf 11074084997)) (node (lf 846763051944411276) (lf 107214061289518) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1007679) (lf 100066161770526) (lf 1007679) (lf 1007679)) (node (lf 53332287332425) (lf 13288824902) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 13624254603) (lf 3277113) (lf 13624254603) (lf 13624254603)) (node (lf 31338833174565) (lf 7084252365015470014480) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728707) (lf 7896071249239915102252) (lf 1728707) (lf 1728707)) (node (lf 1843423) (lf 1071984265065775208) (lf 1843423) (lf 1843423))) (node (node (lf 1140973581) (lf 3244397) (lf 1140973581) (lf 1140973581)) (node (lf 96218744414351) (lf 6346436649659320827928) (lf 96218744414351) (lf 96218744414351)) (node (lf 15638012041) (lf 109963377180726) (lf 15638012041) (lf 15638012041)) (node (lf 15369543845) (lf 9445705818034183798792) (lf 15369543845) (lf 15369543845))) (node (node (lf 87421443301523) (lf 864776894858919964) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424759956) (lf 94568469331996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610181) (lf 1098963530357309448) (lf 64327403610181) (lf 64327403610181)) (node (lf 1056873) (lf 7305649325995941199894) (lf 1056873) (lf 1056873)))) (node (node (node (lf 4764852231) (lf 3457291) (lf 9445705833427346587684) (lf 4764852231)) (node (lf 8191210140077751713934) (lf 918841539252813888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575901) (lf 123155906297886) (lf 4362575901) (lf 4362575901)) (node (lf 123709622395033) (lf 972867689868099620) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 86321394720907) (lf 3162439) (lf 86321394720907) (lf 86321394720907)) (node (lf 7046897705) (lf 92368640737296) (lf 7046897705) (lf 7046897705)) (node (lf 7822338331541218279556) (lf 7527091332868290822190) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345474265) (lf 6124958618387998687240) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 7748434236364146507923) (lf 107212584542232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362461225) (lf 95667712540696) (lf 4362461225) (lf 4362461225)) (node (lf 12249124496039062568972) (lf 963875879145553984) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577847527) (lf 7305649320498383061004) (lf 16577847527) (lf 16577847527))) (node (node (lf 7896026205551489900690) (lf 918841536971112478) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802102669491) (lf 7896026204447548293148) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771141) (lf 1098963530625744908) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662549) (lf 101166210285606) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1106053) (lf 1007723) (lf 129755526299716) (lf 1106053)) (node (lf 119307280507029) (lf 1008913530189774888) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737953558569) (lf 7084306415907579953182) (lf 35737953558569) (lf 35737953558569)) (node (lf 103366625961301253300994070) (lf 747682760227078164) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 79791760605869320014209030) (lf 3440925) (lf 9002983994349209714758) (lf 79791760605869320014209030)) (node (lf 125906229502117) (lf 117653516173379) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 105564391079976) (lf 12953575607) (lf 12953575607)) (node (lf 1728667) (lf 1107986673805738040) (lf 1728667) (lf 1728667))) (node (node (lf 7527046286980775231620) (lf 3408215) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11611234443) (lf 100065222246416) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 7896161322331974303790) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892547) (lf 127552476479496) (lf 1892547) (lf 1892547))) (node (node (lf 99516339626131) (lf 10939924496) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 116558433779736) (lf 12148170899) (lf 12148170899)) (node (lf 12322920488879339946054) (lf 14362001486) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040960235) (lf 101165002326036) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 872488965) (lf 16040845503) (lf 135254426697816) (lf 872488965)) (node (lf 253979) (lf 94568939372588) (lf 253979) (lf 253979)) (node (lf 101716973658265) (lf 7895990176750040891422) (lf 101716973658265) (lf 101716973658265)) (node (lf 8191327264458147414166) (lf 1044920335768289302) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 110512261243017) (lf 3227943) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875314855) (lf 6346364587667236257808) (lf 127005875314855) (lf 127005875314855)) (node (lf 1153027620231151800) (lf 810742496161595436) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14832803997) (lf 1062958374113345606) (lf 14832803997) (lf 14832803997))) (node (node (lf 96216999387271) (lf 3408225) (lf 96216999387271) (lf 96216999387271)) (node (lf 130303739076749) (lf 6715317487938654404632) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490512009) (lf 7896125296833490157620) (lf 13490512009) (lf 13490512009)) (node (lf 7852564549) (lf 9002758780282980319240) (lf 7852564549) (lf 7852564549))) (node (node (lf 7822230218758660702340) (lf 13087473688) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 99517816152213) (lf 6420223628153316507676) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704933395) (lf 9127813128) (lf 5704933395) (lf 5704933395)) (node (lf 1957999) (lf 7969822183543728963604) (lf 1957999) (lf 1957999)))) (node (node (node (lf 13221601413) (lf 3260675) (lf 7969741127546529169444) (lf 13221601413)) (node (lf 8117414155484147122316) (lf 878307492533633076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548459) (lf 7896071241543333707806) (lf 1548459) (lf 1548459)) (node (lf 12691792317210438565912) (lf 15570526312) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2751782921) (lf 6346391609265000529936) (lf 2751782921) (lf 2751782921)) (node (lf 46734412128261) (lf 918828887218683948) (lf 46734412128261) (lf 46734412128261)) (node (lf 1826975) (lf 1099008061853302892) (lf 1826975) (lf 1826975))) (node (node (lf 9731956877) (lf 3482023) (lf 9731956877) (lf 9731956877)) (node (lf 131404458746023) (lf 7379454317788934766616) (lf 131404458746023) (lf 131404458746023)) (node (lf 5302231115) (lf 112162400469046) (lf 5302231115) (lf 5302231115)) (node (lf 7047274567) (lf 9445804897225986129928) (lf 7047274567) (lf 7047274567))) (node (node (lf 100615985504407) (lf 954870333855924252) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499191) (lf 7527055294175667142684) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 698139315498287116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662547) (lf 8707836062781040951318) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 9597689991) (lf 3293453) (lf 8560262118987189125158) (lf 9597689991)) (node (lf 1368227) (lf 1008911876090257472) (lf 1368227) (lf 1368227)) (node (lf 12953559213) (lf 7822194198753371848744) (lf 12953559213) (lf 12953559213)) (node (lf 1008925627905540248) (lf 1098968479434702884) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 112710479093899) (lf 3293511) (lf 112710479093899) (lf 112710479093899)) (node (lf 92919941079177) (lf 7084324422609508073488) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 7379562416274619760686) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 81372987424776) (lf 843877) (lf 843877))) (node (node (lf 46730922074131) (lf 702640711203520528) (lf 46730922074131) (lf 46730922074131)) (node (lf 385041) (lf 98966247473176) (lf 385041) (lf 385041)) (node (lf 15906480331) (lf 116561118134336) (lf 15906480331) (lf 15906480331)) (node (lf 16577781927) (lf 82472901722126) (lf 16577781927) (lf 16577781927))) (node (node (lf 1253401) (lf 10603749406) (lf 1253401) (lf 1253401)) (node (lf 135802102669479) (lf 864776895597117468) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 698140415144149006) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443547829) (lf 127554489745446) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1597573) (lf 17248919741) (lf 140750642741316) (lf 1597573)) (node (lf 101715094446217) (lf 783720904101576748) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953542169) (lf 92369580261406) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441748119) (lf 972862741596012564) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 110510650499207) (lf 3408159) (lf 9003074076237361938520) (lf 110510650499207)) (node (lf 8412490009117514285188) (lf 1008922871206674499) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292335) (lf 11274928168) (lf 12819292335) (lf 12819292335)) (node (lf 6510321749) (lf 972885282054144068) (lf 6510321749) (lf 6510321749))) (node (node (lf 43432789811215) (lf 3178841) (lf 43432789811215) (lf 43432789811215)) (node (lf 8633859947400709554314) (lf 105562780467216) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 123156980039726) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925283) (lf 135249057988616) (lf 1925283) (lf 1925283))) (node (node (lf 99516339658901) (lf 711652308504789016) (lf 99516339658901) (lf 99516339658901)) (node (lf 16308920467) (lf 6198817663272125448220) (lf 16308920467) (lf 16308920467)) (node (lf 12322920488879339913230) (lf 123159664394326) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943787) (lf 127553281785876) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 1409392645) (lf 140753462083774) (lf 135255500439656) (lf 1409392645)) (node (lf 1269907) (lf 11544059948) (lf 1269907) (lf 1269907)) (node (lf 833265998702641304) (lf 7527082316872943042590) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9076798001593970114710) (lf 11007123492) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 7379454317793297612932) (lf 3162411) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 127005875298439) (lf 7084234350616960499728) (lf 127005875298439) (lf 127005875298439)) (node (lf 1597507) (lf 7527091331768779194412) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 1153030366660919366) (lf 1826911) (lf 1826911))) (node (node (lf 6420178585566483398790) (lf 3514795) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1062952877763674252) (lf 85772107743256) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14564270277) (lf 123157382692916) (lf 14564270277) (lf 14564270277)) (node (lf 16443580645) (lf 9445615746041636225032) (lf 16443580645) (lf 16443580645))) (node (node (lf 30238650343447) (lf 878294296783290396) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973625493) (lf 92369446043676) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 882790748243132424) (lf 16309215443) (lf 16309215443)) (node (lf 131407344877742) (lf 9445705824631253565460) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 9445561718239270469668) (lf 7231862348606289805445)) (node (lf 10551960982613777399830) (lf 13087703092) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564827) (lf 7896125284738862252062) (lf 1564827) (lf 1564827)) (node (lf 119311441764553) (lf 16510050422) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 42333143932939) (lf 3522881) (lf 42333143932939) (lf 42333143932939)) (node (lf 57727112241161) (lf 7379409277394614468624) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 116559775957036) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348696) (lf 1108019659154571380) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 1071961176664260774) (lf 6420241640352802766872) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 13758980235) (lf 8265105215404137693238) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 90169349013516) (lf 7449927719) (lf 7449927719))) (node (node (lf 118209782161559) (lf 10469531676) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424767508503) (lf 6715425576528734748700) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307530437) (lf 747682759690207244) (lf 119311307530437) (lf 119311307530437)) (node (lf 16309182643) (lf 107763145932836) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 10134610055) (lf 3522835) (lf 8560181064089500958776) (lf 10134610055)) (node (lf 29140078370853) (lf 109956397858883) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685058205) (lf 6641611585233067819048) (lf 12685058205) (lf 12685058205)) (node (lf 778323) (lf 972868789379727398) (lf 778323) (lf 778323))) (node (node (lf 112709673787525) (lf 3391821) (lf 112709673787525) (lf 112709673787525)) (node (lf 128104447402121) (lf 6715398548333900709904) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217785703672605851654) (lf 7896071250339426730030) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942183) (lf 8707529810309797806088) (lf 942183) (lf 942183))) (node (node (lf 29139004497941) (lf 878294295977984016) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362444817) (lf 7527136356769936703512) (lf 4362444817) (lf 4362444817)) (node (lf 14832738501) (lf 112163608428616) (lf 14832738501) (lf 14832738501)) (node (lf 7047028777) (lf 108861181181966) (lf 7047028777) (lf 7047028777))) (node (node (lf 31337759301641) (lf 878296496611885096) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968418967) (lf 109961632350236) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002018649834406036) (lf 828747553117241358) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 140748629475366) (lf 2023543) (lf 2023543)))))) (node (node (node (node (node (lf 90117) (lf 16577880279) (lf 129754720993336) (lf 90117)) (node (lf 48932092846101) (lf 878307491728326696) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653869361651925142) (lf 10469621788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254343) (lf 1062934733740933134) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 13356032135) (lf 3277079) (lf 8560262135479863541828) (lf 13356032135)) (node (lf 88255274414894044026257412) (lf 954875276826345539) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 7822230227550390878248) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 1107976778201088038) (lf 1810643) (lf 1810643))) (node (node (lf 112710479093893) (lf 3457359) (lf 112710479093893) (lf 112710479093893)) (node (lf 828755251310133384) (lf 95667175669776) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1035945575462789314) (lf 918829986730311726) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892581) (lf 8707538817509052563464) (lf 1892581) (lf 1892581))) (node (node (lf 46731190509573) (lf 864770297789153296) (lf 46731190509573) (lf 46731190509573)) (node (lf 335889) (lf 105563317338136) (lf 335889) (lf 335889)) (node (lf 15906480269) (lf 123158724870216) (lf 15906480269) (lf 15906480269)) (node (lf 128108541542568) (lf 135249460641806) (lf 128108541542568) (lf 128108541542568)))) (node (node (node (lf 1204363) (lf 140753327849660) (lf 134153707094086) (lf 1204363)) (node (lf 972861642219094152) (lf 864785697394393132) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717107974313) (lf 7527046288075924013086) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804250415255) (lf 1107970730417373204) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 92918464454789) (lf 3195173) (lf 92918464454789) (lf 92918464454789)) (node (lf 88859811120685952419553314) (lf 14362894422) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1564831) (lf 6715398563727063498796) (lf 1564831) (lf 1564831)) (node (lf 6241755165) (lf 1098986071620747332) (lf 6241755165) (lf 6241755165))) (node (node (lf 43432789794823) (lf 3359067) (lf 43432789794823) (lf 43432789794823)) (node (lf 7315234853) (lf 116557896908816) (lf 7315234853) (lf 7315234853)) (node (lf 12101532535098123534404) (lf 864790089736650804) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1876069) (lf 8707601867903835865096) (lf 1876069) (lf 1876069))) (node (node (lf 99516339626117) (lf 878307490654584856) (lf 99516339626117) (lf 99516339626117)) (node (lf 64325255864341) (lf 7526983236581629083676) (lf 64325255864341) (lf 64325255864341)) (node (lf 15034056904) (lf 130852286586990) (lf 15034056904) (lf 15034056904)) (node (lf 15906726093) (lf 7969732111551181389844) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 4630814725) (lf 2105537) (lf 135255903092846) (lf 4630814725)) (node (lf 10478164998020038606860) (lf 900827139535339566) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1007677) (lf 819741998834958366) (lf 1007677) (lf 1007677)) (node (lf 53332287348809) (lf 13153894427) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 80396297311661228071944203) (lf 3424567) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8486322024707295297670) (lf 6198808649475800924176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 7527136367765052981292) (lf 1614019) (lf 1614019)) (node (lf 6376054815) (lf 1108004265991782488) (lf 6376054815) (lf 6376054815))) (node (node (lf 783713206178758790) (lf 3211625) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7449468967) (lf 711652309242986520) (lf 7449468967) (lf 7449468967)) (node (lf 128106595131529) (lf 7896071254737473241142) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676901) (lf 8560262102494514708488) (lf 15906676901) (lf 15906676901))) (node (node (lf 47832446984211) (lf 878300893853155356) (lf 47832446984211) (lf 47832446984211)) (node (lf 134702322458773) (lf 7527046286976412385308) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972369477) (lf 1044920334828765192) (lf 48933972369477) (lf 48933972369477)) (node (lf 8657936489) (lf 127553416003606) (lf 8657936489) (lf 8657936489)))) (node (node (node (lf 4764803079) (lf 3260681) (lf 9002902910864219226148) (lf 4764803079)) (node (lf 999886538786652302) (lf 13087719478) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548349) (lf 116558836432926) (lf 1548349) (lf 1548349)) (node (lf 123709622493385) (lf 828752501791981604) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 42333143932933) (lf 3260741) (lf 42333143932933) (lf 42333143932933)) (node (lf 57728185999397) (lf 7379454313390888255504) (lf 57728185999397) (lf 57728185999397)) (node (lf 125908377247941) (lf 7822230230848925761582) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321433) (lf 5460875831733246869512) (lf 15101321433) (lf 15101321433))) (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (node (lf 4362461229) (lf 94568200896536) (lf 4362461229) (lf 4362461229)) (node (lf 59928551661581) (lf 7822338327135587500096) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 130851279847436) (lf 16577798375) (lf 16577798375))) (node (node (lf 118209782210711) (lf 878300893987373086) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407855638) (lf 7084369465202851627036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319253) (lf 1044920335097200652) (lf 134704470319253) (lf 134704470319253)) (node (lf 1675403390463148084) (lf 130852890460196) (lf 1675403390463148084) (lf 1675403390463148084))))) (node (node (node (node (lf 548871) (lf 16577650871) (lf 108864805060676) (lf 548871)) (node (lf 10330573028832560988168) (lf 918841537642201128) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1515577) (lf 6346436652957855711262) (lf 1515577) (lf 1515577)) (node (lf 52232641372183) (lf 698140415546802196) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 79791760533807327459983364) (lf 3522841) (lf 8560262136579375169606) (lf 79791760533807327459983364)) (node (lf 99517145063557) (lf 13691805772) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309039) (lf 7896026211044618059816) (lf 4228309039) (lf 4228309039)) (node (lf 1827019) (lf 972878684984377400) (lf 1827019) (lf 1827019))) (node (node (lf 7526974222789667537028) (lf 3424597) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1044936279962452104) (lf 7822230214356251344912) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1035945575395639430) (lf 954858784151945262) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876131) (lf 107761266884616) (lf 1876131) (lf 1876131))) (node (node (lf 86321931657363) (lf 918813493921603600) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691421747) (lf 963853888912998424) (lf 3691421747) (lf 3691421747)) (node (lf 43435743043599) (lf 117661435084876) (lf 43435743043599) (lf 43435743043599)) (node (lf 128108407095464) (lf 9076870019049658892302) (lf 128108407095464) (lf 128108407095464)))) (node (node (node (lf 1597587) (lf 17248936159) (lf 129756868477016) (lf 1597587)) (node (lf 972878684850651272) (lf 900827139401121836) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717107875993) (lf 94568603549726) (lf 101717107875993) (lf 101717107875993)) (node (lf 122609976533143) (lf 882790749182656534) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 92919001391241) (lf 3326245) (lf 92919001391241) (lf 92919001391241)) (node (lf 96218610196615) (lf 5756068777307456864272) (lf 96218610196615) (lf 96218610196615)) (node (lf 11806492703664705601592) (lf 7895990184446622285868) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101304989) (lf 1153029265337311300) (lf 15101304989) (lf 15101304989))) (node (node (lf 87420906365067) (lf 3539291) (lf 87420906365067) (lf 87420906365067)) (node (lf 130303739125925) (lf 6198808653873847435288) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 109963242962996) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258149) (lf 7305658325498614562824) (lf 7047258149) (lf 7047258149))) (node (node (lf 6641530511650192507012) (lf 954870333587488792) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973740197) (lf 8264852999531353325596) (lf 101716973740197) (lf 101716973740197)) (node (lf 123158994157712) (lf 698139315229851656) (lf 123158994157712) (lf 123158994157712)) (node (lf 15906676909) (lf 7305658332095684329492) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 13221568645) (lf 3195139) (lf 140753998184566) (lf 13221568645)) (node (lf 990878240020267148) (lf 11677319203) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 94905178124558540946620442) (lf 7527136360068471586846) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287332377) (lf 13288562758) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 11476787339) (lf 3391803) (lf 11476787339) (lf 11476787339)) (node (lf 22542605918217) (lf 7822122127965194256400) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 105564659515436) (lf 1613893) (lf 1613893)) (node (lf 15101321375) (lf 1099005862830047336) (lf 15101321375) (lf 15101321375))) (node (node (lf 1140973577) (lf 3285391) (lf 1140973577) (lf 1140973577)) (node (lf 131403384971431) (lf 6641584554839210524696) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107668906121) (lf 918834384776822838) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892455) (lf 8781713103371979554824) (lf 1892455) (lf 1892455))) (node (node (lf 100615582834835) (lf 878307490923020316) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002839869819446395028) (lf 6641611578635998052380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 1107970729612066824) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657395038999380072) (lf 7305658333195195957270) (lf 1657395038999380072) (lf 1657395038999380072)))) (node (node (node (lf 2617434119) (lf 3178765) (lf 8560118003799113007142) (lf 2617434119)) (node (lf 303139) (lf 105558351306816) (lf 303139) (lf 303139)) (node (lf 4094074909) (lf 6420241649148895789096) (lf 4094074909) (lf 4094074909)) (node (lf 1008925627905638600) (lf 1044925283906158628) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 95117487743115) (lf 3211591) (lf 95117487743115) (lf 95117487743115)) (node (lf 7046766601) (lf 6420241635954756255760) (lf 7046766601) (lf 7046766601)) (node (lf 8412634141899923931268) (lf 7896026214343152943150) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17248821469) (lf 7969633025762309292040) (lf 17248821469) (lf 17248821469))) (node (node (lf 1220629) (lf 107212852977692) (lf 1220629) (lf 1220629)) (node (lf 385065) (lf 6715425574329711493144) (lf 385065) (lf 385065)) (node (lf 12249124504285601153036) (lf 12885540928) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040911047) (lf 9445561705045130936332) (lf 16040911047) (lf 16040911047))) (node (node (lf 7896026202252887867526) (lf 107212987547678) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091751) (lf 8264961085922410414108) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307415701) (lf 1107970729880502284) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662517) (lf 107763280150566) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1138821) (lf 17248985325) (lf 130855037943876) (lf 1138821)) (node (lf 101715094462601) (lf 11274838056) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953558553) (lf 7379454321087469649950) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038939215151126) (lf 828747553519894548) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 79791760605869320014209028) (lf 3473693) (lf 9076770970644182138950) (lf 79791760605869320014209028)) (node (lf 125905692565637) (lf 117660831105102) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575599) (lf 7896107275837910876200) (lf 12953575599) (lf 12953575599)) (node (lf 1663131) (lf 1153022670079524920) (lf 1663131) (lf 1663131))) (node (node (lf 7527046286980976582788) (lf 3424599) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 15772000427) (lf 7527136352371890192400) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 8265096203806836424750) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892515) (lf 129751499767816) (lf 1892515) (lf 1892515))) (node (node (lf 117108525670547) (lf 9664225296) (lf 117108525670547) (lf 117108525670547)) (node (lf 16308936883) (lf 8265105198911463276568) (lf 16308936883) (lf 16308936883)) (node (lf 12322848423038629232654) (lf 15033172046) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 15906726091) (lf 107762072190996) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 1409359877) (lf 140753999085790) (lf 140751984918616) (lf 1409359877)) (node (lf 221203) (lf 107213927071788) (lf 221203) (lf 221203)) (node (lf 106115288604825) (lf 95668115193886) (lf 106115288604825) (lf 106115288604825)) (node (lf 9076798002144061571222) (lf 1071941933532561430) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 6198790635083801870468) (lf 3260711) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127004935774343) (lf 6420151563962208682000) (lf 127004935774343) (lf 127004935774343)) (node (lf 140750441922748) (lf 7822230229749414133804) (lf 140750441922748) (lf 140750441922748)) (node (lf 1810637) (lf 1071965573368102982) (lf 1810637) (lf 1810637))) (node (node (lf 96217938927759) (lf 3440993) (lf 96217938927759) (lf 96217938927759)) (node (lf 846771849111306380) (lf 7084252369413516525592) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906183) (lf 112162266251316) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852564517) (lf 7305793433487435923464) (lf 7852564517) (lf 7852564517))) (node (node (lf 7822230220957683957892) (lf 734173611149213724) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702322573477) (lf 6641584557038233780252) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430150867) (lf 738675560167014408) (lf 14430150867) (lf 14430150867)) (node (lf 7449731119) (lf 8560117993903508357140) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 11074183301) (lf 3293443) (lf 8560036937906308562980) (lf 11074183301)) (node (lf 1302559) (lf 900827139937992756) (lf 1302559) (lf 1302559)) (node (lf 1548443) (lf 105563719991326) (lf 1548443) (lf 1548443)) (node (lf 12691760790363645214744) (lf 15838961772) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 1155085) (lf 3408193) (lf 1155085) (lf 1155085)) (node (lf 7046766631) (lf 6420178585559972954128) (lf 7046766631) (lf 7046766631)) (node (lf 97926090784102505085681668) (lf 112161729380396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843297) (lf 1099009161364930670) (lf 1843297) (lf 1843297))) (node (node (lf 9731956873) (lf 3195253) (lf 9731956873) (lf 9731956873)) (node (lf 131403384938639) (lf 7527028270378879615000) (lf 131403384938639) (lf 131403384938639)) (node (lf 5167996939) (lf 12214452278) (lf 5167996939) (lf 5167996939)) (node (lf 7047274535) (lf 9445831918823750402056) (lf 7047274535) (lf 7047274535))) (node (node (lf 118208171548823) (lf 963877533110681628) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772796967) (lf 7895990175650529263644) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 698140415009931276) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 9445705825730765193238) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 10134560903) (lf 3162383) (lf 9445705834526858215462) (lf 10134560903)) (node (lf 1400995) (lf 12886237248) (lf 1400995) (lf 1400995)) (node (lf 12953559197) (lf 7895981175048344272936) (lf 12953559197) (lf 12953559197)) (node (lf 1008925627771322520) (lf 1107975678689460260) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 112711552835723) (lf 3342663) (lf 112711552835723) (lf 112711552835723)) (node (lf 128104447402149) (lf 7379472327789397770256) (lf 128104447402149) (lf 128104447402149)) (node (lf 47834058006599) (lf 7527136368864564609070) (lf 47834058006599) (lf 47834058006599)) (node (lf 942181) (lf 6051198663690790535176) (lf 942181) (lf 942181))) (node (node (lf 29139004465171) (lf 878287698908119056) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362444841) (lf 7084369463003828371480) (lf 4362444841) (lf 4362444841)) (node (lf 13758980237) (lf 8265105220901695832128) (lf 13758980237) (lf 13758980237)) (node (lf 15503777959) (lf 8781325797102559870990) (lf 15503777959) (lf 15503777959))) (node (node (lf 13745439023113) (lf 13087522846) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669463) (lf 7822284264148849655836) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470204565) (lf 10403037198) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443416757) (lf 129753513033766) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 1138823) (lf 15906611389) (lf 118760544075846) (lf 1138823)) (node (lf 119307280490633) (lf 878297596391964716) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953443865) (lf 6420241643651337650206) (lf 35737953443865) (lf 35737953443865)) (node (lf 122610110881991) (lf 1044920335634071572) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 92919001325703) (lf 3440927) (lf 9445804941206451241048) (lf 92919001325703)) (node (lf 8412526037914533249156) (lf 1008922877850550356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292319) (lf 116559507521576) (lf 12819292319) (lf 12819292319)) (node (lf 6510321741) (lf 972885279906660420) (lf 6510321741) (lf 6510321741))) (node (node (lf 43433863553039) (lf 3211609) (lf 43433863553039) (lf 43433863553039)) (node (lf 1417261) (lf 7896107262643771342864) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 7527091336166825705524) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990851) (lf 140746616209416) (lf 1990851) (lf 1990851))) (node (node (lf 117108525703317) (lf 878288798956634136) (lf 117108525703317) (lf 117108525703317)) (node (lf 8929043885775664726162) (lf 6346391615862070296604) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101173961) (lf 85221278965768) (lf 15101173961) (lf 15101173961)) (node (lf 1071986469458493610) (lf 134150351650836) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 2483134469) (lf 135255903944894) (lf 140753058660456) (lf 2483134469)) (node (lf 1269899) (lf 11543273516) (lf 1269899) (lf 1269899)) (node (lf 864792845495894168) (lf 810734799580200990) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1777753) (lf 11141341222) (lf 1777753) (lf 1777753))) (node (node (lf 7379454317793767399558) (lf 3244337) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 6715398561535624495238) (lf 7379382255796850196496) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 565315) (lf 819749695416352812) (lf 565315) (lf 565315)) (node (lf 6510338135) (lf 1153030364848939078) (lf 6510338135) (lf 6510338135))) (node (node (lf 711647915559436422) (lf 3539297) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8707709974640019669132) (lf 6346391613663047041048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638012101) (lf 7379562420672666271798) (lf 15638012101) (lf 15638012101)) (node (lf 15638241477) (lf 7969885227341442498568) (lf 15638241477) (lf 15638241477))) (node (node (lf 47830836387863) (lf 774708756574732316) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702591025317) (lf 6420241642551826022428) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 882780302010253320) (lf 14430134419) (lf 14430134419)) (node (lf 7449976937) (lf 9445795896623801139220) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 1105927) (lf 3547567) (lf 7969876235535350530084) (lf 1105927)) (node (lf 10551960982613777399822) (lf 864791188308672547) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466539) (lf 8265060166213724373022) (lf 1466539) (lf 1466539)) (node (lf 119311441764505) (lf 16509788278) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 24740957921293) (lf 3547567) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825541157) (lf 86871082516496) (lf 3825541157) (lf 3825541157)) (node (lf 117111747322053) (lf 117659287601196) (lf 117111747322053) (lf 117111747322053)) (node (lf 12987084341976450695256) (lf 1153055655428358260) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 1543675923) (lf 3309943) (lf 1543675923) (lf 1543675923)) (node (lf 1071952929991475342) (lf 6641602569237720039448) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1053954476615417994) (lf 117659958689846) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798663) (lf 108861046964236) (lf 7986798663) (lf 7986798663))) (node (node (lf 100615985488019) (lf 13087506460) (lf 100615985488019) (lf 100615985488019)) (node (lf 30239992635415) (lf 7527082315773431414812) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771155) (lf 828747552983023628) (lf 134704738771155) (lf 134704738771155)) (node (lf 1108019665060905138) (lf 108862657576996) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 11208351879) (lf 3178773) (lf 7969885260326791331908) (lf 11208351879)) (node (lf 88253503491431971867082756) (lf 954873085252239432) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548469) (lf 7379481348182792060968) (lf 1548469) (lf 1548469)) (node (lf 778315) (lf 1044926383417786406) (lf 778315) (lf 778315))) (node (node (lf 95118293082253) (lf 3440973) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716168319113) (lf 7084333429808762830864) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217821732469624815622) (lf 8265006131814288850990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843843) (lf 8781316786604770230280) (lf 843843) (lf 843843))) (node (node (lf 46731190542357) (lf 774708755769425936) (lf 46731190542357) (lf 46731190542357)) (node (lf 532525) (lf 864774696573861912) (lf 532525) (lf 532525)) (node (lf 15906480325) (lf 13422411848) (lf 15906480325) (lf 15906480325)) (node (lf 13282128667113555558440) (lf 118756785979406) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 48929945346057) (lf 783718705078321192) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802505322663) (lf 7822338307344378200092) (lf 135802505322663) (lf 135802505322663)) (node (lf 9002984002601856041108) (lf 882790748645785614) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1684411689229664342) (lf 107764488110136) (lf 1684411689229664342) (lf 1684411689229664342)))))) (node (node (node (node (node (lf 155653) (lf 16577880247) (lf 134152767569976) (lf 155653)) (node (lf 48932092846089) (lf 900812295390167080) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076626847213796245654) (lf 116558702215196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106488855) (lf 1071941932995690510) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 7305658333200028598407) (lf 3293463) (lf 8707836088069808390212) (lf 7305658333200028598407)) (node (lf 99517413531813) (lf 954875284275494988) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592311) (lf 98967321215016) (lf 4362592311) (lf 4362592311)) (node (lf 1810635) (lf 1153012774474874918) (lf 1810635) (lf 1810635))) (node (node (lf 112711552835717) (lf 3539279) (lf 112711552835717) (lf 112711552835717)) (node (lf 1044936279962468516) (lf 6715425569931664982032) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 963880284776317062) (lf 7822338317239982850094) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925349) (lf 90169080578056) (lf 1925349) (lf 1925349))) (node (node (lf 46732801187861) (lf 878307490117713936) (lf 46732801187861) (lf 46732801187861)) (node (lf 532497) (lf 109961363914776) (lf 532497) (lf 532497)) (node (lf 130306960629957) (lf 13690847308) (lf 130306960629957) (lf 130306960629957)) (node (lf 1049465172316979368) (lf 140747018862606) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 1335435) (lf 134156258083004) (lf 135253218738246) (lf 1335435)) (node (lf 972878684850667668) (lf 864785690951942188) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107974297) (lf 774706002561171486) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116164807) (lf 10403102742) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 92919001325701) (lf 3227941) (lf 92919001325701) (lf 92919001325701)) (node (lf 88859811084653856798556166) (lf 15033720928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581121) (lf 7084333445201925619756) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 1107993270875504708) (lf 15101305045) (lf 15101305045))) (node (node (lf 43433863667727) (lf 3391835) (lf 43433863667727) (lf 43433863667727)) (node (lf 7315234829) (lf 117657408552976) (lf 7315234829) (lf 7315234829)) (node (lf 13490512069) (lf 7896071253637961613364) (lf 13490512069) (lf 13490512069)) (node (lf 7315726437) (lf 8781388844198808289288) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108525670533) (lf 900827138058944536) (lf 117108525670533) (lf 117108525670533)) (node (lf 64324987297813) (lf 711654508266242076) (lf 64324987297813) (lf 64324987297813)) (node (lf 13691846800) (lf 135250333098102) (lf 13691846800) (lf 13691846800)) (node (lf 15906726061) (lf 8560027921910960783380) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 9463472261) (lf 17248821441) (lf 140753461313646) (lf 9463472261)) (node (lf 103914386137229) (lf 918829992434565166) (lf 103914386137229) (lf 103914386137229)) (node (lf 516147) (lf 7896026205547059920926) (lf 516147) (lf 516147)) (node (lf 53332287348761) (lf 13154607172) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 9597722763) (lf 3178809) (lf 9597722763) (lf 9597722763)) (node (lf 1384489) (lf 6346382602065745772560) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 864785691690139692) (lf 1630403) (lf 1630403)) (node (lf 6375989279) (lf 1153040260453589080) (lf 6375989279) (lf 6375989279))) (node (node (lf 1187857) (lf 3260777) (lf 1187857) (lf 1187857)) (node (lf 7449468943) (lf 8264852997332330070040) (lf 7449468943) (lf 7449468943)) (node (lf 15638143177) (lf 8265006136212335362102) (lf 15638143177) (lf 15638143177)) (node (lf 16443547845) (lf 8707836055084459556872) (lf 16443547845) (lf 16443547845))) (node (node (lf 47832447049751) (lf 819740897712562204) (lf 47832447049751) (lf 47832447049751)) (node (lf 6936804533563976614036) (lf 774704903049543708) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135158341) (lf 1062934733338279944) (lf 64327135158341) (lf 64327135158341)) (node (lf 893033) (lf 135249997512726) (lf 893033) (lf 893033)))) (node (node (node (lf 1543626759) (lf 3293449) (lf 8560262117887677497380) (lf 1543626759)) (node (lf 999903581552459926) (lf 900827140743299136) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575925) (lf 8265105202209998159902) (lf 4362575925) (lf 4362575925)) (node (lf 123709622493337) (lf 882795697320525860) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 42334217805837) (lf 3293509) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727112224777) (lf 7822176171160722800656) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747289221) (lf 98967723868206) (lf 117111747289221) (lf 117111747289221)) (node (lf 17248821471) (lf 78074452492296) (lf 17248821471) (lf 17248821471))) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (node (lf 3154485265) (lf 7084333434206809341976) (lf 3154485265) (lf 3154485265)) (node (lf 12249124504285601153092) (lf 7896125303430559924288) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15638257863) (lf 135249326424076) (lf 15638257863) (lf 15638257863))) (node (node (lf 6715326495144419672198) (lf 864777994370547742) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957927) (lf 7527091322972686172188) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007239381) (lf 1062934733606715404) (lf 134705007239381) (lf 134705007239381)) (node (lf 13724904574675183108148) (lf 135250937036836) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 548883) (lf 1112522164304265398) (lf 118760409858116) (lf 548883)) (node (lf 84122774184073) (lf 107213658636328) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558581) (lf 6420223629252828135454) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426780905495) (lf 10403086356) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 79791760605864921497911300) (lf 3375389) (lf 8707836089169320017990) (lf 79791760605864921497911300)) (node (lf 125906229469349) (lf 116553870327875) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228309023) (lf 100066832859176) (lf 4228309023) (lf 4228309023)) (node (lf 1826971) (lf 1044936279022436408) (lf 1826971) (lf 1826971))) (node (node (lf 7527046280383705464964) (lf 3539285) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884478223274941366282) (lf 98965710602256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 963865983540903982) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 108860778528776) (lf 1925351) (lf 1925351))) (node (node (lf 99516071190675) (lf 79170072240144) (lf 99516071190675) (lf 99516071190675)) (node (lf 7717969971) (lf 10201186328) (lf 7717969971) (lf 7717969971)) (node (lf 52232104501263) (lf 123158993305676) (lf 52232104501263) (lf 52232104501263)) (node (lf 1925227) (lf 82473304375316) (lf 1925227) (lf 1925227)))) (node (node (node (lf 7158066364012550996100) (lf 17248936127) (lf 130856380121176) (lf 7158066364012550996100)) (node (lf 1269787) (lf 918828892922937388) (lf 1269787) (lf 1269787)) (node (lf 106115288703145) (lf 6715398556030482104350) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804116066455) (lf 891797948437413910) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 110511187435657) (lf 3162407) (lf 110511187435657) (lf 110511187435657)) (node (lf 127005338443943) (lf 5829855753602429288464) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115624304824) (lf 95669054717996) (lf 106115624304824) (lf 106115624304824)) (node (lf 14832804045) (lf 972886381565771846) (lf 14832804045) (lf 14832804045))) (node (node (lf 96216999387275) (lf 3318163) (lf 96216999387275) (lf 96216999387275)) (node (lf 130303739125901) (lf 6420169582758764707864) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564270279) (lf 918833285265195060) (lf 14564270279) (lf 14564270279)) (node (lf 7315693637) (lf 7969741112153366380552) (lf 7315693637) (lf 7315693637))) (node (node (lf 7822122132367603810436) (lf 1008913529116033048) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973740181) (lf 86871887822876) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 698140414741495816) (lf 1728595) (lf 1728595)) (node (lf 15906480301) (lf 7231952420594004721684) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 6789149506826970382372) (lf 10000375941)) (node (lf 990895282651873428) (lf 11677491246) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564861) (lf 864777995108745246) (lf 1564861) (lf 1564861)) (node (lf 48933972287513) (lf 14496784472) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 13624270987) (lf 3473723) (lf 13624270987) (lf 13624270987)) (node (lf 57727112241189) (lf 85771570872336) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 7896107278036934131756) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827031) (lf 1108013062084804712) (lf 1827031) (lf 1827031))) (node (node (lf 1140957193) (lf 3375473) (lf 1140957193) (lf 1140957193)) (node (lf 131403384971407) (lf 6715371531134182948888) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262138234951729288) (lf 7822338321638029361206) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449944167) (lf 9003074032256896827400) (lf 7449944167) (lf 7449944167))) (node (node (lf 118207768879251) (lf 918841536836894748) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 6715398554930970476572) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610133) (lf 1153006725885853704) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986913395) (lf 7969885235038023893014) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4764917767) (lf 3195149) (lf 7969885243834116915238) (lf 4764917767)) (node (lf 319523) (lf 954868679756505152) (lf 319523) (lf 319523)) (node (lf 4094009373) (lf 6641602578033813061672) (lf 4094009373) (lf 4094009373)) (node (lf 1008925627905638552) (lf 1062939682415673380) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 112709673787531) (lf 3227975) (lf 112709673787531) (lf 112709673787531)) (node (lf 57728185999369) (lf 6641602564839673528336) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670170696942895236) (lf 8264961095818015064110) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17248821465) (lf 8707502788712033533960) (lf 17248821465) (lf 17248821465))) (node (node (lf 15944596496403) (lf 116561319460899) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362461201) (lf 7527082313574408159256) (lf 4362461201) (lf 4362461201)) (node (lf 12249124504285601103884) (lf 7896161332227578953792) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040911015) (lf 8707754992490189996044) (lf 16040911015) (lf 16040911015))) (node (node (lf 7896026205551489900678) (lf 963857187447791646) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802505339063) (lf 100066027552796) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704738771093) (lf 1153006726154289164) (lf 134704738771093) (lf 134704738771093)) (node (lf 134706483601589) (lf 108862791794726) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 1204357) (lf 17248985309) (lf 134153572876356) (lf 1204357)) (node (lf 119307280507017) (lf 13087604776) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339772715033) (lf 7822176178857304195102) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311441748167) (lf 882790749048438804) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 84122371432583) (lf 3522845) (lf 9445705852119044259910) (lf 84122371432583)) (node (lf 125906229436549) (lf 639043) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575583) (lf 109962437656616) (lf 12953575583) (lf 12953575583)) (node (lf 999920077649821850) (lf 891820488761327684) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 1171471) (lf 3473751) (lf 1171471) (lf 1171471)) (node (lf 11745452171) (lf 864770298527350800) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745223) (lf 116559910174766) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990891) (lf 130851011411976) (lf 1990891) (lf 1990891))) (node (node (lf 117110136283283) (lf 13087408144) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388627) (lf 117657945423896) (lf 12282388627) (lf 12282388627)) (node (lf 12322920480632667160590) (lf 117661971955796) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15906726059) (lf 108861583835156) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 2483101701) (lf 140753999085758) (lf 130857453863016) (lf 2483101701)) (node (lf 1286299) (lf 954870334929666092) (lf 1286299) (lf 1286299)) (node (lf 864792845495992488) (lf 6715425577628246376478) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9076770979996205891734) (lf 1098963531296833558) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 7379382255801213173892) (lf 3309863) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059360903) (lf 6641512492847125954576) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441922744) (lf 98967589650476) (lf 140750441922744) (lf 140750441922744)) (node (lf 14832738461) (lf 1098987171132375110) (lf 14832738461) (lf 14832738461))) (node (node (lf 96217938911371) (lf 3473761) (lf 96217938911371) (lf 96217938911371)) (node (lf 1062952877763674276) (lf 7526974227183351070744) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119310502125705) (lf 12080234548) (lf 119310502125705) (lf 119310502125705)) (node (lf 6778560549) (lf 7969876220142187741192) (lf 6778560549) (lf 6778560549))) (node (node (lf 7822230220957885309060) (lf 878288799225069596) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702322573461) (lf 7822176177757792567324) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309199059) (lf 747682759421771784) (lf 16309199059) (lf 16309199059)) (node (lf 16040943791) (lf 7969885233938512265236) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 7305739405685070168100) (lf 13221666949)) (node (lf 10551816850382935736334) (lf 918841538447507508) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564851) (lf 109961766567966) (lf 1564851) (lf 1564851)) (node (lf 12691792317210438467608) (lf 15973179502) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 15944059559947) (lf 3440961) (lf 15944059559947) (lf 15944059559947)) (node (lf 31338833174537) (lf 6715326490739862650896) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 954857684640317484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 70925010313305) (lf 1108016360619688046) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 9731940489) (lf 3277173) (lf 9731940489) (lf 9731940489)) (node (lf 131404458745999) (lf 7895963151853741735960) (lf 131404458745999) (lf 131404458745999)) (node (lf 5302214667) (lf 8265096208204882935862) (lf 5302214667) (lf 5302214667)) (node (lf 7986864231) (lf 78074720927756) (lf 7986864231) (lf 7986864231))) (node (node (lf 100615582834823) (lf 1008892084880957468) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772698647) (lf 8264925057125391384604) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632852) (lf 10403020812) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880275) (lf 91270471270436) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 11208302727) (lf 3211535) (lf 7305793459875714990136) (lf 11208302727)) (node (lf 1466531) (lf 12885450816) (lf 1466531) (lf 1466531)) (node (lf 1581245) (lf 8264916056523206393896) (lf 1581245) (lf 1581245)) (node (lf 778333) (lf 882796796832153638) (lf 778333) (lf 778333))) (node (node (lf 86321394720901) (lf 3408201) (lf 86321394720901) (lf 86321394720901)) (node (lf 101716168335497) (lf 7822194185559232315408) (lf 101716168335497) (lf 101716168335497)) (node (lf 56630687948871) (lf 864786791201767470) (lf 56630687948871) (lf 56630687948871)) (node (lf 827459) (lf 6124985639985762959368) (lf 827459) (lf 827459))) (node (node (lf 46731190509587) (lf 711647910458277904) (lf 46731190509587) (lf 46731190509587)) (node (lf 3020234769) (lf 8264961083723387158552) (lf 3020234769) (lf 3020234769)) (node (lf 130305886871749) (lf 117660629778496) (lf 130305886871749) (lf 130305886871749)) (node (lf 9076870068535266164902) (lf 91268994875406) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 31337759301653) (lf 774711497837576227) (lf 31337759301653) (lf 31337759301653)) (node (lf 100617327796375) (lf 7896071240443822080028) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406084) (lf 738675560569667598) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134705544077493) (lf 130853024677926) (lf 134705544077493) (lf 134705544077493))))) (node (node (node (node (lf 1204359) (lf 140753864851676) (lf 127556637229126) (lf 1204359)) (node (lf 119309428007061) (lf 810742494416699427) (lf 119309428007061) (lf 119309428007061)) (node (lf 94298575369917379513745432) (lf 6641602572536254922782) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 122610110881943) (lf 1062934734143586324) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 110511187370119) (lf 3473695) (lf 110511187370119) (lf 110511187370119)) (node (lf 8412526040113556504708) (lf 14227767363) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564855) (lf 117659019165736) (lf 1564855) (lf 1564855)) (node (lf 6510321693) (lf 1044942876092203076) (lf 6510321693) (lf 6510321693))) (node (node (lf 25840603750411) (lf 3277145) (lf 25840603750411) (lf 25840603750411)) (node (lf 3020251173) (lf 109960827043856) (lf 3020251173) (lf 3020251173)) (node (lf 48933166948361) (lf 7822239241346715402292) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990819) (lf 6125057697579801018376) (lf 1990819) (lf 1990819))) (node (node (lf 99516071190661) (lf 878294296514854936) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 6641539521041959993372) (lf 1482805) (lf 1482805)) (node (lf 13758963857) (lf 85221547401228) (lf 13758963857) (lf 13758963857)) (node (lf 1941613) (lf 135249863294996) (lf 1941613) (lf 1941613)))) (node (node (node (lf 4630618117) (lf 2105473) (lf 130857722298476) (lf 4630618117)) (node (lf 1286173) (lf 13087637548) (lf 1286173) (lf 1286173)) (node (lf 864792845361676440) (lf 98966650126366) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 53332287348821) (lf 11141079078) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 7379454317793767399556) (lf 3391797) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8486322024707362447522) (lf 7822104113566684741648) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 581699) (lf 7822239236948668891180) (lf 581699) (lf 581699)) (node (lf 6510338127) (lf 1044953871208480856) (lf 6510338127) (lf 6510338127))) (node (node (lf 783705509597364358) (lf 3162467) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1062952877763625100) (lf 6420178589958019465240) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13490495625) (lf 7527136373262611120182) (lf 13490495625) (lf 13490495625)) (node (lf 15638241445) (lf 8560181037701221892104) (lf 15638241445) (lf 15638241445))) (node (node (lf 47832447000599) (lf 878296495806578716) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702591025301) (lf 6641602571436743295004) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309182611) (lf 891797947497889800) (lf 16309182611) (lf 16309182611)) (node (lf 909421) (lf 101165136543766) (lf 909421) (lf 909421)))) (node (node (node (lf 1006706695) (lf 3178761) (lf 7969885242734605287460) (lf 1006706695)) (node (lf 105014031999119) (lf 878307492667850806) (lf 105014031999119) (lf 105014031999119)) (node (lf 1466523) (lf 112160789856286) (lf 1466523) (lf 1466523)) (node (lf 123709622509769) (lf 17181139072) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 42333143965709) (lf 3178821) (lf 42333143965709) (lf 42333143965709)) (node (lf 2751766537) (lf 6346436645261274316816) (lf 2751766537) (lf 2751766537)) (node (lf 125907840344261) (lf 123156845821996) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585337444088922204) (lf 1153056754939986038) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 82814444134824463330082835) (lf 3342711) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1071961176664260750) (lf 6715389545532692463640) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1679437) (lf 123157516910646) (lf 1679437) (lf 1679437)) (node (lf 7986798631) (lf 118756651761676) (lf 7986798631) (lf 7986798631))) (node (node (lf 118208171532435) (lf 878294296917508126) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638307581975) (lf 810733700068573212) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307530389) (lf 882790748511567884) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007157) (lf 118758262374436) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13355835527) (lf 3195157) (lf 8560181070686570725444) (lf 13355835527)) (node (lf 88255274414894044227608610) (lf 13423108168) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12684992669) (lf 7822203205952626606120) (lf 12684992669) (lf 12684992669)) (node (lf 680011) (lf 1062940781927301158) (lf 680011) (lf 680011))) (node (node (lf 112710479126669) (lf 3457357) (lf 112710479126669) (lf 112710479126669)) (node (lf 128105521160357) (lf 7379481334988652527632) (lf 128105521160357) (lf 128105521160357)) (node (lf 127008023060679) (lf 105564793733166) (lf 127008023060679) (lf 127008023060679)) (node (lf 843811) (lf 82472499068936) (lf 843811) (lf 843811))) (node (node (lf 46730922074117) (lf 774698305241579536) (lf 46730922074117) (lf 46730922074117)) (node (lf 368657) (lf 7822284261949826400280) (lf 368657) (lf 368657)) (node (lf 13758931085) (lf 7896161336625625464904) (lf 13758931085) (lf 13758931085)) (node (lf 128108608430249) (lf 127552879132686) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 48932092846103) (lf 878297596123529256) (lf 48932092846103) (lf 48932092846103)) (node (lf 135801968320663) (lf 112160655638556) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 891797947900542990) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1684411689229664310) (lf 108863999754296) (lf 1684411689229664310) (lf 1684411689229664310)))))) (node (node (node (node (node (lf 548869) (lf 16577781975) (lf 135252279214136) (lf 548869)) (node (lf 10330573011789929414664) (lf 900827139132686376) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651826838) (lf 117658213859356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254295) (lf 1098963530759962638) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 1122313) (lf 3326231) (lf 9445777908613570691140) (lf 1122313)) (node (lf 95119098552453) (lf 1008918473160097859) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592303) (lf 819747496393097256) (lf 4362592303) (lf 4362592303)) (node (lf 1810587) (lf 882806692436803640) (lf 1810587) (lf 1810587))) (node (node (lf 112711552966797) (lf 3375445) (lf 112711552966797) (lf 112711552966797)) (node (lf 1044928033423917192) (lf 7084360451406527102992) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1035937878814244998) (lf 7896125293534955274286) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990885) (lf 91268592222216) (lf 1990885) (lf 1990885))) (node (node (lf 83418980840614172431630340) (lf 900809545336029200) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11215908652483279650832) (lf 7896125281440327368728) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 130305886822541) (lf 7896161338824648720460) (lf 130305886822541) (lf 130305886822541)) (node (lf 1049465172316979368) (lf 8781388847497343172622) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 1597579) (lf 17249001711) (lf 140750776959046) (lf 1597579)) (node (lf 7969822186296669536392) (lf 878307491996762156) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288719529) (lf 7822194193255813709854) (lf 106115288719529) (lf 106115288719529)) (node (lf 118211661586583) (lf 738675561106538518) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 110511187370117) (lf 3260709) (lf 110511187370117) (lf 110511187370117)) (node (lf 88859811120682653817520134) (lf 15033172035) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592313) (lf 7379481350381815316524) (lf 4362592313) (lf 4362592313)) (node (lf 15101305037) (lf 1153029265336860699) (lf 15101305037) (lf 15101305037))) (node (node (lf 81604190059559036492267526) (lf 3440987) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 59926403915789) (lf 123154966773776) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125765) (lf 105565196386356) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852597349) (lf 9002749773083725561864) (lf 7852597349) (lf 7852597349))) (node (node (lf 117110136348821) (lf 918841536568459288) (lf 117110136348821) (lf 117110136348821)) (node (lf 93089501971846011145191444) (lf 7822131141761518780444) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15034056848) (lf 698134917183275016) (lf 15034056848) (lf 15034056848)) (node (lf 130307900154029) (lf 8707601874500905631764) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 135256305746036) (lf 10000343173)) (node (lf 121506572181645) (lf 918841538044854318) (lf 121506572181645) (lf 121506572181645)) (node (lf 516123) (lf 8264961087021922041886) (lf 516123) (lf 516123)) (node (lf 48934106505241) (lf 13154345028) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 11476770955) (lf 3211577) (lf 11476770955) (lf 11476770955)) (node (lf 2751782949) (lf 6641530507245635469328) (lf 2751782949) (lf 2751782949)) (node (lf 1663171) (lf 7822284272944942678060) (lf 1663171) (lf 1663171)) (node (lf 15101321431) (lf 1062977065811017832) (lf 15101321431) (lf 15101321431))) (node (node (lf 9346855575561) (lf 3309929) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026049777679) (lf 86871619387416) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564270217) (lf 105565330604086) (lf 14564270217) (lf 14564270217)) (node (lf 16443547813) (lf 8781623031379431981064) (lf 16443547813) (lf 16443547813))) (node (node (lf 84023517546404981246148614) (lf 878301993364799516) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759972) (lf 7822194192156302082076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 46734814781461) (lf 1071941932593037320) (lf 46734814781461) (lf 46734814781461)) (node (lf 1056877) (lf 140747555733526) (lf 1056877) (lf 1056877)))) (node (node (node (lf 2617368583) (lf 3326217) (lf 8707836070477622345764) (lf 2617368583)) (node (lf 999903581552459918) (lf 918839882200670272) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575917) (lf 117658348077086) (lf 4362575917) (lf 4362575917)) (node (lf 119311307448473) (lf 891802896575283236) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 81000834017446539126980612) (lf 3342661) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3825541129) (lf 7895963147455695224848) (lf 3825541129) (lf 3825541129)) (node (lf 8412670172896167502018) (lf 7084369475098456277038) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101305049) (lf 6051171642093026263048) (lf 15101305049) (lf 15101305049))) (node (node (lf 14161207443) (lf 3383707) (lf 14161207443) (lf 14161207443)) (node (lf 385069) (lf 7527055291976643887128) (lf 385069) (lf 385069)) (node (lf 12249052438445024641036) (lf 112163071557696) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15638257831) (lf 140746884644876) (lf 15638257831) (lf 15638257831))) (node (node (lf 7895918115861830975622) (lf 918821190502998046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107957911) (lf 819740899323330588) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510599237781) (lf 1071941932861472780) (lf 121510599237781) (lf 121510599237781)) (node (lf 1675403389523623988) (lf 140748495257636) (lf 1675403389523623988) (lf 1675403389523623988))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1007731) (lf 127556503011396) (lf 77978150488493595035746308)) (node (lf 101715094462613) (lf 954870334661230632) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772813337) (lf 6715371534432717832222) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038939215151174) (lf 738675560972320788) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 79791760605869319544422404) (lf 3391773) (lf 8781623065464292442182) (lf 79791760605869319544422404)) (node (lf 99517413499013) (lf 116561319460942) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 8265006128515753967656) (lf 4228243487) (lf 4228243487)) (node (lf 1728715) (lf 1071957876786708536) (lf 1728715) (lf 1728715))) (node (node (lf 7527046286980976582794) (lf 3359063) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745468587) (lf 7084369458605781860368) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964805) (lf 11677581358) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990887) (lf 118756383326216) (lf 1990887) (lf 1990887))) (node (node (lf 117108257235091) (lf 1008885487811190800) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282405043) (lf 7896161310237346398232) (lf 12282405043) (lf 12282405043)) (node (lf 61028197523471) (lf 14227767374) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449976939) (lf 8707538824106122330132) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1089541) (lf 16577847519) (lf 134154915053656) (lf 1089541)) (node (lf 237595) (lf 918841537910636588) (lf 237595) (lf 237595)) (node (lf 106115288703129) (lf 7084333437505344225310) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798002144061571270) (lf 972862741730230294) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 110512261177481) (lf 3211559) (lf 110512261177481) (lf 110512261177481)) (node (lf 100616656707719) (lf 6198790635077291409424) (lf 100616656707719) (lf 100616656707719)) (node (lf 1153027620231151800) (lf 7084360466799689891884) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1810645) (lf 1044943975603830854) (lf 1810645) (lf 1810645))) (node (node (lf 87420906365063) (lf 3375457) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304812884133) (lf 6641530511643681980440) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012103) (lf 7822338320538517733428) (lf 15638012103) (lf 15638012103)) (node (lf 7315693605) (lf 8707610875103090622472) (lf 7315693605) (lf 7315693605))) (node (node (lf 7822230220957885309074) (lf 10201096216) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702591025331) (lf 6346436651858344083484) (lf 134702591025331) (lf 134702591025331)) (node (lf 5839167571) (lf 10402988040) (lf 5839167571) (lf 5839167571)) (node (lf 1067481769849749676) (lf 7305739396888977145876) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 11074117765) (lf 3227907) (lf 7305658340891777351716) (lf 11074117765)) (node (lf 990895282651873420) (lf 13087653934) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548467) (lf 7822284265248361283614) (lf 1548467) (lf 1548467)) (node (lf 53332287234073) (lf 14496522328) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 13624500363) (lf 3350935) (lf 13624500363) (lf 13624500363)) (node (lf 3825541159) (lf 6198817656675055681552) (lf 3825541159) (lf 3825541159)) (node (lf 55531042086981) (lf 109962706092076) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967038111) (lf 1071986464089030764) (lf 14967038111) (lf 14967038111))) (node (node (lf 79724190736521) (lf 3457393) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015105872015) (lf 7084306412609045069848) (lf 105015105872015) (lf 105015105872015)) (node (lf 1663051) (lf 7896125297933001785398) (lf 1663051) (lf 1663051)) (node (lf 7986815079) (lf 9003083039456151584776) (lf 7986815079) (lf 7986815079))) (node (node (lf 87421443301511) (lf 89620667285532) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857885867424645268) (lf 7084333436405832597532) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 698136016963354636) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 8560181045397803286550) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4765048839) (lf 3244301) (lf 8781541983078813581350) (lf 4765048839)) (node (lf 1351843) (lf 963875879145439267) (lf 1351843) (lf 1351843)) (node (lf 12953559221) (lf 7379472340983537303592) (lf 12953559221) (lf 12953559221)) (node (lf 977398781112287384) (lf 1071946881670430756) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 95118293049483) (lf 3260743) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716168335525) (lf 6715389541134645952528) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172895966150788) (lf 100067235512366) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1153045214564942040) (lf 9002650693891923230728) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 29138736029715) (lf 878285499884830736) (lf 29138736029715) (lf 29138736029715)) (node (lf 532527) (lf 7896017195049270280216) (lf 532527) (lf 532527)) (node (lf 13758980293) (lf 8265096213702441074752) (lf 13758980293) (lf 13758980293)) (node (lf 16577781959) (lf 8707836057283482812428) (lf 16577781959) (lf 16577781959))) (node (node (lf 7896026205551422750854) (lf 1008893184392585246) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 7527136358968959959068) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206597) (lf 698139315632504846) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547861) (lf 118758396592166) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1335429) (lf 17248919773) (lf 135253084520516) (lf 1335429)) (node (lf 119309428007063) (lf 783720896249823267) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953542185) (lf 7895963155152276619294) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804250415315) (lf 891797948303196180) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 92918464454791) (lf 3359007) (lf 9003056051943247773766) (lf 92918464454791)) (node (lf 8412526040113757855906) (lf 1597518) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581247) (lf 112161460944936) (lf 1581247) (lf 1581247)) (node (lf 1810525) (lf 972885277557686299) (lf 1810525) (lf 1810525))) (node (node (lf 25840603766799) (lf 3539287) (lf 25840603766799) (lf 25840603766799)) (node (lf 15772016811) (lf 7822284257551779889168) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964745) (lf 117659421818926) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925315) (lf 134149546344456) (lf 1925315) (lf 1925315))) (node (node (lf 86321931657349) (lf 878287699444989976) (lf 86321931657349) (lf 86321931657349)) (node (lf 16308953267) (lf 123155503644696) (lf 16308953267) (lf 16308953267)) (node (lf 12322920488879339945998) (lf 123159530176596) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943819) (lf 118757188632596) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 4630585349) (lf 140753998954686) (lf 134155988795496) (lf 4630585349)) (node (lf 1302683) (lf 11543085091) (lf 1302683) (lf 1302683)) (node (lf 864792845495992472) (lf 7084360459103108497438) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9076798002144061472918) (lf 1153006726825377814) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 7379454313395251101828) (lf 3326247) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875364007) (lf 6715299469142098378768) (lf 127005875364007) (lf 127005875364007)) (node (lf 140750441906360) (lf 7084369473998944649260) (lf 140750441906360) (lf 140750441906360)) (node (lf 1810589) (lf 1107994370387132486) (lf 1810589) (lf 1810589))) (node (node (lf 96217938911367) (lf 3490145) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062944631225090188) (lf 7895909108658213191704) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595147913) (lf 117659824472116) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 8560172030501967134728) (lf 15906709733) (lf 15906709733))) (node (node (lf 1237015) (lf 756694358065217564) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 7895963154052764991516) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 828747552714588168) (lf 14295916691) (lf 14295916691)) (node (lf 16040911023) (lf 8707836061681529323540) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 8560118002699601379364) (lf 13221798021)) (node (lf 10551960965571011592206) (lf 12080144436) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564843) (lf 918821190637289502) (lf 1564843) (lf 1564843)) (node (lf 123709622509781) (lf 16509747227) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 24740957888523) (lf 3506497) (lf 24740957888523) (lf 24740957888523)) (node (lf 57728185999399) (lf 7084261372214724771856) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 11543363628) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12987084341976450695256) (lf 1153052356893474926) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 79724123619464) (lf 3211639) (lf 79724123619464) (lf 79724123619464)) (node (lf 855780147877691534) (lf 92369177608216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15772262603) (lf 116560447045686) (lf 15772262603) (lf 15772262603)) (node (lf 7449927751) (lf 9445399575458545303564) (lf 7449927751) (lf 7449927751))) (node (node (lf 118207768879239) (lf 1008913529384468508) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424767508519) (lf 95667980976156) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726246480931749908) (lf 738675560435449868) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880243) (lf 101166076067876) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13355786375) (lf 3244303) (lf 7969885253729721565240) (lf 13355786375)) (node (lf 1351717) (lf 13087801408) (lf 1351717) (lf 1351717)) (node (lf 12685058221) (lf 94569274638376) (lf 12685058221) (lf 12685058221)) (node (lf 761931) (lf 891803996086911014) (lf 761931) (lf 761931))) (node (node (lf 95117487743109) (lf 3375437) (lf 95117487743109) (lf 95117487743109)) (node (lf 128105521160359) (lf 94567664025616) (lf 128105521160359) (lf 128105521160359)) (node (lf 98530627489893313900199942) (lf 7822284274044454305838) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 827427) (lf 7305577260705321746440) (lf 827427) (lf 827427))) (node (node (lf 15944596496389) (lf 756694357259911184) (lf 15944596496389) (lf 15944596496389)) (node (lf 368681) (lf 100065759117336) (lf 368681) (lf 368681)) (node (lf 130305886871693) (lf 123158187999296) (lf 130305886871693) (lf 130305886871693)) (node (lf 1908841) (lf 107761669537806) (lf 1908841) (lf 1908841))) (node (node (lf 48929945346069) (lf 774711505823563816) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968418983) (lf 105563585773596) (lf 135801968418983) (lf 135801968418983)) (node (lf 8117540287063797563540) (lf 747682759824424974) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1103514964915290292) (lf 135251071254566) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1335431) (lf 140753864851644) (lf 129755660517446) (lf 1335431)) (node (lf 119309428007049) (lf 878300894926897196) (lf 119309428007049) (lf 119309428007049)) (node (lf 11511025036863824265240) (lf 6715389548831227346974) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804250415303) (lf 1071941933398343700) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 110512261111943) (lf 3522847) (lf 110512261111943) (lf 110512261111943)) (node (lf 1368103) (lf 14228676692) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 123156577386536) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 1062957274601717828) (lf 6241820749) (lf 6241820749))) (node (node (lf 43432789794827) (lf 3293529) (lf 43432789794827) (lf 43432789794827)) (node (lf 4094009381) (lf 112159850332176) (lf 4094009381) (lf 4094009381)) (node (lf 57729259970569) (lf 100067638165556) (lf 57729259970569) (lf 57729259970569)) (node (lf 1597603) (lf 7305649318299359805448) (lf 1597603) (lf 1597603))) (node (node (lf 117108257235077) (lf 878296495538143256) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339638464533) (lf 6715326497336932417564) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101173905) (lf 90170356359204) (lf 15101173905) (lf 15101173905)) (node (lf 7315497005) (lf 140747421515796) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 2483200005) (lf 8657838145) (lf 134156257230956) (lf 2483200005)) (node (lf 10478164980977407000588) (lf 864786796906020910) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516157) (lf 7084369466302363254814) (lf 516157) (lf 516157)) (node (lf 48934106603593) (lf 12349300792) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 1138699) (lf 3424565) (lf 1138699) (lf 1138699)) (node (lf 8486285992611741450374) (lf 7895891089861657165840) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 614467) (lf 7896026213243641315372) (lf 614467) (lf 614467)) (node (lf 6510338079) (lf 1071975468972752984) (lf 6510338079) (lf 6510338079))) (node (node (lf 783713206245908618) (lf 3309923) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1433647) (lf 7084261376612771282968) (lf 1433647) (lf 1433647)) (node (lf 128107668906181) (lf 864791189248278582) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 8707754990291166740488) (lf 16443613413) (lf 16443613413))) (node (node (lf 30238650327059) (lf 783715955829489692) (lf 30238650327059) (lf 30238650327059)) (node (lf 103915996881045) (lf 6715389547731715719196) (lf 103915996881045) (lf 103915996881045)) (node (lf 8929188018558074372242) (lf 891787501265010696) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 909417) (lf 108861718052886) (lf 909417) (lf 909417)))) (node (node (node (lf 1543577607) (lf 3211529) (lf 8560181053094384680996) (lf 1543577607)) (node (lf 122606218043535) (lf 963877534855512118) (lf 122606218043535) (lf 122606218043535)) (node (lf 1400987) (lf 963857187447881758) (lf 1400987) (lf 1400987)) (node (lf 123709622509721) (lf 17180917883) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 42334217707533) (lf 3195205) (lf 42334217707533) (lf 42334217707533)) (node (lf 7046766629) (lf 6420223621556246741008) (lf 7046766629) (lf 7046766629)) (node (lf 112713432342661) (lf 6715425586424339398702) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585337444088922200) (lf 76974940848136) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 1071961176664227982) (lf 7084324427007554584600) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 42336231399437) (lf 109964048269376) (lf 42336231399437) (lf 42336231399437)) (node (lf 6912794663) (lf 127552744914956) (lf 6912794663) (lf 6912794663))) (node (node (lf 100615985488007) (lf 774708756708950046) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424633159703) (lf 7896017197248293535772) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319301) (lf 891797947766325260) (lf 134704470319301) (lf 134704470319301)) (node (lf 64329148440629) (lf 127554355527716) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 11208417415) (lf 3277077) (lf 9002902928456405270596) (lf 11208417415)) (node (lf 88255274378863047984037892) (lf 13422362691) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548461) (lf 8264925063722461151272) (lf 1548461) (lf 1548461)) (node (lf 104576584825608356753915930) (lf 1071947981182058534) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 112711552868493) (lf 3359055) (lf 112711552868493) (lf 112711552868493)) (node (lf 128104447385737) (lf 783705505234534416) (lf 128104447385737) (lf 128104447385737)) (node (lf 118210990497927) (lf 7527172397661583638574) (lf 118210990497927) (lf 118210990497927)) (node (lf 942147) (lf 6124994647185017716744) (lf 942147) (lf 942147))) (node (node (lf 46732801155093) (lf 878296495001272336) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362412049) (lf 7896071238244798824472) (lf 4362412049) (lf 4362412049)) (node (lf 15906611405) (lf 116561655005256) (lf 15906611405) (lf 15906611405)) (node (lf 128108474212521) (lf 129751902421006) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 31337759285257) (lf 819747494782369827) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010591510958326464662) (lf 954848888547295260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834291348) (lf 972862741193359374) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13798700558169410289718) (lf 118759604551736) (lf 13798700558169410289718) (lf 13798700558169410289718)))))))
set_option maxRecDepth 524288 in
private def p35718 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d14390521d8b96135a90dc7450bd246aa861c4c3218548661ef894aa42f1d6c30684faa42b47c403189472427023c432c92d10c9101e10a8073017110162028455080d484639c8786a32309ac8c8494b84da252a4acc49721e121de4ac8876a41f1884284520d802a00440f2520b8022079a904c26d05aa0a948e0808e92971d4c03582a68a07131428148839296220a903c3010a9602ea902c07d0a0d0f3e14581a907970f3c22783caa213020c884520383a61b3c319520183361ac42fc51ff8c3e140a8fec53b0e761e020f6c1ed1f2208047ff41ed83fe08147cb41e983da00740f451fba3f647f47ef82e1200147f617282ed1fad47ee7888f0905c63c128fcc15f035547de01180f1219d47d62a386eea3e711344208838a3e31d443bd51ef8e920a728f6c5e10d290fb6062810887d30fb41f48460a3d712641ff51e98e3a00b28f3c15f03cd09fe135803b064e09fa8f2c15f0361478e0d383c8a3c3031408651df8f9e1fda870c23721c21a528eec13d0622031419d48c392be230a127c235049d476e11d8235021547662da87da92a7258c4a951d7818a04ea8eac273062200b28dac0632369474e1eb82a6a3a3124c25651cf867e1ee28e6c75f09f312f427c51cb897a01bc27d51c980c201bc7a04955929625528e3c38f08c14716229845f0665470e138876d0e41470685f885ca37f059c30c85bea37b0bd43b68075057d46ee04688a3914646e64b1885e9177256445d51b7a17e25028dac4bd09f246ce04691b191d2258442e51af861e0d5a8d6c30f0f71242e4af890aa357130c2a0804b09d946a629f8780a34f1d843c151a584d6441414151a392621b6a26ac4bb09a94686450919f92c223a28ced19d1fe20b1c7ef519d85be0b4c7ea519b84d609fa55fc07301692ade1ab87b8955b2afc55b81c5155946663b08780a32f21bc45251958f720c3c23051938fa21a528c8c39f0e5600fc140518f8e52146c3bd518d883e22b44b088c4a3171fcc410518982be06b28c3c5510d36159a089c6d1094620e2087c10f0026044a863c49b218d4616366880b106d460e41a83f106bd4606118848d037209628bfc231091e049412d517d8fde1fa4390517b926e24e446b4265846e099233bc4970d92211441b876908ea1aa44118791036915b6364917a8ad315a433b856ca2f721148bcc497107145de42b889a896f1acc41141b59042208c3e7873f0e4106be0d78015036912d613780490e8e0eec17d829a817b12dc22684b4817702f400880ba909b0154274484b801e213442551758f2e156a285c0810a1522264af88888a171314316876f0a1545ce250883aa2e31cf41798784a2df09c41f782f7058145b6395827ea27b131489e516b893a20d28b4c5ed0cd917be2ef85ef0d29459e06583490271459639c8782a2c70e5c2305161871e10028afd145118d457623d847f0539456e4b08940a2b3057c0f548c9929623228abc4c304de015c01651558b661a528a9c5c10ca54546294913ea29f45243bd514d861e0cca43ec96310f9452e7028694a29345144a151478e92015c27548e5925a23928a2c9631145450e3e7880ca28314bc89fc765226544f6310852d0a1144ee0b08460a273014c1e181b09157187c406485590aa22aa068c23b01a144de4a2891d9296247289ac0cd027514162628504a2671314283512b8ee60d62890c4c52255216e44f86dd10b624ea44bd121112d44c62c9912f90b22272896c7430f5d0b0e161876d0ee220ea895c7730a0d44a63b882c0a24f09c4161512582be0792891c6bd0d3a164c36e88ff91fe44864b3892ea23f06940c9802ca23b063c0cf802ca2370c3c1ae424d8d62093288cc6ad0bed445e262850aa22b10cc87a5107846a441a889c2710ee60b0a888c47309652386470886f92b221ba887c475096544364b388fe90ff252c43f494992b22522885c96311bd44263b982c0921f259c4874903909224c242cc8591205215e42b8912a1f708d487d51078d6a11cc127510591ca24b445451038d661622880c65311be258c48d50a98d6a42a287dc6b721f543fe46f8963128543f611b823b027543ee240824ea1f30c3c1ac478b8ec61e023c4c7890e061e2a87bc1a909ca17fa4a7c859129d43d623884aca1e710cc25650f1885e42b2877c45b06c143b6081824ea1d709cc13a8460a1d30c3c19c50e78ab21a52872c47f0f5a2092866c079027522e624290cc911f234c424c965111d0c3642488b90619438e14284770665099e09b8266a1c3059c13248bd92ca22f24c4c4c709921a524c3c989130e00b286fc5af0c254376082828f0675436e1d590d6a1b30e3c86bc30f08ee118286ac16b0411434e23c81992141434623b8338a19f093c1258479036143361c583e2a19710ac11450c9834208aa863c23703a20992862c7390f01430e3a284eca183228485fc9611159050609287b31f0104fe09f801b0281236642d88d8927b212449e8700a17b35242068d2aa177057c01650b9846e099a85bc5b30bf142d61c28d5ea1672344858c967112d42be21690ad88de12b2855c477066942a611a810708fa093a853c6bd0d7e3182852c6bd0db9093611a819b0499428e38a870d046e09940e981d11019428611a824ca13f08bc34e84690481427611886bf09120962370c0b104551b7e37086750dbd) (ReplayFast.packedGroup 6 0x49be8e6922da45a491292fc7370f0148fe3a084eaa47703a4016521f8936485e36590b8a0a70ba41679052a42b1db415f52098ee614228d4c7650a1118de3b48636a30707dc948516d80c2482287bc519242943b624e9182a19f08d486749678eae48ea4b2c06d24bd258e037928a858709c4161496189864b7a4afc5152565254602e92b8927f018491f46f780d61bda49cc4c3243d24de037926e925b12f490b492b80de4a6a494c26b22d919de33b856c924f1cec8d449258d5a43da120c22f04810956118825484b708c412d49238d6a43b213ec26b04f90a0e135828284f709ac13d428184d60a02121c22f048508fe117823e89a712ec26944d98976136245cc40d11710966118825884af08c412b42a184da0a8227dc4bd09f50a9613682a4854709b41514267893e099a27bc4bd09ed236e28d92d482bb236c0ae489f91b6227a44ac8db1129222e46d888a919f24e449b4867919e219a429c92d10a5247e496891e91e324b44784885925a2212438c92d10e1030e4a880c291fb254447e48bf92be22fa434c96510d121464b2885091f3259447c487992ce21e2460c967118121b64b1886c908f25844234701927e1c0233fc92b0cfd2336493867e919724a433f4879924619fa434c9250cfd112e466844a90a3232c225415d90f20572061c8690185003e428800e909f213c0074847908e003a429c853001d4a1611a9284a5c71dac281529f80d24a7a903c21f240d49160379244a4cf145c9335205898a48128f7c26f23dd09fe397827ea37f13248df51cd80de47328f9c6c923e545d62639174a2ff1b148bf519185c64642426c4c310994b8624990f4a2bb09bc8ae513d810244f28b8c76722e1459e03d916682d308e40b4431984e60c6215fc271057d156e263855a849308d4124424b846a092a128c23504a10a76137829c853709bc14d429784de0a5a14cc26f05310aee13882ba89d3130c27444ef898613ba284c4c50a110e6e13a839a8b7f13242df4263846e098a134c23704d1098611b826089d7130c27544e78986139a1fec07f07f94ab63b792aca2df01fc8b75185893a4612889c0832225451e2619146a1cb1acc87252df8afa13aa96ec45b08ae100296dc5b30c5d4b660e4802ca4c304ac016433d8a364982153c75304da4b441534337866e114419e52d78a5644ca90ec51b24394b56020921ca4db01dc8adc76b226522b63a888ad22b647c28dec74124d9436624c90d885830bd403a8271237a1db41a58351058149ee1ce81b0916f233c45b48e985ae49ea456c26d097a22b447482a709f60f4430081ea85830b04969c3e508c14986020918f21fe48724a5c2d71295221e9308886922719fc4898612a5a346dc3bd5129802604f21fec27107fa44a2967c72923e14b3642588eaa51f4a3c0e352cb87e210ea15ec27107e21dc415e51f78d6a47da92ac27124a947fe3b791fea59324c4484c96512114b1e1ce8186a43b12ec394921ca57b12f495e51ed82c61a522f8c5f123d94b1613683470549135e25d84d6a5871c9c3bd52c184da0a9a93dc26d0ea649ea91dc26d253e0d1c91d52bf828e0232884c27122114af630284faa45309b491452bb8cfe244e489895f124d44261f79108a5731d4c91f52b781921a5295ac14d01194ace39391f0a4ab1dc492a52b191be023a951c21925454abe8e08088a4d718a4935520f8102483a2eec5dd0d294ab626280810c5a1422955c6ad0bf14aa63b28507898a01dc28352a78c922e42439c96110e54a9601181428437086c951c0470171490639d85eb2481495e3b29256a47f09b4168923ea517181494552a18e6e024a94fc7570b1e13e294ec7150f714a2e25e82d50ebe4a2c94dc3d524894a6610d804701694a5e47489611232194a94ac4c50eca14dc283529384e244223ffc7ff24c222da2ffc20d017117ee2fd86830bfd49e60379278a523056c2e581c70ca64a3e44388cf12414a3639c91a689db130c276528ba45a13ea944c4f9250f04a443b88eca50b1ac412552838f064a0638287b8a4ff1a3c345862ea4fb11441ab525b8ece0be42a1925a9103258444046f78dee1bc493dc3d5054d49b6261805124d949e691c922d23a709b48e95277877a06ba93ac7d708c1483e3b284c50a66483a939c7110e2600b2938c33f027949be25e83df242e4914916d22d11e149b62c384eaa4af1cec92b526b8c4a1a52934c62303d5499e0319238a4cb1f4c230526387ee0fec2305261919e257292fc75b097a485c30688f1100224b44ad525d84e20b0292dc73b0f0d49660118110a3a71d748e940938f221eba048c4a108c1000604880010125495e2948780a4ab0fc41605253897600dc26b52518f221ee28acc20f22b1493e3b087b8a483130c920524d909222628dcc31708c1237e8dc88dea49709140d95249806e489a923c26d0eba0f7c153524180aa4902922c26d0ebe0a9a8b7c76722dd490e2548b18a48314fc276523f86820a9291ec33f028548ee478922d054948e625e875b0c0613ea91bc4a3246b1b441325233928e1dea4a5c3d5074646344a55231a21623aa917c80d0ed215b2916c92d1169187630e86190d2948ae3bd919f128148a61a182a4a44f12ec39885c909ad206640c84608c6f1ed439046358c6a1a2431b522581064482911c65b244316cc319521f8f9e)) (q (ReplayFast.packedGroup 6 0x51a62cf9400a89f1aa423f86c910821274411883710721e94a27546181ee5182a33c30f09420d72a32c2850789518e3b38780a8c303ac016545f850a0c0aa2ec38f0791516e3a084eca8b315442b254578d92515642086eea8a71d14275545180f60d72a25c47d2895513e3b481b4a89b16dc0b4490d912a2432a25c6ab27f951263a1829aa88f125c2389445908612caa21c285287e51064098334a87f0a141e3543d88e25062a1dc5b30c6150e607d90faa86f1b1c32f86eea86b15442cb543383420f22a18c07b005950be04d830aa85b03fc19c542b8d96431aa14c4752831504e24f9412a84f1dbc281542588e25072a11c179048150863868780a83f0f3422d8334a83b125c94ec845096548be91787692539506e0d390a0a833124c25954178bb61a52a05c6c728155056a038566a82704cc90b54118cca1a94377540f886602f2a06c845092e4442a05c6570ddd5026099835ca80f23f444954058ede141aa01c747052d50062ad8694a7ff23f42b553fd81f6093a9fdc055247d42b6248842121594fe642280bca7ef0aa41ab4fcb8e7a0a5a795c6ab049d3c0604085049dff3f2c780806f00da3bfa780cfcb1e5601ac7804fcb80be01840318fcaa363018428b875f011e46c427d51a98e6a4d722aac0490531112e16d935c87bb14dc8d443dba6fe0e848af431f80ba052c044431d83fe4d644518000848f01340d98235048e1a52061c26b097a217c42e9145217e467c8cd924509f213ec18f831d07ba0f6c0e1844b1096155406153f58f721c143c050bb80f242ea9f9c75f05494fc69ae814d23754fbe1b78b68a7db219400053eb82c20e6a9f4d3a908c14f9e03d9260a7cb17b489c52a580f24a940f753e3806a05348dd93aca7c349841a981e302854f7e10293dd829a00029edc6c9106d4f6603e915aa6eb1d849ba52b1806e08149589226a7af1cf43c152f38b9e4bca9ead10b00c209b401b87291096135c26a85550d3e165c9e9c8591195179e03d85e6a7a31d4c3bd53cf8ea6463a9e6c7150fed4f2e23984ac883b07e41ea841ca793217485f8950a78f1c3c94e53c5810218ca9e1c0330a3a4cda13dc39f04f54e7e3a4939ea7830b7439983a501124efe4518280a713014c9c4527b8e6a49ea9dec6cf21714eee39c82f7234d4ee62868780a76f1f4c1cd524b809a492a9dac2bf21b249729d9c07f07de49729d8c0530e8e0f0c14d53af80a213a29d6c72b26b94eae3a4805709dd214642888d309554ea63cc8318a74f00dc04753a58e2a1c143fb52bf8062017495f53a382be0ee40d853a185de44229cfc05709d94e7630d86150d2948ce4329232a737081400053998a4a25829cbc729271d4e5639a84d52336157418d91e0a7271cec29d8960a723015c58d52e580aa4b924b0c05112c14e3e26b84d50d3e16bc9c6c56b11fa232a9c5c73326b92c6e1798b1aa6d71cec9b552298eb248a29c4c2fd0e7a4e1e1dc829aa70b020c8a853838eb224fa9bfc3a126fd44fe040913ea7031cd426a53718eca4dc29bfc73305011e6e2ab879aa6fb0e3c201515fa2be107a99ac5cb26694dee43f88b2a6f31cec29f8786a6ef02348e082a4a6eb1cf43c353738a8a1e229b8c52f240914ce3b285330f0d4dbe3b38786a6db01fc58d536b8a5213aa9b4c773057d4d9e018814726cb017494f91b101154d8e03a80b8957f085455f53618aba168a9afc071029e0314938535d80760c848cd535b87aa32329acc041073e0a029abc54b00920bfc203535580d60f549605353921623329a8c74705354cf60218511267a0a02996d32d12854d3e1c7849908054d363818298a69711dc87450b7834242da9a4c1cd02d14d1e169834118f54d16039821301714d0e17f804900ea2c6a9a0c73d05314cfe24990aea67b45144a191f0a677010c39a9337073e4ce6473885505014cde2e584d6a5f74bec27d53358e6a466c88284d696371d9c39e8ad9a4ba0afc14d90d905312aee58d8abb03762b62999c04b0a7a02da998c74905314cbe95e8605252d453e8c8872b229d4cb68a28280a52b01dc94a532b881610141ea8c8aa653066423c86b5214149ee02184d70502170493d53278ea60b6415252f7a17e49c4922802325ed49c63af806f217e49c41525325964a4c8e593863d164549861a9876d224d48560af926123cd179e1a992148bbb179c2ee52bd80da4af298ac42909590cb6196879526294c8636d886912614a1e034929f068a4a1a98fc38f07894c763228b24a6370e5c8ec5319862e1c8298bc5f309dd4c560638318a627125c2595311892a12ca470c72d018200f419280e711c21352987c761261b1cdc3c1530b893a1182984c6a910394c1e424909ea60b114412743e787ce07aa474c06b11d14c0e1de85f4a6031dac88b522b8ea213e4394922aa5ff128c97ec6d121714bee8cf92f9928247c249cc79112714bde1e881eaa5eb06540b452f38e62135a609c1bd09f52d465a88c930376304a978c3410549213e4278128a5df012c976c73b09d54bae3b18786a5d311cc85052e789360982937c3d524dd415e1c88168a0a70be403a80b6a09b414c82b82d32099213e43b884ea46348c427d52cda59a13e2972c5f321854b7e03b8504a5ab36040e28d48a35301dc8d452b98ab2034294dce670d294a4642988b4a517019c1a087530549) (q (ReplayFast.packedGroup 6 0x9c401684c324792adea7c823b046e379c1a281431b9d28ce51994f71bc9286e482845308be0ce4349823908b21a1c11d8589098600b41388359145a28c4a7c8a3314363792519c321064a39b2518ca31068a0d0473f4a318d261a3434386911bee0d0c8a54a2d847608dc0a14a1b9bb2373c6eb8341064653e24ddc239047626ea482ca1b08a6117c19c93bb047208ec4828323064a375c137802d0e120a641628325098a377c11d82390646375c8ab8ddd1bb228b4037875f1b8a369c01b851313bd28b638b871108be116455b49df847608dc0a190fd067e05149bb49059436114c22f833927761a4c11c8687047636842c48e9f120a37141628eb113770a64137870900592416229845f06724eec50d8da10d0e1a4c2c48e9f145a04543d8823908b208ec11b8dc5137609bc0168709146627844fc829d0d8a15448578597144e2414244889f04b526ee3d8823908a608d4343823b046e26ec0168a3313c226f44fc86c50aa20c0c2cb840b120a23643e388231086540451349bb8f62114c11a8687046e28c44ef89bb13ee1b142a883030b2e102c48288d90f8e208c4218a232a0311a4517c489095528b611c823b145a28bc0164e9f88be08e422c823b046e0d5ca7c923d005a28c44ef8e9f145948f611b8a33145e278474fc1251bf6158c6e74da188a6117c19c93bb047208ec2619157005a3a7c6d04eb19d620b1c16e8db49d6339841688db29d3f14ec29e830713ee387670e82df05a6398270ece6b058e39ea6d0c45308be0ce411d8239098600b49dd8e1d1b421c4c38582c505be0b1c3c28e7a9c3b08ec11c91571c71368611d8239098600b44fb87190e26455c22c8da1060e3714a7187b89b8b054c87e4da18e261c2c3c04a1b88a6117c19c93bb047208ec6f28e7d143600b4137870b0e2639b419082c713ee371474f8e1d1d6248f46d088af228a4eb43c08ec6a47b09bc29d853d060d3876899852b0a520c1a6e2c45308be0ce473e826f1cda0b1c6f2832113ee08d44dd87130d261a1c26591a90b12228451690bf01ba25ec6d08eb12266450405783069b4308ec11b875f00de368250dc45308be0ce49dd8e7d1bca1ec411d82370986131474f8eb1007a1d7c0378a1b1cda0c8439a82c7233638744504a1b9cfa1314758806f0ebe130c74f803d0e1208ec11b8299053a0b1450d8ec705fe37140a68513011a217470ed0bf1b434bc4152923d1c05286e1628e7d098a3ac4037875f09863a7c01e8da108be08b411a84590a221ca470e950111ca23c426b84d509f213ec34f855f0b5e1b0443489010b2e04541a083571382039450d550180de1d7c11d8237116a4a2c1528e03067e3b460a981389c3b130c74f84c51d6214443bb82c51cfa01bc01e8dc5061205341dc83bb011a3874768885f22164bca9ddc69304721a1c11d8271005a130c26287090b124eec6f28e9f1d6200f4a808e6d05320b1417882f31b8a3b1c0a6851f2a07018c3a8872924660232a80c4c31d3e00f4384876d046a0c8451789bd01ba53ec76394ff058a0b743c285491b8953fe2618e9f0e6a0c8401e84c51d6227e417c8dc50a2653faa7dc97f098a3ac42618e9f0a220b7c4948a2b13f222a405788651b8a018c04653bb8d0e1a4c261858929fa0c8c517950129f61a1c34984c30b120c8c51795011bba010c2628ddf0e5e1c243b68453104a4eec8d390c51bb60b1417c850d0a8a466c6d38de11152018c1029212aa031cbc38484c509861db422986870076158c74a87c51d3a20948d390c5058a0be42868db929ff018c9f854fd8e12130ca7e8325145e158c732829905e61f1474e54fd9bae0a6417994fb8f8a378aa7cc2390476286c50c802ca9ef0c8c6eb54f5847608dc000831f028a04ec6e752978376095a8c5c6af08f6462a91cc603252e48e2a79c3bb052d53c615582ad222d53be0728242a9db06842188226a9d7192458e54e98d360394121940729a9539e3a0873f0be9235624283e10956230c46a54e58f2e1a52a71c27304e20d5aa70c6b1019a1a52a6fc69d2845537687d804d291d536e0ee81e10059536631a86390b6619caa54c3c32951535e18a835ca9ab1a6ca3854d38fd61fc439054d189361b3c0f18264a99f1c3c38187f6a99b1a74a5754cb8936074413054c98d9e074c13154c78b26216448a54c58d9e074c13254c38936077c13054c18d3a52bc48186daa97f1af4a5ec69d295e52ee48186dca973046412d94b7912e1b7aa5ac74525ca13b40818250a967096ca58c8970db552be23680db048552b62408820a95716bc32085d4a8eb1adca3a548f8d6e523aa54c7470539529e35b90d2a94b0aac18154a3855e0c0a1afc6cd106d0d6e1af845706b552860cd9284a90711e4a41549f8b5e21e2a4ec2a9080952264059488a937066c2fb54998d3e4e32a4bc1d7045152562508838a9271aac869549181fa43eaa47c4812141523624090fb0b0612daa45c47510454a7623a929ca913076420154878d921bbaa42c497108612c2a22c4972889520e0cc8248a9031d0c14c547f892643c29e6c73f279a1ebaa3ec7d50b7d44961f7807f22494fae3eb93eaa8f711bca0c54798e860a5aa05c6a5281551de3a387431049441e07e9106a8eb1204411547389020932a38c5510ad551be39f8092a8db1e74412546b856a47aa98ac4912629) (ReplayFast.packedGroup 6 0x17475f8e791d9e37fa76ec14d1ba93b6e0a5814d1b9d3b66060814907e3163c943406980d24a2219ec2df2759002611c823b067a00246d38db922ae36cc16f93ad0f7e45146e38943047608e48ab8db305be1cac8f883f11b7900260048e449dab24143a1826f0f22117434895090a9a1dac390882710261f6a6e8c63b03e208141008e871c2a014c981400985d6241422f823908a608d411d9157066600246eb872b006a3b544a18947228a219414094f5073a07c40fd82011ba6374476bc05523f13b5611d823922ae375c39587bf23e2379c6ef83f18a4a456a004c74105d63b541f887c900113b5611d823922ae1d043df8e6f1d2715ec04943f18e564eb48a494fc8013053401882eb06424eb49f187bf114a22a4004806300c221bc43280e70aba1ebc1f887911d650cf619e89049d233a443b687691d053a4676a87711cfd0fc6749876b0ede3b521e1c06309f50cf619e82eb0786217c432910b128e3b5c8c743c3867a0bac1e187291db2442c4a187bf231e53f48f887c90e961d4c7488e931bbe3acc75b8e77257e0fc49f38dfc9d2718ec34686910476445c7498e830c663b546f593e1257e3822749c50b1d26209c6f395051c653a4e71b95051bd93a467478e91104e3a4a76cc2eb006e1ca426588db09ae489c2e08e3f1dba05349ee808d03e23b6403082351d0249dc7084ed99dba0534046806327ba07ec0f88239047609c476c82ef1db6385c02c93de9db708d411b8eda9dbb08d46e88de9077a06bc0f8820f011e017c6e94ed9846a08dc0a693dd011a07c40fd80631db23b6e89281af077a38d276cce172212382a19ec3c31b4e36dc01e833d058a0b7c1698db31b6a3b6446d92271b564ec46e44ed9a4aa372c3a7863b0d1a1a4446e919f0f7e371c3b693b31b5a18cc95e91171b790cf619e874f0ea6372c6da925505de36cc9d688a911ca3b5a19ec03d0e5208e411a877b067a250c6d5910b228a135c91391a90b8237246d983bd00a606ca1e1c729047208d41748ed90ef60cf44a18947221645144328edd1b4e36ac01e91a909ae489c6d985c11b92014c1e181b29db30ba43a6874f2a16217c76d8edd1b961f2476c550ba2163b5a9efc4c500593b7601b820527ba53d276dcdc727be379a76bc7530e9e1d343bb87c92a163b5c6e38dcb1db3209c6e64ed7a4923b5c7698ed9104e3b6a76bced710263b7276bc73f0f9e204c76b8e852a1b1e448e1550b8c762a04a84c4c3098a1532981c239046a1a1c34881ad260606aaa83c74127ad54160fd93dca9ff08e411b862103cd53f63a7877aa9f70a3c19951e9847208ec38d91e8a9ef1d0429c93d78af613aa9b7c06305c24dba9ddc2d526df08140475273847208ec939528d8e6e15143c0523d8e7614fc9b7520d91460222659ccb304fd24164828e529d8f14b48ad4a3380be07cc0444a1b8182052407349278dda12ca482c45308be0ce44828a1b124e36bc519804b1c8a1a1c349804b0b120c949064e9f9c9214447284a339b4e012c024804714661f146f18e9f0ec215248624e9f9ba2375c6ee84530d0e11743488de9079a17f474f4927924e3752739c063047608dc0a183531bb20b443af89de924f249c6f2c7c51ca132ce454886527b9249e6f282dd0e5e4d74454886514362414017823b046e450449393f1257e018c0308dfd1d8e39da493ce730ec2143465985130a2e249c8fe8e98924f1a1c3b086930f8e249c2c48ea90dda168a659c453064a117c19c8cb30d261a1c49385891d2a48362b18cd299673ad413b84530d0e11743488ead0a3a3a5402a83cd1c2e17e41d285cd196539ce16e872f26ba22944378761029a0c9401787391ce6039c00493b927e139ce0178e731da31d848fe4e738ac61ce439787610f020b74286852f27e2018c74a4de594361d840a68325120a00bc229845f06721a4c11c86870d2208ec6f28ed1058a48348ab80530e7a0a2c17e85891ce6334c2b18e871cea38540ff80610112217485f91d31d4a1f3c3fb87810a8a17da906c32508a6117c19c920d0ec21a4c3438cd323fa1622906c7610ac647f47324ed194364a34739c4530d0e20926f2c45308be0ce47398de505ce0c9463b4de594360bcc6f28ecf847608dc763c35302853796739814d064a24140178df50182379442f886d01ce158c732853b1d8d379602e82e7005e02346f2831e9d8f021c2ae81570b4939ce73982f305ee398a739ca1b0ec20c949eb8e7291c3158c4704e7388a6117c19c868d0d22398c8b792551c4e39cc9b98e690c66181c66d4e9f8b9e0e946594e7d87de4832736c239046e07c40ff81f31cc6389c1f781e49c071afca594de583fe08140fc8e0f1cd2389c02a920f1cca144c7334da1945a055a55bc23b046e3b4250dc7bd1ca927063b382be920b114c22f8339047208ec4828a1b04de455c4dd802d156e270419287bd1bcd270634386930b12117c11a84591bca3b3c6d083591cfa0d0c52380e51381368617987bf1d8d2ade729845308be0ce43438693047608e450d91570b1209bc0168277120a1164a7e83591b41286e482845308be0ce411c84590476286c5198ab706b209c451e802c956f28cc11c823b046e53e455b8da11d9e39b41a18345007639f47018271027200b40a2871129f60afc76382c529fd3686a7c823b046e050c11c823b1462)))) (q (q (ReplayFast.packedGroup 6 0x4dfc75191a91bd131ce11d8239120a1cdc3d787170e3200b4017870d10a20a5c0f6845f08b208dc40988bb0a1a15142978c73145a0d641868ce31b3636b409d850d028a36dc6d98e389b6f02340008063040a3ab26d9cdb31bce1f046f64db390be4514a548ea10f823aa26d6cd9b1bb63a247438e6300c61cd49f84d9b85ba0b9c7314ce385ee1e0a639c15711761514346890510261a1c37785a69177241439b94210f5d214639b857b0f5e1c348fe429783da369c14b890489a7465c073438d8b3a43f214bcdb91b8e1cdc22f84590d0e1a4414b830d1b6a0d641a1838d05fa53cc9c48dc91b5617f42e78ca906ee31f21c6c737061a36d41a1845908ba36dc4288813071a1d8c6e5840107ae33ba1c6cdb704de36e434386911b920e1c1c68053051636ac2fe85cf0746338a1c6c737047208ec01694f90e2e0df43d789810b3a1e021c3c45308ba3f2c4dd805307910c363b394f4852f371c39b8db309a60a5c2ae87af0f1a0c34a828db309a60c841c6838710a31f046e6438d8d1a1a4417b925527664dcc6e58dad0c6637043038c72870f36dc6d9845308ba204c6e483c7074232d2186cdb30e6a0c8413584bb1b8e366c22f822d046a116411b8db506b23ac41a187592352306c6358bbb1142229418180dd01b21f0485f893d1176102c1c3830d05460e34244846910a1134e6d9874b0ece1d946da8eb11b7a0d0c03791a921820a9214bc2972a0a46a214bc735007a22a447293b909a907b6482879103da3a4c9f387370126157493c8297234e0b142698da71b6636e419091a9007622944378a1b1d9e36a2269c9050f221cdc0499279052e1d8499193b909a54f869f085170a263a629f0ce950a3a3ab2991c0350062375a269c23b046e241439b80930f2249e48d3950b0b3a04ec16282970aba3a4c9f0806309a639946ee814d064202346fd885f10da286a269d3e100c624143c88737012649e414b855d047608dc162950b0a8a166c2ce813b1db6023442f885d2216467c26a84d30de21cd42e083c3264639a2a85c9052a071cdc8cc42978ec20bcc14b52798ec249e43c053e1920a1cdc049855d0f2245043b08e931d2a377c9f088e709aa1cc439a8eb51cce0a5c179927921894f860a6886710aa52a47338297058a4f8495f8a2d1bf952a616e91a8a7cf002472851b380a652a214bc26f08a61a1c22e869113760a5c00c94d30e423a2e4108dc3904e1f6a0f6c00903da39424a6c0632366499a253c601078507b66e18009120a114c22f83330e864f9c18d876103da129c9469502894f45043b089050e861e443ce868d08b220dc946883d0ec237847568ec300620534031875b2a0a46d4046885d10c242fc8cf8873117624b41e186c1239e38bc3d882a5070e39e43e582f30bce45bc4a68dff1d1642c40608127094e0962a82c2c50f0507b66e1890508a6117c199863b2a064504348863b0d1a18bc3b0823b0472455c3a1826f046a1164343845d046e1e0c17e82f3050e0a14200802d03de20dc40985f50366089c0f689b0aa071d846e18009120a114c22f83330e864f9c11d823922ae09bc18d878305e60a1c142802d0f221d848f48783058a117c11c8453046a1a3422c86870d221ee4413833f06ae208487e87f70dde05142fb81ab03e2000443088bb070e2aa441f8e5ca4f3117c22c823b046e16743dc813b06ad370e004890508a6117c199874327ce08ec11c826f1b861d8493c802d050e1e0a93cd1410ec21d0c93c8db529eb0bcc3c152799b7a1d843a1878329ea37042298459058a0bf46db92791b96209c6e684af095229daa7ac76125194f9e11d823922ae14348ad93e72332370a9f3c50d27ce144c8cc8eaea7cf14348cc8e9c8013241422f823908a608ec004910927be455c1998e92a7bf14348ad93df0a42147c28c93aca7bf36f42888db8a24344845d852618f7e3a82895c45f08b208ec11b814322564812893c85f0111002600491098f7e395276ace051c3e38cc4a8815b03e639fc0e383d1224d39ce3df8ebe93bf017402f8dff227a37c23a7c7bf1d650026004823b047244248ab9261275a36bc739814d0062241417593df1daa3b1c3a7874b0eda39dc03089df011a4f246fe474f8e521e443dc88271d6e1d3c91993e180624afc0468dfd00c20d4c73b4ed5920a0024884926127be08ec11c91570eee3ab476a915aa7bf1e443a1826f0d1a11649ef8ead098a1dac3909117100620da9efcec70f923ae29d6ce991d8e3a52930c9051b5e00248848e73029a00c411d823922ae0bac031808d10ca251c93091f10e4e3a8c40992898f923aa2930cdaf00124424739814d05d600c4a814e73847608e48ab82eb120a1e746f08ddd006e1efc6f38ec724c239cc6ef875100c646cc1e14e73806e3b1c9308e731bbd44266d782eb001224143ce845f08a60ccc3df91091bc2375c6f380351d8e377c3a8806324c2023442e919f078639cc8a4cddd1d271d047494e7380c61d446ce82eb045a46d404686c110be39cc8858dcf0b164e5a884c7bf1b5e0bac00491092292018c9f18e38a21344247638e54a21344247345121a2420c1a943c5390af649de2f484e6a4c3051487e8edaa3f353fc715514985d61ddc349868d0d0e1a4494d93e30f7e018402e805f1d6639dc6fe8e2d0bce49841f7830aa2130bac9f187bf00c2) (ReplayFast.packedGroup 6 0x117c5048333050e49cc144826f23d226743d38721098a0bec17f8459095a283c1c28a6494132414004897912ee08e422c823b141209bc3a1804905e20bfc14e802d098a28448578a0f14ca0de45154a11898a25e411c823b1422283c4c34a1188be11640a98df306ae42bc5078e3b0682329a504c905001225e47228009120a25e44bb82c5133a37542ae803d1c720c848d488a510de286c4fc4a079c723914502c0430e6a372c8d449f99b8a37ca4fbc4ad117526764828009133a25e44bb80a30b4926de4fb89b70a22146c75649f79d2a3a7428a8e98936f37a4757499d847208ec4ce87090e1600b24cec905001225e44bb845f0472114c11d899d005a1c5c4db82ff1b4126de11d8239133a00b438b89050f5e08ec11c899d005a13149398905001225e44bb845f08a6116419982f1136e27e474a8e7513ee0d647508ab7068628146fd49b788be11644db84c51d5e39ec22f845906b23b2455b83431c0228162c78a4893f3131422f845913f20d6455b8a31148614443a749f9a4e627de22f8459136f37141ab9250933b241422f845304de1c646d049798e82012c29e93d692ef376c6e8800908be114c4bc826f04e20ccc70e89f71b5225dc1908dc504e2376422c94e31b9e0d044fd4977846a26dc389826f1bae039406d8a0912ee167489989f9140925e64ce845308be00244bc80490666011c0178ddb1ba2281c6ea8e451c1a0c8419e88a911ca4874726854718de3a7c8ad9108940f012471c499d801225e40248ddb05be38e24bccddb001208e411d802d12f20ba416f82d3140e02cc384899c940f376c11d8239005a25e417487090012241422f8453140e151c70383330536391471f86870d2212d41dc85f5142239342e58a9e9423386471085c9153d281e16982df05d2267405c49f98a22399a4ced2731c7238ec71f829b084a49724bcc709098a376c6e88009120a27e414d8da712f226745038a0f9d3e39124cec6870d22151c2d080ad142226743e48e5d1c9a204c32585f5141d369e0048459028a02cc1c28da693f308d44dc84c51bb6117c229833313f236a46de8511140e37b46ea4e078e2e1c242ce87ae9bdb039406d8a0b0b3a25e26f4c50f1d79376e7288dd1801237362a487889b97441426a4dc98f7e379a4ddc0491375371e6f183211cd536a66d48ddc8f0f1cdc3c34dc19c720b6c71f4dab9b5637526dec6930d1a1a1c3488ddf06424a6a6dcce01068239ea6dbce61068237d26dac791249d36ce7308e1d251639aa6d6c2390476130c025802c9b570c8471c48df88be116446f4da9864239926d3d0f1140527e611c823b13ee27e40164da186661eba688d20d04f531b61d08c6c99e310c41814ce38e6e31e63b3878298e738641028e12976302348e09228945b0184957922883db055c56f4009801207b47284981847208d402983b9043a06aa186c2e71d190a5e29c927683db07b4482845f08a6116439b829706660c346d38dc7130233c46de878305e60d649dc8ed9145a36a24c0cdc7047608e48ab845f08b21d9c3b2876324e636d41ac828700a60d0c9b98dab1b9636f46dc868d0d0e1a446e0862f0bee172c3018d10861b114c22f82970666241439b81ed08b20c341ae8ce31302151463991710f0a28c43b28c7b05a2366a4c0c1ed08b21a344c089fd8ec620ea4c0cce3061a3b6c22f81ed08b20d7411d823908a60a5c199915710a209bc4828737046a1a1c3488cf113020afc51889fd005a0a3c02985f71b360b440308bb118f2023463e885d030a42fc70f93831bdd366e6ec8e7f1cee3b646fb49fd946227f452482d11cfe39dc2c78df6930307b41868edb08be11641ae823b0472114c14b833304de0a1c179802d14622602678c26f047208ec262852f005a0a1c3c24ce38a1a1e24639c45308be0a5c19981ed061a45c45188edb08b20d74137823904760a1c016898182ae260246fc3591459214601880371bb90c36229845f052e0ccc482873703da0c321c6c76719c50c3611d845f08b208dc0a1830d06b10e1e2e59238852f241442882971dba07b44828851052e0e1c1c6873708be116446f946306b1249e72285131c91237e0f6890510a20a5c1c3838d0e6e31cc6d08a2d08a6116446f8afd124e1d943c0492788a611649f089270b5131ce516815711750e3622f84590b3a0e341ae8edb18e622ee45d836f06ce2bc2639cedb08be11641ae84531606237e5188767057e0bdc2564387920a214414b873703da117c11c823508b21a1c348823b0f5e1c5c38c870d005a31cc1c3928d0f0617d417b82fd06b201645168edb1462237c2168433035d237e516815711772bac1bd8afa870f31cc4828851052e22ec16283871b3522ee4828c73047608e439b87af0e2e1c64016802f0e1a214414b81ed08be116445d830d00a60d6446f8780994f329c1bd8cf091bf14342a2852f145a3b6c6d68db310be2174885919f1b6e237c6e88e989b6f3ad4769929f1c0d36ce0468db700c63a226d6c00110be442c6d68ddd11be37a26d6cdad11be3a8474a93671bf536b675a8ed326ce381a46fd2f32492386245dc9050d0e114c639823b04721cdc3d787170e3200b40178851052e08d422e869100b20f1c45d85450bea06bc0f8850d0a8a36b46eb8e651cd239c49ee88df249136b676e85450a5e36b46db885f228a)) (q (ReplayFast.packedGroup 6 0x38c403f8e7b05671d7c49f41ed9c02378c00480a9057a021c0db80851ca600444bd8ed91d921db402d801f0042394c3c880310252114c343808d10ba467c49689771d99049e15e800900b602a40948e5308be116411b91c526462604046885f10ba45148cf82b3097a07b419f8357056a0d7403f82ab024e39ac6f18e011c6209ac9f883210182212c3788c0b038213ea093c4bd0152002402d81292646023442e8873233e47143a884fb127237d46eb8e270182049c0e081c513fe211a49cc0a90012016c39581290ea2394c11693e31b3a373c6f6914885673abc6de89291ccd07b600481ed010e0c1c15980a900b604a49918e53057a2604046885d233e24e44c388ed27c637224c3d2511ca524e60048087060e0acc03f80a900b604a49918e53057a2604046885d233e217c8a2801f1cd6378c7008e3123524fc476c892d1d3a1ccc7648ecd12723b2a4c0d1c5001200444bd8eaf0a3e3a54749874e92f7146428b85131d7a53dc74e48ed9bea4a7c73743478b1e46d20f6c087015204a40f691c50152021c0ab834690c3202c31c434786ce2b7215ec0870012020c15e830708b201f422f835700b600440948e53043221d41a38e7b1cc237644308e7490eb1494a8343478012016c1a38ec91cde379c75088618a3e4f8a1a3d323238a002402d80a9245222d4432808d10ea0d1c6358da90a3e371a15ec459001201f422f808306ae020402d80a9010e394c15e8309043204a443088ed1c0a1efc70048ed8dfa217485f887712a24e0c76448779cf61efc73f48618252394c286830d10a221d4430851f13f239d4715898112a2385445a88651465218643a88511bc638c473d8db91d3a030428e886090eb380428f8dfa90c306fc75e885d130228cc70d46fda57e375215ec00908b201f422f808306ae02a40438129057a28c40f6430d8af6451a15ec459001201f422f808306ae394c10cc7910ed61ee2094ce53058a26ec10c897b057a0e1c0048083058a26ec10c82bd0e860e1c0048011061a0a6c1dd897b00f601fc010845f0d1a116434882eb1d5e38c470086fd0252261c1ae8ec90c723b341a28d0c8dfb3abc3a184530d0e1174348858f1d921e4474591c2857b0bac16e8e6a843308646d741298f2226ec162845d0d2225ec3b6830d27660bac16e8eaf1c0238c473584bd00c6052c3a183870012378c0108011006203048e1829b05320ee41dd831b1c361f6c0f9815b057a0cfc094887510ee21b442588ed10c2286c37e8dab0116157474e850d228d0c36175830c93772e3c3b189ba971f26ec3b08b8e870f013c1c349bb8e6e54124c3c45f08b20af4a28925491df1d042618e690a4209c434982390d1a1a1c348823b00aa3684016929b00fe1d4471381fb0c0a4af4477891d22a615ec277453783b208921c3c74306620a6210cc3871c7601d410c82c5001226ec6e0438784320b3c71f4219858a1a34348853703e2086410f82131a16261c13892551b5a18cc6718e21241226dc7128e491c9a38347228e5900da0e1a710c2711b5a084c10f8219047208ec28680a724e600b492e84c507a238947248e0d00da39147268605230538762c191da829f053c00449879a1614dc16289871c3a029c939930c9c3b387405092730f0d387671080b69a1714dc162809d00ea261c39b930f25d62e3e22c868d107514de162845f08b21a1c3488b8f0a6e01c403a807700e60d5c7148df11c5a0b4c16383411c62389c9879389096a38cc7088e0b1c6a17f42c78e2b0b9e342a29bcb8f058a08e411b8009008a02e493989bb1c3a38940f381e507e614da70ec2c51c3a4ecc71382df1c6126ee19889ba8a6f1a3434885370a9618ba5c7cb8f1c5f0044710c0450011386622986870f5e1cfc4104d0d8c1a3432709c7690f7138462a18788971f2e3c0aa8009013201d41628789130d2e3e4bc81b7058a1a343438691017602cc2a385490a6201d431893030bee38441698e9d1c363abc5c78ebc9c231a4434385f70d1a06dc3188e791cee39d47088b8f8c0a172c0fb8b8e9bb70cfc6ed4ded80c600dc04691b510be21742c6858b2216467c9c783c29bd3080487b4ddba17e0a92299c2fd0a653746168834103f20f5418f91c105410a5e3a282969b9743048cd4dc588be114c11a823b0216043c02783349b57144c27c4da782aa011405b4da1847208ec13880830059329e39a80432376466a637c73d0a652ade165808c837f09b443990bf054a0a8409386fb037e211a529d2732265290e008814294233acc7198e7f12de3afa504d0b30955281e22c868d107127e628f85211d3126960419368933b191c0dd8e2e930f39441698e3a92f70b441758e7a92ef209c0da49738abe21e24b1c51712c525be0fd8605236102a60048dd5029205346f980711b5d002605480091baa05244fc40a9920a00244bc8977130e02bc054845f0472114c11d896f005a09bc1998dab12f525be00489870a6224144bc8977016202bc2a4850d058a117c229823512de25cc6ea8e451ca23924394899d0666281c072897e933b0b14229845905e20bec71d84ad1c7e01bc4c28413054d261e482800912f225dc22f845308b22674504833305120a1c14287a704de0bfc17d927323d21c842628a11095a283c11c823b130e294c5328e3f015610644d24a11920a00244bc897708a6) (q (ReplayFast.packedGroup 6 0x7b413584f90252394c43a8e750dfa01846fd814b0e9e023243ac74127311d3e518874e89f3394c2c181290022016c041807d23b6051443a808d1cea4f246fd426b83da049c0948e5308be08d422c823b04d613e4008805b00fa0d5c2c182191c3a04440a2831b066202346538db70e9d13e613581ed024e394c27c88ef88be116410c82bd06ad13e6135812702521bf451884f900ba1d3c43bc14b01191d3e42e90bf264e21da135c1ed024e09ac3a78083029613e23a7c4c51b42013c02680831d9e1a4c0a281291ca608d42c18ec7021e0c6c0a58df5266a37fa349c14b1bdd09ae09381ed098a3684027804d01061ca40948e5304d61a4c70787bf0b06387c3c88ecf1bde0174a7e8ca71c460c6c4138e188d2704a40f684c51b42049c02780831ca61a4c42f885d2216451485f88810b064bcc46d874f0252394c7638e691d82024e494873f0636024a3a7c083098a3684027804d010e117c22c86fd06ba2694889830b07de1dcc4ef80830f7e39cc76a852d0c02482237ec11509f11a4e3b98083011a000402e820113be3b3c27cc7bf0d261a343438691057a452a135c011046e250c4a3910b228a219426b808d0002017c0f8826b1c1639f4a7f8c7284d739b40bf8280845b399470a8743070e0cc414e83b9061107b60938e530dfa08b40178037006a00cc0f681291ca608d411d858309f204441988e651c1e1d0427794f70be639a44778e711b6646dc4af422d9ca609ac11681451c3908b613580d30252394c11a823b0e9e018c046885f221645142c18111126e0c6c1988929045a13e249bc12900c6023442e90bf10be45148858e530f22034c11a86870d2208ec088831b066224a41168db31cca09c43b684c30e8213bca7b88ef22fa17e23a7c1291ca608d411d85831c3a05440888dfd06360cc402e8e67011a228c494426b9ca61e443a7858304d51d3e027804d002204a418d80f70e9e45144948e388e9f1d3c11c823710be23ac046808f029607c4724875109f6180487e81e71bde07cc6f8474f847608dc031806100ba39dc6fe8353027109ae027804d00a2034c0948235046e043c0a2826b10be0234000806300c2017c0f88e951c2e399c73b8e2d0e520c7473e8e8884d704a4729914504d63854732872b05021ebc1d2873f1d4509ae8858e53045a385c9798eb50e7e1eba116c729097604a411680630ea202348da885d233e13ec4a8880f1022367c135893c8dfb049c37e81451ca61a4c34686870d22052c3df914b1c3a004487e46fd824e24dc3a780d30252394c11682350476018c3a891b5011a217c42e910b228a467c27d87bf1b4625dc4a88ea10dfa161c494831b02212546360872912a213524bbcda30d82034c1168051009e3a847378729270225462a8938e89f3160c11a823b09f2054408549379ca600bc01b80350f7e1bf20f6c693046a1a34343869104764a6c0f68e948dfb08d411d8ea103da39ba27cc235047637ec0f68df4857b054487e41ed8b0e070e1988110824f0024093807b03da21dc0948009024e01ec0f68e53057a13e437e81c3006237220e1c00900b602a4094808d10ba42fc99383430012016c09487530152023442e90bf2582467c42f807b00f204540088e53045a3acc7198da3142212f48da84fb0d8218240e194f727aa3a8237ec00900b602a46f18e7b1d9200c45d844f98012004427c41ed857a00240088e5303da13e64c0897b09f23aba0f6c1271ca61e44004807900f60af402d80a9025207b437e8ddf1cee38b4018808d10ba42fc9939219067e384c75b46fd825202a4004805b057a049c03d80791ca61e440f680111baa1d4408a8129006202348da885f10ba42fc8cf8e250ea213ec36084bd1ca61e443d88129045a24b495e86090dfa4c9c922833f0386384c6d28ec327aa53dc75246fd9d06209c3e48e8483db3abc6f18e7b1c6200c43af8937011a3b3442e8ddb1c25049e15e812703da1bf4757493992ee1a3422c845d0d221f6c40988368dfb37f40948ddf1ca613e495f885d217e4a2c73b87430012007c008802108ba1a443a787910eda470c3dc82ab05361f244a88eb889f3143428f830d1d2907b609382bd0012016c00880a9025207b428c8751127201fc27c8031011a46d442e8865233e251c4c386fd0f7e381237ec07f1be21ec437e4987801201fc7298743003e0044010845d0d22163c37e8e330f221db48e187b905560a6c3e48e3712a3534c6e146fd8ea2016c14f8e53003e00842298687125a4af474886fd12a23afc761879112ed25460088e5329ee3a84752882725111bf609492ce89f31d4428c81291ca608b46ce8dcf1ba61bf442f885d2216467c27c84fb257a162c2c68de129ee21449cb8ddc92731d4428c800900b600440948e5308be11641ab893910a200c46e78dd912a2259c45a8de711e21e44a7b84fb1c2637843018dea9273116422f8357010e002404287510a32016c05481291ca61a4c34686870d2208dc046885d217e467c27d8601127237dc914924522960f443c881e9130e384c7044987811a217485f894d23a637fc10b8df892731464004805b015204a4046885d10ca251c85f845908be0d5c09485191ca61a3422c928b1b361e4470988372566204c74048738e5213520f6c00900b6004405481291ca6378c700803112f6023442e90bf03da) (ReplayFast.packedGroup 6 0x1b0c0dd82589423191436f49ff8c7a437a4fcc49927ed27de36884a3106d19fe2a8869f0cfd277e8bd86dc9377074424d83fe934b116c2278285066926761ac835d018a50c24c3c6b5049d26063d684b692f703741214977850a0c2a4b3c4a304c116160278331053915d62ba85850d29254639f950c927f00dc39490f70ea21ca48f8803712862504885919f09ae19041e149378d8216bca638610924f00d439590f6848b01341229259249505860b093b691df018499348ed8e860cbc14c48dfa216451493d488180aa4c5a428c04b017114d62a192a8863b010c39a84d6857b01cc0af820d03d50a9e0dd81bd189107b611c823b03d9053e1d2828081531d04943409f87aa0a9a04cc07903dd024e03c8142805f00bc6d7809f012601c40a740939ca6024c04c80a900ee25e409440a99c5e02a2094ce451c9a143c7244099813e38bc04981291ca602a422f868d08b21a4411b8077013201d40398097012a0d5c3188c7b16a223b204fce2f1ca6027c054c2bd0011027e0548e2f012604a4729868d0d2201dc03a809f013a01c40398631063a116422f8357046e2b7c5578acf15ce06ec47640a98252024c29a80090152116403a845f00e20d5c440885100ee1a3434880730c62394c11b88df11da2b8c04d8aba91db38a41a08df091bf25e44db488180ee1a3434880730c6208dc57e8adf16022b4c04d899d1565214629a800900ee1a34348809300e618c422c807508be01c41ab80a90252394ca818a3110a20bfc56f4851801201dc038845900ea117c1ab80a91462220457e8b0115fe13cc6de45359c5e0af472941c38e6a010c42840938386024c03b85351c5e294a05ac0b5016e087c1824093805e36bc71788ed11be024c729845f08b225e415e831d001201d4038835711de01c46f948ef80ea283c71d93470682025c57e48ed8126394246fc547038521d6037896690a34bcc1d293388d271d7c03790bf239e0a92049c02f0126152c6d740939ca61cdca318e530e6e4664094845f08b20d6404981c300e228c442888750d262206054845f08a62bac56f82ff066521d6054845308b20c6c3c48097060227da428ce530126004415e81c28d27025c3c442bd82aa38720e1c02f1b5d049e02187352335024e72988751ca61cdc9398780805f394c01781270386024c15e8926863b051470e80a88387049c2868e5301261d9492f41279ca6024c39b81c30eca049a0e1ce49005e024c729831d006a00dc11a823b057a2144732858303850c76031802f012604a4729823504760c7434982bd0b0638740a88111028a0c6c198808d10ba467c4768ca71bf64a7c750474f85e60e1a349c0930ec2394c3c8831d00c600bc39b812908be08d422c823b0d2638740a2808d10ba42fc3dc833f27e61d3c1ab91c31102160c08848818986018c0948e53005e0c7470e814506360cc47228ca71c711d3e1a98e3a8d271d843c8871b0e3a220218ece5301261cdc0048021003e0c743c8876111021c821a3c79111010c7618e8063025202a4046885d233e42fc0048e5301261cdc34983470ece01fc3a786f10eae379c9f894f511d91d3e031808d10ba467c8da84fb0e9e38cc30285451d7d1d3e2c78df10a8a18146ff469380c602a4046885d233e42fc004807b00f21a4c27d874f245238a42a286051cf11d3e004807b00f213c42a28a108d271d5c3af8e7e863b394c049950300c604a4054808d10ba42fc39b831d28c60d1e2788d9b14624fca18ec0630152023442e90bf001201ec72a92291c750af629d9506805f0044004804f009a014401780930252394c22f84590e9e237c3b388ef126e0af41ae82bf05ee0c74031893f068e07fc349808f127221748cf88ec8d273a846fd814b26c90d1e0088009009a00bc70f86931bde1d5c1a3493f9d1e37e449ec757127924e627c81ff242622a218ece951c2e399c6fe8e890e6a052c18e42bd80220af400449378ece00440048051251a4f82477c09311be1d9c00c8e530e6e1e4447791c291bf24e43a780170032394c0498737025224dc008800900a239d473b8513005e39fc46f87571bee24f60a5834692731d3c008800900a2024c0948e53053e018449c93e1127a237c518893f10ba42fc91482a50ebe3aca49fc01100120134017808d011e052c34982011bfd24f600b80190e6e24da49cce5310ea024a49bc7910ec21c84477c791002e0064440c4530d0e24e243ac01100121cdc2c18545251a1c343d780f70b0616923a7c0930022450237ec735063913e639a935884d709ac55a817b158d09ae0c2817f155508b63b28737024f14bc3c04093810e04a4729845f046a116409380930a1a46f472885190a3e27e42c18e95045a0044017804d009e4f7c70a8e651d4244ac1ae872b1bf601740a58345224209ac0448a2d10be217473a914511021dcc9049113050244f430083d102e6071c715426b83e207cc8fc422d898a04a472982350476368470e81111cea054418d83310ea637ec732893f006a430449441ed84de013c01640939ca2049c0438e5303da1314049802f006e00d40198da110ea08b2049c1ed024e394c13584f90dfa23bc27c8e530b06131427881291b423b3c028804d009e37ec70a8e6500ba052c9d6808d0402217c9e0914501263a8a37ec12703da09ac26286fd1b42014493046fd824e))))) (q (q (q (ReplayFast.packedGroup 6 0x4c5c02483c498eb38ac945842d243231d2748ce911aed4a2e715928b23a311bc8e853358e7a1ce41e54c65837a06e463253318e2a1c3440653298cb216cc26d9118a64f525441a86cd26471dc44065303904e4c0a98cc27304e20d6298bc3c525360a62987c2ad06b54c0e1a58400a5fb16cc32c86ad09b617d20efc1df03b600b2979d2ef25e301fc1ab4e23891a388a63ac38306fa31d2977c35d06ae1db492e51558d5a455296cc011027949de93b8d0aa59f032c9d45201a402011400d8108a57f1adc11a947524aa1e4408952b38f3a207a957c6b3096e1e8c92a52a98b761a52746c7f31d1939ce44d8df791120822491cda308f208d435a93291246375c7398df6a5370f143a383c89bfb0e3c6fe529782d6523a740c3c70e863a02946ce6f08c14a2e1b88d18a51301e40f2528780e202ca940c6cf04d144ae1c7912aa4f71b3c0f18268a457125487851f9a3f2100a8f7d1ef24563c2293cc6d1131127f63b089fca4ef0ef4a47488f911e12aa92fc6a124bd49ce35b948f077a2092930c6a108d2497e0bd8240a433486471541d583aa51aa92cc45b07660cd292ac9f702261b443b48fcaa21344246bb521988ee486421684ad085a11dc22a8457288602f2927c4771c3a0cd434383bb104948661c18c9e875711dc1d59218a49705eca55514988ee0a3c8a451cf88ee0a3c8e7524988ee1fc43d5881ea473037411f522b85d60b44835521da152169a716c0731c5948661958460a427099403c90b8a41311dc0d181010491480602280b2a3ff01cc0f251fda34e27f43c151f98ee201ec15f51f78b7e1a527ead1f705c20b547ea51f79e0e0b2478251efa3de0b5c16a8f10a3df3fc41768f06a3d71d8c40687070f0547a61d88460a3c705ac1135121a242474e03981eaa39f011419951c5907a12c28cbc35d06ae1db48c1c07524b945c6286877aa2a7011c1e54e7b894239ea8a5c49f21ad45260808332a1bf190486f512b83c6100a1f1c1b907c538663588e18a24b121420984aa85871b4425182c2a2430e440af83c4a227202c41d5109972e106c64f510583420f2a6fcc4771bf20f1287ec285066d39ee3db87b51cf543de1be8cdca1b7126411b81d1137611841a489669f9726240da4edd8fe60f3276dc7711c353b563f98e1e9da704647aa4ecf88d225ea766c7b10ff2386a765c6830c613b26038807904453b0e10b82649d8312247114ebf83ae13fc31a4ebd8d061a3c2c44eb984ea39f275bc31308c13ad60e792d89cef01c405b4107820e39da759c4a3022a4bf2758c1c928993abe14283049d5b08ac1128073016d3aa632d85b324013a96247825a9be704646f94ea384720e4486b4e85826e3a12750c661044d3a7e64f84111ab93a7685c80c51c693a6636890c69d2b42e40658e349d2335742098b969d1f116c1ac4e8d88f2478a745c79106693a2623b845b07620cca161c2c300f64bf25c9c70325012d165c981c516893a1e22d8451078d3a1609a802c9ab306340164c4784ca43840f54b7596ea35640dd8c469d070e4c3ed4e81878e0f2473fc053053139f61c8802c9cf711dc86b90eb07261c8273cd0b104b539de35a82509ceb0e1c1e64e1590123852739c191005939c61ac8e6b06b939be2ab8559063139b6875931908c133b62438cec9cd701ec92e4e69850a0c1a676c48519d9399e1b68d189ccb0e4c2304e638e0e1c0c4064e619bf20f3272ac46121d60c4c3904e1d88ee387271bca09230138d613290b900f204f2719c05109dd38c601181ea9c5f430414047d58faa1c82716c07112cd38ae1c28d769c5301d415d4e27861e11dc01790db0665388e08c86c504b538864fb8e130225387e26d86670bf5387619a83ab08c1386e36884a3107538660d382509c2f1edc3904e15900a1c82571c6b115c5383e2da85f49c1b0c4c3cd4e0b91b212aa704c6672935381623e81070671380608a90b89bff1ed43cd4dfd893611826d1c4791b4537ee0e286c304b137e622d833a9bef11e48504df5861e0cd26f8c2dd27e137be01f93c0971f2c045c7493f8a2224fa516c2d1145937460308dd09bdb08d4a704deb8d7a52e26f3c46d29d1378e03093ba9bc3145c9b7494d8a2e25326efc2df27c5107616a841c9bbb1cd499e4ddb85e64db26ecc5112455375e00991f6958f1d1456349ff8d7627fa0a7c733029d36ae0318daa9bab1274a444dd38d864a5a519c033146523860a488e09b9f11aca114dc985ae4f3a6e3c477287d09ee01f827a9b87010499b43e782ca0f9a119c06725e10576119815c929707d44a54aeb88da2baa6e0c043270136f603793f29b7311d4a424db78a3a49226d9c04125e536a610791249b4b11f49fe4da38d62506a6d0c6a928ad367e169928a9b3b13148ff492d80da24b26cdc495242d248e11a892284cf08dc133458588e609321dac7430b0905861da816091031d144404d0d80ae4cc2685c6b72959338e2a192ee98f7020c9044c7380ae47ba5d8c235090220943d487a30d2a16e43904b8f8da2044c4fb90c70ed22032580c49529892bfe25087b7055a43e257ec69b0db92bae35194ee95cf451c8de833295c7428412780c5223d2b7e23d81a10fe60f22569c2a923d52b1e27386b5296925ee351897a957703eca414ab583724272555c6bb0d3a1b6a508c83f1421294e23c824c9463) (ReplayFast.packedGroup 6 0x55ae07f8336aad3240c36c5567a5921b62ab2c1b9091a41c2a19c38f084a50caab1c4712629558624f86d125fe09940e48e84aabf1a74566555d894220d2aadc7650a051e6e3d1879aaab31ea43f78824aaaf210c8c254df88d6090291cc6a324713b560d08ed49c131ac4704492785ca249a6f0c0351bc1375e11a8dd6839710ac0e54eb1831e3ac26ffc3171bfd053e01f814e871b1ce41c647db88d6537a1ccc3990fb54e5622f802f0f3a114c19c40c380de030a456c06f11592ec635b8bb0a5ef01e497b531980864e524ced319133906fe03281bea65706dc995521580f248521a3c70f068d55462349550aaab2d8c3228cdaa54f193c953555388da090aaa8c88f04854d260c69348aa9f045ca7f554d891228c2752c1171d49552e00d801102113d5698586dc9e871afca5d4f3b92621b7276fcedf1dca05347aa4e338b0e38ca730ce6109d13cd68418f351e763d0aaa4c68f0d0a17e2aa3c46d0481551623d8824aa870e4c8ec554182c606b2a9cc26f2a7154fe35b8824aa7b032c2304e7188b60e3c738553b802a0e440ca93169c3311e470c52f58b6e4bd23f6c3930fd937f611b8dfcaa1f11a41215083aa1e420c289908aaa7309cc19a4f3b8a223ceaa87c5190a3e41eaa0bc69b0d32358a682c69b0d323412605d50f18160dfca0b4c0b98162b3a9a4c5bb269154de8a384e7109a1d141e5527388f649ca6b6c46908ce2f225bed53716fa19146b655378c9618f45bf55358d3a1a6c34c8bfa9cc3015c730553398c618f4633525988ee4962a98c69b0d322a12a97c47b29a62092a2bc4310342515aa92c26f2a4954b635f885b04ad54ae145805881f303e401652f587224bd2a7cc7430aa94d261c89348a9631afca588256a82f2b441b9950e8fdb1fb48ec4d81a9f219143278d80a63b4c7456045e58bca505aa94ce1b09464ab41324e5588ee3952a93cd6719962bac5fb4d59809a3562a92c2710605548e4248aeaa83f11dca0f55218e82139a719c7411c65541662995051831547e0ce80589dbf052c0a48edea617225c12c50718d7e52c412c50659c2a20ea828c38f26153cb665b8b0f29822f8a790d0651e420b341728f2c9e433c8416c9050a0cb41947a182cb20e1398623b805100aa39826cacd95172a18f45c8551d83763f02a8dc45b08a20f32a7ed4fd1ae935fe325864f1afd54660e986610c61302e1bc8c0aa1d7442c9294e7da1d639f42304eaf88623aba1a2c34506823fd2a75d4eb1645545e3699324aa2b2d1c3258c6299e30a14678498781fa261aa89c6bf0912544636e889704b5543e6088c2106ea2b5aa85c2d31b79541e6b886491abd54162088c48aa072e0c3258d70a9ff123c70154fd8c7a35c2a59c6bf091252caa7ccb950c862e126cac6450c963652307c6bb0c1d53d63228d749c63006c71854f38e361c4440654ef8d623692a74c01d002206caa70c71b0e121fda957c4a3255d04e611b813904d151be685946f28e9518e19c805328914fc6357917d104124e611a893896eb066c1284b45968a2dd2944d3f128c524e635b8fca87c712341f148a3806e24e21fcc08f1146466a09cc3f908c1026609c809898cb04e49444b4598ca2d129f4c023072a4fa2a44c6b10bed4afe2518235090243ac95f41978202065c12443f987f2522296cc01325b1531e1098264a973004c008813aa6df4dbc8e954b5809202ca09cc023003a04e23eac9890faa1a52957c23721d64abaa56c6cd292952260b29488a93710c414580a5060552263eb839aa7731abc2fa41cb83964ee205ec4290179041e23e810684ab06e412a54798d9e4882a01d40328f2207a1f1c89b11860e2c20783e2a533151c94c54858026008c0d8546b88e64c424c0c47f13014f3e9e78d38a8c71f4c70b54578cce1b82a28c47f08c143de1c290f6a887059c34a54238d5a508c2c4543f8f4a1eac70a5255894608dc8759255104550c6011801d027943de87b8d76a847136c2d450f7a88e43da9efc49727bd49563d29254874f11ac0bc83a71b9d50864059222a8371f642dd839aa7fb4db440f53f7907a50f29ebcd7727ae35729f9c2a9093243e23edc5bd0fb523561c5840d11a94fc638d802b07354f9e20c888f1b9d4f8e137827106090a1e1438105066d43ce24a90f2a7c312549efc47109654f5e2068d389d1f12f474753d5837608228b6c5170ebe45b29e7cd7708322e5a9e4c1191ba54f063519470a227127488953038922109c25743a98fba0ea293dc49b24f54a4615489f906b6116c9814e8f80de4a446de4ad3a78227e2460c257036e527456988271d1d095624688c121620f8412a829f022a0d5a9e0c45b15a537de6fb8890a7771d7415253b9872a2b4a967c5b70b6a0e6a8fcc34d259d428e08989f72146384a4ddd4cb03a247e44dd53a986661d0c9d443f587ea0d5a9d9c39508c14eb639e829aa753012414d43a984ee0ea29ccc73d066d4e5e23586a1030a09029c7c485095537ee2468dfa917f212412043a7912222fc1d3538380360c629c0c493095d4dbe00a801d01654db619c833526d3013c9a853678a6218c293bc04f009a0f123f3c47b24ee12c23f1c7e70de61f8a70bc7b51c2d4d6600881ac9d0311ec7408824a68f462498b533d808e0c0a99cc35d06b201ec8eb533780360044086528b88f61fcc3578824a433)) (q (ReplayFast.packedGroup 6 0x131426186012a320d4c53b883f1e3640648138ff9006e46c2a8ccda115521c443848783058a42cc0a2815701a65464ae2c83f14ed546626484c50c6206dc3008da115525464ad9801909861b7478d8e5d2032409c497893100c600dc04591b1216223e442e8ff914ee467c6ed909d09ee3f9c4f483f929a957066d08aa9098a00ac01084c92b823eeaadccda10b4e2aa4262802b00421324adc81531f764bfc366862f2b8318c440581e4ab3b3684ace8aa8ab73169cad1c0ad0b4555a624b910f9086443aa91c7b9216704cc97f50878d3a421a52fd54d216628ba4cdc9a3133620fca894a5da302297c2448a5c94bf46045188a5eaa331a5c4e6823513115386ab4939682fb130c0be9018a9131a7434c89d0a5a7434c12694e0a59b143433995b2a2f745ec25552b3aa4624c2863c47f1045218636684c50992076443049ada18e26b293cc23724f1295652a8a1f15d6270a934c6cd29e5457626284c90c7656e46ca49eb8d7a1afc4f550878db2240c3ed44b1884212c24e6c69d0d3627327ddc9b10c8a2a8a79cc98728723ce2486d397121a175207ec0fd1c313ea62e68f969f3f1ad407e82509eaf03ec8714f398f5e51d254dc4c3099252224ebc6cd0c7126f6015802107e649a24d6c7110e3620344d5c4a32989265e23d83c892db130c26487f312d71abc2fe49699ffa3c2428c90009037144c78847e3898e130c3d680ff2205154e36795188973130c26481838d5e17da0b8c2350d6e26220b6d5c10d5e05b40b892d30b9e29ec0bec4c5204e568c288903a82ef2bac0bac9030dbd05c60158019035a3e7a0b6c02b003206b40b88f9f2b821acc354863b0d2e05f42a986df12622124575816d02ea060c0bd85cf12d2267c25c847f256505b62a9863b0dbe24c44248aeb0a1a25b44d58a3502ee05b40bc847f103e1e7425c8db311c625543f14553953605ec4d6417d950a05ec4d34171ab821acc354802b003206b434b896b13a2265c4eb89cd1036207c3ce8f9f0b9e05f40b884b989861314840850d0c7612e42a285470dbe421c79c89310ea2018c47c85650aa2154c966481b8d661c2400c802722ba11fc40d847b137a04444e1817f1f523eec1938f56ab87045412b49d3932e274c0dd89b4ab8339744c44fd7a86a44344464fd59faa3f5a44ac8950cfd56fe354959aa3b7008400c91db0011499e8cf92669c8b08d4722529d892a4a7250aca1507062652adec6c70c6156eead98a80ab731b3431853bd892a4ef28d7c493235d56cead995bb0a2a56e428687110e12130c3c0900eab77130cadc84c5201556e6ad9850f0a361314ad1901cab031cbcac055b78646049aadac353027956cead995a3205156ceada84c32b654a4624e9290ab6b131480d55b38a224032841d0830a2e148428e907cab631b3434a4f378a1e145479b55afa81e29da7f4c0431fd156b62c190faa773130c26493b89e7b146c79e55aba01a406c2898f0e9eab1afc2468f54a46348c443955a9a0561f1481455a7893e42e2722c6ab2b3504a626284c31c8a56640944e459c8a131c26486e50dd61a52722ce45098a409c2879599206556960bd8f96ab47143438887090f0151961c7847728c92906246848914ba29a45288a4121b22bac51345c78b8e21e2a0ac0dd28295686ace86dc9c8b4b4c26186e50dd639144c448919122242c2e9559f88de12ca549ca930db5567635e8a9695271af435d8a92ab371b244c455998dda3974a19c6e30dce2622969c4c32031320e2e784d89227147c394891287f31cbc1fc43eb87d64b4a386c7030e1a1eba151c3d706860a8a5d9c17f02f22ed25a5cc83176605ec5a552a380ea4a8aa0cc05f2831304e85f919f18264b02a0cc03503f20b84047501588e650627cdcf0f02963dea303c7f3286518163028fbf0c0e4092302c6050c063f122e6c5cd1f2617247cd45cd8b9a172c80a54538bee514c2fc5597a0520ba47ff55918e5e5642acac6c90b51564e64f87791b05564619182db2335563e300814525ed4aae9c392aaab17087c05c5377868623ba8c7c2d1029a01849bb50ffa44e43fc8c7532f8b9e2a7a6d5c1fd265d0af61e886010579244e4a18941128e442c8cf88650ea200dc929958b078636ac26a85af0d82154434f8912ab1b018c01981ff011d101e0248547080d4e1e02993868f0b1d843c24e8f84da3a3a763c0831d8d562e02f81f9274d4e8e02993a2ab131ca428f9252a17b42f46af522da45a472aac3c75300c225044a390bf233e219492284fb037a4e9e28f93a6ab0b4e7c2cd93aaab071d7c16382332182049aac0c323233555fe373939caafb1ca428891f0aaf711cc12455798ec21db418343f588b60fd2abbc17b1bee497a832c49920c9509e08c9512a6d306e48c0840f1ce5469601b872d09ad3fa639a91a4850700fc399828287f30c8c16e83f88fcb0eec9b446f9a65e181437c86530fca254c48d48c788ee435c75b87b88bff01cc02385fe8def0f5420f88c5118e42fc37b48c7918e23144a990bf1fd10ffe22e845907fd18a6314942691631be43f2486f8466286c43788b0a31b463492252b580620b4495a4ab7806a2adaabac06105a202328e5c75f23953fa63f286f926a93f5e7eb8fe905963c22ab9d4130f7155c63568588aadf1a3c34285f4aadb1ab42fa51a5a34a13629acc01d26b1) (q (ReplayFast.packedGroup 6 0x5352470c13b1f021efc7be4027817a04ec0108027022a05440a190fb0942273487c88e12a2625fa505c13b1fea1efc7f849a1858a14340a2813b098a542417b82fd1342282c77f8a1f205a3c3c7f78fdd2452470455b4a1f9b422aa4262915d1f762836366943a941713140158021099207940f383f30d9a18ba4d0c9a113a31b440b849a1934227444ed49a1817a268c859836f134127466d08aa9028a00ac00c84c313d2282c97f927902a21abc40b8815035a0cdc4e8817b1f51282e05e8da11552571426284c32032409c7fc8f1b1fce01bc1bd8ca693d329dc05ec84327be02f24eec6d1133d269e6f28460929b03ec199417d83723d5205ec94d155202f44ee817d0276276c34e8a3d133e1ae43668fbb0db224c442494af1329267e4219178875b18ecadd417d93d211d4357817d107a208c1d68e072b7505f64f4894d155202f4505869d141a24c4424817d133e1f6c50f871b9086462a0bec94d1552282c34e89e9017a2774506893110921abc26184c908da554c12080d302d617f44d3859d0e362a04409817c934f1a74236824102d612e431d8aeb142a15fc4d343ad88ea02f44a6813b1086208c8bc8e07075928364a695a11551282e4ee89da93d327a405e894d259a2a024f4c13b1c0e11d442188230d0245e24e8ca3514f627442ce8a850c062a3a4f0c46d24bd277638b87090d6e278435b95ad13b9278e4d889f303762a8a4f0c7af13bb210ca4549cb87ce11824ded04d05b60b7c163906a93732a7c31e8aa2935b04ec70d86d1135902f642180bd0276125c41c9269136b125c41a499b907a50a24c2c9b10c962a7a4bfc9e9136a2bac4f0494d827615b2482d2bb21bd1ba64de82648d2711bc988457f82ea1f6a1f2c47121e505b609995a682770f9409d816d0d5256fc229882282db04ecab4816d0afe18ec5548693147a571436f893110920dec26384c313962384236869d1be6090a349c3e5027651d21f2c13b2ad205b42bf863b107a20ac1f286e90d261acc55486df12622124470837b147923864e58a2715d629a21f2c0210032009c4c4823507ca044448243e5846a0f944a6897e827705b43ce88e1027620ac0178988827705b4ab489b91552571409d8e0702fa25fe4cd8a64827755a42bf816d0e2e1c2447087af24f226e455495c50042009c72e89890b0656547b3854702763c6c7c2814712fe0dec4c249b98f3a00bcadf499b86f628aa470c7170e121acc3d747e388ea4c4a38dc4c7098655c21f2c019098e130c01385890b3a04221d6c6cd0ce105b60b68e450d6e369490e43a79a1617b4a47416d91c21c5c38895230e2e1c443dc8a8b11c2408c88187170e221f8c3dc84a1155216744f589cd0afe18ec36c893108fe45a41878461071223e4424833f0a8a151c015871b2b8a05b408a835302a20ccc13b83ad1cd20c241cd840b0856266c1f29513136a0e9c4f143e593960e9c52843ad939a1c2400c829b073a0eac8f789dd13722904701416d8e2e1c443dc84a108fe45a43ce830f08c22aa4384802100320d5c0b6925d15b20f9419980d323f6282ca6a8a0c82db0c3c2bf84c50056008438d84c913f20e6c4bb83ad08620ebc4b681e50cda1b3431c882702da41228b4c30f08c21c44384802b0042006438d8339066a05441ab8ad905520a141cd47e3a04623843f185a2a207008400480ff0afe168c2a28de59bca00ba811c57f0dda3926373959b08a600bc3ce88229be7034c88148e191c2169c6f994330afd37ce47091da9bcf210c4c048e1930220ac4704a8b908650f252ac16b01a608fa50ac7170e121ebc9458a5492d71c5c38484812872523c3d7882525a645a22eec4c7098613242ee85e512d525363888709098a130c3c08a0e8d2720ac0b846038f3e379a2bfd5b3150215fc349859d098a00840138a97132a238436686d1105e2a8c09d89f31f3604647bc86031f0523864ca8a970042009c3599279131204ec6f989f28aff1a4c2ce8a150a9202c44708e4d20521f143e4902b206615fc415898891c3368455489b1098a13247dd864b0d9a18bc54f95c10d5a49e2349cda115521c5c38887090032130c01387b9094225348068693107a20fc53b943d22221ebc088902b1eba158c5454693898640342628e4d0e2e1c443dc8da10b4e42cc0a285a32b6613248198827105640c431789890d26054c0aa8f7b1eba238440b902a8d27130c80684c5203656cc38b87110e1200ac0108f0f2a12018c01b8783058a023442e919f0d2624b47f78fc1055207ba4a6cda10e2e1c443dc85a7028a168c2508aa92b661c2426284c3099256e4a848783058a45b4a0794f3105618bc7dd81f1129a402c7868e49006e00044c4885f2216489c40a9022929b368455484c9098a1c4438495090f060b14a79882b0c5e3eec0f895b309865464000894d10ba499c80b5519899213143178f190c062a8a4a6c82b0e221c243c182c52b66018c01b808d129a217c72c910b1312489c40a9046a9e71314261904b1e36406481380371299503e41e883f106e1b34ad78fbaa2db368455487110e121c5c3dc833f0b4656e4a8487830b4e42cc413882f2b8207c4a07951929e60aa421595c5098a130c78d9019204e3fe4804803722d954666d087170e221ee42d38aa90e12168cadc95090f06209c859882f2b82503c0f882c52b3a) (ReplayFast.packedGroup 6 0x2aa619280e6954703140268018953f14749cd4a9ba1722a5e226824e95271aa4365848121423caca6e921704ca031400c4a8f8ed2208c3c881b495171fa44a8487780ba21da542c07d0a092a063c8876b0e4129ee34c86da94ef128c8704a698b5e1aec3084a658d8e4b6a531c6bf26161b623aac83f20e10a8e3aa82cf0545297e0a891e094bb4144406405180a238cc2778a598e8a2092528c7930192156a00cc0192175293e00c906494930064ab04a4780323952520c0192a5d28f600c8eb8946b006473e4a2b80324fc2513c0191ab1287e00c943e83bf00640ef4a1580323ad2505c0191c2d248e00c89229407006474249f3803239ea4f5c0191cd927a600c8e1493c70064571499d803226724edc0192a19254600c895093af00645d8434780320d1a4e9c01929b5274600c911c939b0064a6949c78032447a4e1c01928c126e600c944e9363006490a4637803218da4d6c01923a9268e00c91c2934300648be4677803219da0dac01903691c8600c8720805b0064016499580be07e404449898ea6018439582e1006a26249608995011e103c99693d0932b1cac91949898ea61cac17092d0930b054c73b497f80ee4b5a458c72711624b0a4b6c053163525ae4b58f0d0a1e3c2a4b5c51d0a2e402a4b2c4d52932135a496c04b09d1237e0af820d008e237a470c04d263122e646c88a3881a4e3a10dc07505f2086a43ac76705f2460a430c061156d1c7e1a18031231d1c5e0b190e1089a4282379c01929ba536a264c4690d3a3d0c12144c58832297a11fc17b047d130e22d8451078903e600c80ed01f112e600c80f524750eb67de8f0903e63e4211ecb57190a106464841ed97662d2a094cb7d025105c600c87432a1901a600c81ed0011000e0348003236904ee00a920a825335bc6b98641170100ae0158f1105a23fc2015c2eb05a63c1a00cc9e900320dbc527401993d20dec51e812915521c5c4f986bf13d2122400c86f302761b7ca33892f022a39e200cc71713e618ec0948aa9003200ac4dc817113b6066c54d417182522aa401589b90d7e27a4379869d02e205aca5d909e82e318ec25c402b82522aa435f863b00321bcc4f484c509921b3431881b7213a42c4497817100560eb436e823d1daa52220b8c129155227a426484c50d9a18c40db909d1136230c31787f90032218438f817109851c7e0948aa913d2132426286cd0c6206dc84e90b1125e1afc37985dd8d3a1b72261c9e9138622e44e3423d82522aa400c84c3099254c470489cc825308f45408129107a177238bc9ad003117767248da0847b008400c41758266532a05ec90b11f500863348da0803302f400c80212b8a2aa2010cda10d921b9c00c883d0bb9006600c8aa92b32368200cc01913b600847dd802b8d9a05c2010c0bd14ee006401089db132a27444f984891bd62a5a00cc23d02ea006438b86de803318ec015801909724ee43f981aa8e2f1c5c0ba80bd0d3a24c442494af0e3e289c4d187db14a225b4945816b0f5a48e4534471f870a1c5e010899482eb26c40ba817b153d05d64f4898502ea427a388d30712611c26099849f22351bce05e95c48dd3119420c84aa8bbb04ecacd84591071131e24f940883cb1b3c0b640278d9220ca010c0211502009c5548da10e2200843848781098a130c5079432804f1c4401087090f021b4c01395b3259a19c4ad984c50986283c36685dc804f2a04010c0210a1a04ec262859d02a605542a395b9205a406c7bd8ed91eb9008605e85a115525714013850d028a0084263900903ca180443a8fbb2065131e0158019098620a40b884c71ff638fc4c486af102a06b4802932f1f21131e05e8a77155220a40b889b1017a571420989db14c61a74234880b1f762a4c551892f126242c4424954d24be27cc54f86af24f1079605e813b098a130c8229019204e3c6c3ab803700c60f0c47988670116023420d8a7680431684013850d03ca0f44554813b098a00ac01084c31c36127441d86cd1f76079c9be84c70dd23fec7fe8f091f7a3ffc49689650cda23ac37985c121d51ba605e89b114ee106452c44c7805600840f389e31f89079609d802b0042131c70d81e4898f168455480bd2b8a04ec70d89eb1362131c7dd86df125e42c452e89f2898f131426489d687e30b844514027804e131426187110e121e0c2a6859d0b420fc443a8aa887e302f455495c50c7610ec09d849d0dbe24c442483f10d021abc41d880b0cd90fc605e843b093a0fc438887090f0610f41c7839d027600ac01084c710761a3436681e70cda25ac20493b51429131e05e8aa9087610f438f87170e221c2426392cb10520fcc40587d502e219b471d8e511c4a36bc4b689d305b205ac84f8a02804f268401383f18276128c70d86d10dd1009e4d0802707e221d605e813b2b8a41142a287bf2075009e01383f18b422aa2013c83d134204ec262802705ee0bbc4708875058a14340a2806312fe282c3ab858f236a000c1f84a0b80c614340a2813b0986404c7f19035194e1f1418d8e07207925fe09d84c312fe3e047f1903502a2377c7b1497f8f7e3df48078fdf02a200dc39a8df11ebd238609d8f150f7e3c42013c63b058a14342a2859d0dbe24c442488f9098a04ec0138875a0421efc80e4027941604ec013835b02ae034c4708875068a40d45248a470f8a)))) (q (q (ReplayFast.packedGroup 6 0x12c05a833d00e222847c190bf0465042e81c8277053e3d94061850d0a32144428a8f19202e40c430580450afa02d40859337275e1ac423e85eb2141030e7b2872b0ebe01bc1638e571cb6447478c8035223e42fc15988ef1f060cfc0a880c5027a01e47e28c130186023a88fc0350e562174450808d06fa466a88ec72b058e4be47a1d0bf26be367c7c14929a18a411a305c75f058e05540a98f651f060c8401d823310de560c457855d202e4514671892920710af615e8f9d09f24cec45088a92062467c47291cb063a18042e082150cdd0af63af806f11be22bc47592c1057a472a225d025058e112c1809207206218d43028c9288973f1439a82c71cae396c803892b24de0f54457922d22164514304860b063a3704adb844b1e85218643091c115c5440e52f815129ba043a879d19f239543ae7ce88df1285437e10081fb1f3a2a8c7e250bb819215cc8ba50b7a91e269c2f68da0a0d71204a9f4a9784c609843408a96a0cb13ac276904d8af215bc2ec8694a0930eec9a850458bd638ca81ec51d256140d600a801103d5408e0ad83d903ea071a810c04926c53f8637685450ce13f5e25a82fb25553eee11c89c327293e063ed89031c113d9e24486e89be71264a718f66872f12642278395072e270c6f94f6789320c3c1ab82b508fe3d9c4e1823927653d9e23f8499061e4e548b18df297031b345c04f6388d2234446990b1109242740fb82409e73126422d83971d09027e035809e94d318f45344a778da229da75cc65b1d71131623284c4847f1a8411f4f37846e452a641c04119053c5628b8f3687eb11541fa4e7180c24ad25c0c1d928412b8e0308ae284eb09d45c04a658cae2992549cf151525086e2a5821a8c0f11ec3034e6185ea4a8a706c20f27452946359955885070e9414145778aee29423d3c7a71c193926298926c81870b1c0614c47a426311a722c23927d137c613a9288813f0b5c04f4d5989424c9a653c29f26552916a908e60947f115473848d588ca235251cc03b1be11bf617086fc94031b44a94471d88fe49521a3c71d068d27ee36691730f3638524dfc6cd1c2a20da4cfc37d18ed2646366894d88ea125c3f1c8431c92267a38cd3b1066d1c4e0cd81068e1732441bd8c7689a748d472292fe868b45ec36d42739ab224ba0a1c841194d050623f87ad285904461398275092e118200bca391f7628e400b879d005e09cc13a9450805311f44a640258076134c8cd40178946005a00fc3452041005e81180291fc2120c2269569002e26441388273003e09bc01284a1105a050c389834513f604443858fd728720ccc522871902811c4e7f08483089a55a400b899104e209cc1378f811eea044438983431fae50e4199870b137e291438cc0d315491c2e205870a8e2728041b789fa8053128c4c880172ad23f843f1870b081609c47fc844d0052120c38c871304e6007c137802509421ee40888143208a26041998141068629140698a3f154b1a8caa847e394020dbc25089fa8e171c4c38593e32a4a02bc3c04017802e20f43f18a72941f1f2481a4017907e005c552402993221c643858f38802f20f44c887130e3a1aa43648da11ece168453e801708b212747b186171019005e389870b132216843c086a9107a007c89980170b3e13ac01287190ab609cc13a8a0f08c23d8c23f86170f5e00a440e4991932255a41c28a72a04755a453950219eea0d0c7c0500988d625ea4e7c6c9107126ce2df9400805300a438e86ef0bca47da0a0c9bf136605044e750058426087c3194ff588d21a8c120490d8b5e243275ac4231d693d8636582649e133c247b08f59864a0c8c7ac4ff18d7e4602447c469111e49827f1c6bf1d4b1a74511c9df09552866a36802e934f2104685424b8d6e092a088c11114320dec51f411186ce0dbc5114009892e0022084c6bf1d49002678a8017004a007c139827508ea118400481110d0e00bc3ce882502121c4c4d3859d2189269e139827508ea269a7f0c713058a1c2c13782710f064672084c017003e009411a810900113f5e3d68fbb88fe54e27c8c64b2b4925ae4b595aa9ecf1c643898837106612843dc4f638e32009437194689ebf1b0c0dd8d6e8c1b40c43068fc09e871a7c2a8938c9e6711ac9f34f1b873e4644101915e9e2b08d4139827509021182788c1bb1ee13c2619283211fc13bfe4f4916a86bb201c6b9410189320c3c1ae823508fa11841ca839702e203bc080802c9daf202c36691d9141645ca75cc7f3216d3ad615491609d0b0d744ed83569cfb3cdc799410b803600440854a099412096273dc38f084a0f22702c7ad1c0939e62b3867d0ba539ce24f92169cdb3f5c4bd45998d8213cc2cc479b862e1e6a72ec1bb0c8a41c272ac49f02660982728c6450db5392654788369c8b04ac00c4e3ba172484c4f14e178d7629ea70ac80710061c82704c6451555381e31e85af0db24b242ea4171861e05c26f9c30f223605c61ab90e902e20cca6f2c6c9108a125c41b4dcb8f3a4a2a6d7c5f91dae17d2133c6cb04cd3696858909c9ae71b344194d6f891239cc12c4d59a16245fa653c6c90d5220dc547883897671aaca43490d8d4206144864bb1806a0b2c0308dcb25810cbe195832f08c12e063b187d70e412d2e053809d00592b8e16892288133026412f85ef0ab204f255bc07b2b69) (ReplayFast.packedGroup 6 0x14fc7f2874900ae09bc0018f831f3a39649cf91470b821ab406285f91fae401c17482031b563f1464a82f11fee1efc82180db18e642a40388b8517f234ac05581730302026419f92e11d1e42f405f81cb0059026658e8d0101320db4ab18d5e81b74e7c64a914700e20e7414283c1076646348fc8b8508c20f4405583550131031629f8fe5273e17041639025011240e4818851500063e0c15d80710e92015c7ce85b70bbe455c82380c50e4e3d9494280db05f64d1414d80b91f8a0e740f886f881b740e48189047200e0ba410183a3192a2e145fc8d2b01560a1458e80db199d0b1e16382bb80063e0c0448725204a40e415d860a8e4b3c64044903905d614fc7f28725061a3e740198057011240e4a7b8de920611c9604490390e4e1c94823904110261f24825460b8a4a481229fc0031f06022429f855f20823c640548ff72072182c812851900c6377c3df8f65208603140a88ab68c1702a47fb903901761dcc1a992508a7f40e44bc830c800714fc001858f8a7a3c62001c53f0a1a000c7f280a91fee022481c82df1f3a00fc02e88771bbe163c42f8f6520824514719814f208e2a2c05d458f8112157e3e290388a7f000c7f28089207214fc78c805d0f8a41048de8f651bbe157c3df85190022410c8ad90248a7f012c2af853f1ec9158691290248abf0b7c395814901820c8401287c50aba48fc820453fa37a0c32001cf9d0e92000c01c80331eca3c6429e89608a6b0bc4198c387061b1f1482040038e92015c04490391cb2000c78c830d05e201d456c876d01750c360018f190e92022481c8ff71b3e22bc436853d12f2451c4b090410aba3d940a480c115510b1e0449039057b25fc15dc76b0175000e3a48057011240e47ce8e5902960bac10981ff03e608048038fc52062000c7fb8d9f116a2194aba850d0a324194812861b1e01000e1f782ef274201fc15d925d204a0cfc3a5876d0a32000c2c79042842702d410985252049084e05a850d0296021c02b81150f8a4d9482090431d2653dc2bd833102ae36842d340b5a28e1f142bd904081133e7405a8f830112409429485351e3200cc0a593851fee02a41688fe500ae45449cf80810b823f140f9815b1ba228cc803885f05fa21f496393ac811302d47c18f9d272614ec7b2803904263fdc13d8ce3228e3c647f282bd011240c213dc2131fee4e4c7b280c1029214ec39d855d0af64104554887111521ef48218785058a0bcc13f8fe484274e4c7b2853b0e761d7c0548fe5061a451c820855d064a21bc16287850f7a410a05acf9d042601e4038807d00f63f1478c90251fee02a47f2803302b607cc02d801105a225bc818853f273e170405a900705fa4de49d68761073a410c0c3937b2451084e7ce8e5904f63f949c88ff7058e0bfc17e8f19200e02d6019821327263d940a68a2d01690b1e16390310a7e1e22225d58b200d0b1e8a8902504f63f941638f191cb24e447fb82d11f3a080401980610c761cec4b791b10a2e3f14300808f10ba42fc5718dbd248a410c19f83d1254a097412f853b0f0a451c17e85790ade08ac62342c785fe384213dcf9d01523fdc9c993710a763d9481282bd2062022478c82f900962612044c321007e0b740a6820100c637bc044904710be451413d838d200d0af6190803f24b63c6416e814d00c648f417b90071a22084e10281ff206249047ce410b86464102061c5351c9240e405dc7bf208502a6054902501763c6403b8e49208645043df9038817702a481280350216405c10990390eca0af428e9031227a4dc47e28f830186052c05d8f64857b084c81c810b202e1cd401a80610152409451c8f65018609de9b88f828427042c80b80a9204a1f1410987bf20820cfc10c9042821701840549025058e042c81c82772452367c8218f830a4a4f6213bc035115e42fc8a2911f067a5604286822d9eca46f4820410b8152495c81240c3868202a481282c7018656048208213021640e2109c061058e147c47790bf223d042e054822d2049030e1a080611cb2228445490bf10ca48a4152887720861d2c286851d206242ec281939d2afe16042d140bb80860d0416391a9018206fc45040b59da2410a054c2c700de02d405d80c31e32144c28b901720624e4c7b28ed1208648a43de88af20824514054938b208d030e05d850d016a1d7c03782c70186405c02187350a1e40c43059207200e042c457914526ba5604093937f1eca410418d90470b061c34862410b854a08cc9aa833f1f063f140389129157d030e05a873b0176143403782c712f24e4c8208f6504fe228485f92292332410a05dc0b50ebe01bc163827701863c6430585490176405c4bc939320820cdc7b28f5904fe2bcc45090bf06e20a9205dc0b501863c642a4860b09e20b1c22582bd200e0c0410980ba818702d43af806f006a030c7b28a39029a463c3978861067e41046da9042818700d405a82c72726405c39a80c310ba228446e8877233637047c1831b0aba440a061c75f00de42fc1528233067e3e0c0a880c5027e49c403c9236816b01bc81c872b016a042c78c8a390185042e81c80b50f7e0b1c72b8e5b02160cf445088a90f8a42fc8cf88e52082367c8e691cb12f21b0480b8a05063a15842af94350b5e4f4a05ad0390ebe0b1c13b829f0a1a146428885151e32405c818860b0216)) (q (ReplayFast.packedGroup 6 0x36dc6f0904727623f9201dc20500c6000480b80371cae396c2c5858d02960b9c54f903d10be2174823910b228a467c9d883c31fca1bc41fc831d2352170c4b24031806215242ff403180ea27043b3918309324d3c2018549008e09c403a876723060e5401689c11cb24d0c7f2821b2062000480b9053025a0e5c2b084f10a1e18d46498d2904f23332000c0011e3200ec81c803124b63fda018c031000600ec81c92412062000478c8543013e17fc30286351f8a02a47f29389200e0b3c653409f807640e40008f1900bf0bfc062403b807600042c740318002030c78c4001800240e404f8fc50062409404091508063000c000903900be3f949c490071cb2015404f8fc51bb63fdc16a815f248240c4102826f0a2e042c7c18079154600647b280cd00624f748d8885d0c0242fc92283d103de097c2f8853b273d042e02f8fe5000240e472c800300aa027c7e28ddb1fee490481885172712401c16a82050566052c9f688b4813f000c0009039248240c402f8fe52712401c1028087036e08a404f90250c6a18144b18ff705e60b9c5aa409f8006000481c924100be3f949c48087036e08a48189007040a1cec02a852922a24e149b592e509da00747fb90470b820b5437b839d18e642a40d5405f800240e402f9025270a097202fc2dd0006000481c92412062145c031809f006a02a47fb805f1f8a07ec047885f10ba45148cf92bd0eae410c085827b1f05042e1a98db52b02410202fc0a91fee000c0009039248240c48b7900700be411c29d92e4813f000c000903900aa1cec29d84ea80bf1ccc01a8de107420b849df4001800600ec28680011fee017c81287510216220482385392062027c7f282e5124e257c10281fb1282401c7e2919f00fe0fbc2539158813f000c085803b0a7240c40008ff700be40943a8850d0e92083c04f93ab00fe401c2e08dab1f89042e01d850d000614e42be857b20623d94820810b1fca0b9465981f103f6084c7e2410b8af215f401d853909ba136c0008ff7010e000c02a820f013e007403f8229219e06b2000c03b0a1a000c3a982d90002042c42f885d228a467c11684db0a7214942be857b206240947b29041257a09fc7e28e0d1fc908b60858865128e0b6401d850d00062204823872727a1042e08580c48427057c02a84db0afa15e48679188821700ec2868e711eca000c00083b9076a0c32000c03b0a1a401c1768777010e000c0008f6504263fdc1848753131239c47f288652762042a109c0310076143402f902500c6377c7f2820f00f601fc7c18fc503f2084a000c03b0a1a08b402f8000845b1ddc04390071fee0c244c483311fc908467e28aa31f05000680382ed045a083c03d8f83029600041089030845b401c3df904305da00ec3bb80870616179c7c1814b000214e4818420f85d6017c81280630ea209c401d850d000639643a4809f200e1efc821820f1eca00c40a687c5011a410443289db128e4b0c823888123661f4c3e8857510620cba107d0250ea200ec286820f1f8a0844818857d1b5617049d5421180064114186420f85d6000c02a815f154600b47c1814b000240c42f5821106aa4eaa000d0250ea200ec2868003040a00042be88651102042e4a380b5a586411a04fc2ef270d02665518f6480bf149401dc00300aa4b9482387270132017c04f803b1e3202d47f2803526fe45144a1810b28b641043dd9043041e47c4812808322b5083e290851920623b1c812410b816a3f9402f800325ca411c04c803b1e3200d49bf91451286229c4aa83a10b8217ac4588521206100ee04f800300aa01d401d8fe50e924e7c178829b034202e201dc20f2062027c02f809900064b948238727045a000c972904707424dfc13e803b1eca46f4085422da28a250c4af8560841f000c02a820e813f3fdc001809f0bd64e7c062c0a91fc9027e818809f0a42145478c82bd2049027e02f840b0eee000c9728ff70ea6411c04c872700aa3964961809f14fa32544a08fc5217e057c0628f1900e6083401688ad074640941828d9f228e3e0c2ac8a850c5617c2062c40b192a021c184405f8132000c97290470e4e401c02f8fe504de4e7c06285c10bd60bec17790311e323fdc29093d10f7e25044a28947208642fc48e88651b3e39c47c18f6527b22a8c86f86050ca5017e803800300aa02a47fb805f041f17aca2d830c80bf0aec17a8f19006a0b1c0019031041e3f1402f81fb1bbe0fe4116420f84e201540af8da9041e01fc1f781eb005a1b3c1d185e1244a18ba1d1c055109a0d566eb9188858f0aec12e82f506aa3c6215dc2bb1e3202a47fb82c706ab14642b042c78132325215dc0031cc209760548ff68133000c1628099200e03147f282e5059a3c647308ff6818b1d249c34099858a000c02a82ed05c60b5c78c8fe51fee40843a4939f03420a6a044d2251fed000e15d853d0005015e25a900680070b1c81280892072000c81885150132180415d853f1fca1d247ce939f228e03142e08fd7200e0ba41018c950ca60bc448c90f31fed000e0018f83057614fc7f28057011240e412e8f9c81330aec29f8fe500ae000c7c1808920723e7404c825d8a82486c823898502a60bec1788abf200e3fdc4a58fc4827b0b14174844a81330aec29e809881b704f412e953c81330b1c8128089207240c428a87510576) (q (ReplayFast.packedGroup 6 0xfac76c8e29069e3e0a045c03105a640e2044c2c5006240e472c82eb05a60b7c1748f191fee3f94803804911da0b0202fc0312072017c78c82eb0112251c4328941217e022c8128001202e017c78c8037006240e443b8f8327b24814821877326ee3fda045c001202e017c78c8031207224fcabe90311286442cac485c1011502260009017006240e439491f10ef6409401890390ea60222045c75100c625044a3919f10ca0f0c9d3860103e219ba02fc05f011e325202fc08f006240e404590250ea2017c7fb8001202e0bc417a8fe5200e02fcabe914f21d502fe1788fe51f8a01b401890390ea2000480b87c500861ca472b8e5b2afa37644a18941221645148cf8dc1063a0cf427d85510b5e1b044b2408f806240e4047809985be3f92047c2c50116017c7fb8075006240e4000804905d204f48039031096a4d1473086050bf6173431a8d7c8117022402fc03120720b4c0009017006240e402f8f830e52367c85f894127a1017e01d9041006240e4000901701523f94024898502a60bec2d485a5200e15742c18f65007a21cc3e4910b2096250c3768dc9206100ee2af803180763c646e6803b1e3200c402f8ff6807700c47fb8001202e00ec803808b0a261474812903101523f9439e8532811700ec80380311fee023c0458fe50e7a0bf457191a72085023e0188ff7018a22d443288af221600c47fb803b200e000480b938905fa3e746d990470fca39c47b2403b80623fdc0308001202e00dc72b8e5b05aa022c7f28099007622bc45a910b10ca23c46f1808f206207c40ff81f91f3a3f140af920f27ca409482391cb239a1cc436084d524a6154434f85c5120902660009017006e00c47fb85130a3a4094818920f26e202647e2403b80623fdc16a80610002405c01b803b11ba239c8cf88671bc6023c046903103e207e40a280bf1f8a483c81291cb0c024bda01dc03b204a030c7e280812281030e01d902500623fdc0009017006e4dc404ccdd11f0500ee0458fe500623fdc16a80610002405c01b8e59125636f49228fc5067e0f4404c88f310ce378c01d808f011a40c47ce81f1028a014c0af93e5208e1cc492985c103620ec41df809f017f052c7c1409f80f2036c632409980623fdc16a924507a636f419f892b01163f948e591cd013241046da8ae32085026636080610002405c01b826d1cae396c39691a509aa16bc34f85510132233442f88571bc6184a04cc5510d823f141378001202e12ec72b8e5b0b5e133c34f88cd10ae184c6e18f9d0132014c42580bf024200647c140998b62057433f408b84ba00c600090170ece00c416282f905e60bdc78c8fe5200e00dc045850d0a2614748129031241e4dc47e28f8303f20c7c42f914526fe24a2045c08b1f3a000480b803105e63f9439a82f91e320bdc80382c504e20264812806314723d94061885f228a027a061c001202e00dc43b94190421027e000901700620bcc7f2873505f23c6404c902500c628e47b2803705ee401c1629591024e410418d85832542440c821893d1f050266000901700620be478c803705ee401c1798fe5058a026442f910b228a3704ac8812726fe1574820831b208e204c950904b0f82410a04cc001202e00c417c8f19006e0b1443b82768117000480b803105f23c6401b82f7200e0bcc7f282c503fe022c4548865063e3e0c01d9371204900ee289958c8063027c7f2803b01323c64000901700623e740a582dd1f064dc4812851300c60fc40e180c3200d027e01d80991e3239640a6814b1eca3e0c027807b1635022e17084f88077027c04c8f190002405c0188f9d0082042c7c1805d0076239c433831f01160b74289851d1fca409463790308077042c04f80991e3200c47ce87670002405c10290410f0e00ec2868545200e08ac37e82e7155e3f943a78156840b026478c810b1f06017404f80311f3a1d9c00090171cb21cb49e190310a8a48448238c831b6637bc2b185131fca3d94812804f01062c6a085c09f01323c64000901700623e740209371204a144c031808b10be442c6d990470e7231e2061c38d208d027e04c8f1900623e740ff81f3200e45bc7e2409980623e743b38e5926863f9404c8f65013e3e0c2a4878720820c9c00090170ac6010450d8871115248441419046813f1d9c2f390430a921e1c3de9040813301d42a48da6806300c43b38001202e027c78c80990a8a14bc81890250c0a018c8b7900705ce40f48b29046813302649b990308133027c78c8001202e00c43008c7b204a144c3b38787208209c472c860522de01fc803896d01860b9c1028fe51f0632cc04c409f8062180410d854907ba40c42ff8604806300c404f8f190a92398204fc001202e45bc7e2803b11c624749b9838d2062411c28e81fb0b92194a01dc001202e4dcc1c690311b6e411a018c09f1f0600ec0188f190187401c17385610ece1e1c8208001202e144c01b887710be21748a2919f2b6e4a7c7f293752085027e01d80311e32401c3b38001202e396403d85e712da410c1738fe526e21e1c81290410a26018c3ab95b7234213ea01dc03b0a5e409201dc0311e32018c28690070002405c72c82e7007601ec2f3896d20863f943ab873509f628e44758f65221645140a888e080773e0c0188f1900c614348038001202e1514818803b09ee23ac479910b10ce) (ReplayFast.packedGroup 6 0x4812193d3530ba5086627b8541216e12043558235089612ec25e89a71082100c2908ac728ea420410c80270ede1f3c406832724d5150627b883d0d9251d43ce8d0b0fba150435584bb098212fc34f856511f6242c2e8863b0ddd150685b8a9c8a77159405e85d089ef14ec4ec8da10c7613dc0f885231542195c2af45238d860fe48bb954c89ef14ec6d084f70d8a1b0c4d4865f152113de4ec853b1b4218ec118844b09761aa442084f70a4626bc33283871c8d148e35184bb098212f425f8869119621e447a88fd111a1594575879d0f86208c291847f145113de4ec853b0d46368431d8231089612ec26084bd097e397c43488cb11ea240447e856509ee1f142c8852314f114ee4f8855d0896210408989f70ed21694ab9879102261e5c38a84a3246e27dc36582370d523684a72881d21c2188c2ed85be89f7049427d452988b2114c0a145218942050a225c44b13e21b24290816d0a520dbc52645218a42166c29d898d1316128c25d84bd097e1aa4420871d02262a4c4be87b112e203943cf856911ee443475985948a77112c2a085290b3614ea290c59b089625d44f3844b0a5214842a0456183c6202ca3c455f953a26bc25d84c10d4205ec44892608a8327c44ec84a3152514fe1c784251ba914ee2908a888a6b0ec448886108a67198c37745298b36112c36484bb097a12fc35488410222299c53589e5257e128c089871d13921ec451286a30f3e159447b910d1c021652292c4810285148625d84bf1d9e1a8ca0a44fb897a12fc362913104b5112e2258da089ef12ec25f87bd0ac91376056822289ab0f5483644d3815a089a253c8450ddd112e33489af0cba18ec25d84c10896242455086c307f2245c44f954d094e044426989c90d4205ec2e944d38d860fe448b889f0902050c2418a308973299c4c194911391129e3318a9c8897197422586c50d862a42225c9110c760fe45504403893a050a1fcc4c1097a06ec30843f18d9e50ea1f5c46f238d0f763b7897e87a70f7c5d8432984ba09a2086c32902190f0e94587f31ce90f061c78996876b240c80443b1897e130443443ab88fa03ec87443a39ff640042888ffc87430e8420784131a4d0e865b8840d17050e5e354882485830b0498280d0871b062c16043878d520d54411881d089a11ec3a291df27b50d562bd952086a308d438b8694863f125c23a86b3063d0d3e22a90ee867b128487c4331a8725244386947486570d0403382a0864f1cfc3c980da801300247dd431f80121f8a18ec00912990c360048990861700244df4305801227ea179c00909a50bb60048aa285d7002476b42e780123bfa172c00916950b860048a8085bf002470a42d980122a3a0a1c00902850406004810085ab002471d42c780121bca160c009097103e600480f88033002400c42bf8012293a15ec00914910aee0048a40850700243ea427f801228aa13dc009144d09e6004893884ef002450f41df8012077a138c009142909be0048a0a84db0024491425d8012280a116c00913d1086e0048fca842700244f142118012275a107c0091b59081600489d2838700244e841b5801227320afc009138d057600489c2829b00244dc413d801226c2093c0090c6d048600489a08223002433b410b801206d206dc0090e4100b6004802c818b01ac92340c3a4ca208200bc7590e3d002600b800908e254e43ce802f0221005e00b8a72817f1d74000401786f6005a05dc479130d02d623b9050815312844e74099824a2c82047c49f28a1022e1448df4811307f40fc8f0e81071acc412405f86120124182405784de00b418a89ad269a0afa01ec80f100100ee0ad8065108d00c603280c1109d000601890390002405c01d851f1e3214448128e49017500ee02b8ff7006240e43df90430eda00ec8208791007a0d4c3dc403d806240e4041903100be14b481287510f92412c376803b0002405c01e8f19006e022472b8e5b1f0621dc0a5885f10ba46d4885919f0b1a162cac488730786157434f85af0b4e4e340698156810700c481c87bf20860c340188001007a017c31d854d00ae3fdc3b68083222e405c78c8037011208641a983510d9a3e0c41b887710be442c6db809880af000480b8089006240e439493d1007a3c640009017006240e402f8057204a14b481880a91fca09bc03080891282251c85f88651b3e4e9c7388f8321be3d9202bc03d1e32018401890390ea6000480b80370112017c72b8e5b09e224fc2a680571282251cac38913217e467c4328fc5200e367c1e1808d042e563c7c14057806240e404487530f8a41043e4904b102602d201ec08900be00c481c8001202e022c7fb80a91fca151c2989031204a00f44af8dc900ae411a01ec05f0a624094018903901163fdc3a980890002405c4a0808f1e8600f47b2408b80be00c481c808b0ea214c4812408b8112017c0009017006240e404587c50f9241048258547206243fc04cc813208d023e0009017006240e439489432216135c2e08941233e022402f85470a6240c481290ff1b864af48238f9d1f8a083446f815f22723f92045c001202e00c481c803d1eca010c29a8fe48113022c0448f18811700c41759038811300c481c8099007641040458ff700ea022482182c5006240e472c83870e860124a7c8f6505362b64476832b05d21dcc80390250756)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x171435f850912760aba284c5c5000e2a8432289af0c761afc078869d045e130425f889f11b237ec53082af125e21e42248259036e0894220c447081610a42e142af888e03c42ee85c4800f2a842e885c101e2171434e84470b2a110c35f86db12622124120816b0486112483881b7125e243c70186ff001a001c26086fb097a3974220860f0ff21ff44ab895d10fa219c0c389af14c217a453a82510816105c0a48405142626544c982af056202ac6df84d30a11174607885c50d3a111c2ca84430d7e1b6c498884904821124484892f121e1bfc26086fb097a2a8472e84410c1e1ff44ab887d12a617449cb8a9c8ba303c42e2869d0dfe12ec006800709821bd40c387e10ba1134e33384d28bd31abc22384bb108618ac75585e91d89111e223849708ea20f4259464f8d5e048440e4447888e171212bc17b04ad142e88b850b00fa259a31bc6af1042207422787a90f4608b417391d904dd18ae23a8843104117c623481c50d8628222f5c49d100a20ea2ebc5b91d05086e41c8a07089a086c34a8793104503c610c80f1154d125644381c684d3125436785f12779084605281cb013600b20cdc6cf040a09a20afc31d049903c607889d882071d8c0c9878281e3066c0af80f1049a14d44d589f1152a1af435b830d0336057c87d948f0462040c41e853514ea2a7434c8649284e29fc4c984ff0719040e87d94751c661e7468587dd01a6523c0b584bb098212fc72390190daa21e49c68907291a2a0c25d84c10d32175a078c24d097a12ec08180f100a2402a081c6cd0c7616ec31881cd0a6903c6366863b0a6a03c431886350d1e040a078c1d701e1040e11a86cd0d6e1a542dc84bb097a201c10881030afa402a081c24b03321fdc3d487451d7903c687d80f1020600b22b3c82705b1064e39c873720d5057e0cd94730d6208d431d8da3135e193c3228a7f14ae2a84a4790fb0b661b34186862b03261a5453a89f10192119420c86bf0912057c50484ff036e50ea29ac9af0c962a7227dc9990c8a27b2193d0a511fe159a179c4a305e509863408836849b2a8431e8a9c834b0934a50844f089a03d4074826083271b3c2d98193034a0c9c6f68205005a13fc1f843278d9e16cc358823504c62a6c95b820484af12ec26086990ba5084e2d986b10bd61fcc94581a71c3246f42fe419b8b8a27640cd86b7061a29d41098a9d0b6227c424486bf0d3212ec260883f0eaa095c1288a7b12620e1448489930ba614d40fa89ae8427276410985b113e1084e35b86cd0c560c3453a84810d7e13ec75489af0c6e298488987b1152a084c19346378d7e06e4ab28413070a35bc34d899302d63e7c54444fb8d6e0c3453a84890d7e18ac36687f30fd21fbc52b846509f6444c530840d141206e4a3989ae89f709bc52684fb152918ae358830d088d182e3669113093a202c240823520a20e3c9be8409077a1db41a590e51cde0842302c6cd0b66128c1028e1b04d251e431c865927b117fe3d690e88be30bb41324535a8e6524429a45eb8d6e16cc3f981a70cb217e20cdc19b15411786251880b2255165626084bf04621afc9904567897a12fc35e85908a8316ec0ee819120ad13de366831e864f12f425f8590842723fc36f419b93b2171410983270ace523c35d84bb098205ac0cd854109ee2a0a2b3c213291e05ac0cd90fb01a6159c54e42619d62148c13882608a8308642a08a990d3e2a1a2c3c523152d161629192fe8a831a6434d8a828a6b01447234327a9220c9a291c12f025600b227bd5670ba5110626084bd0a810c9e10982190882165435d8327088f20fc53a4327907a51d425d8585291e43ec0b585871c86391c1938a9c8883084c25d84c108821614a47816b0b8a1aec54e86990ba624248d143278976130425f8699064d110627b8a748427084c4d743a7825e530a12bc4c1097e08c4990421384262762128c4c1097e1b6c223892f0886110443c421384ae06ec1288a9d13e206f40db8a6125ce1204a47821300fa0e9a25cc4bb098212fc7558ea72641111e26084bf068a111c2249320874f12ec25e900b0bd6406a12bc5c504ae276425c883d074e51ac4f843a7897209442e289d9107a12eca47883f1a1629b41d385f3201912e62e284bd09821aec308885712661b7a18ec6af06390fe6368831e84af12f426086bb0c22215c49989171116227c118852304b2112429a86970d36276412c848304ae0fe425c92e902d60824277c40b27950fe608c8a6b25d211cc0b582090816471436f405189021adc028824b00aa2204277874120d509461fc825113b1171610c8aa68b8712ac53a42518b861a6435d8601097613041288d0b0fba559c2e842518d32120435b85c1043212ec26084bf107a29ec336892f126224242e985d102d61f74128906b1c663a6c74b88788b8708644f785b1a46e43eca4782ed25fd0fe610c84c1097e08c429186c303760fe448b8857113e096422488cd0d321a7c4ea8a71150e441c2cad0f7131d159e25d84c1097e159a10cc1110431159e34f80bd8ace02f42e9458f86aa0a5c40e44fb891e13ea2c6c6a9094d086610c8a748a6b130425e85348af727f43c04579a5fe4f645004569908252322b2c1c3005a13942fb45638bca207210cc21909ee167c544455f8fe643922a0c1c51bf645dc30844f7870a264a225c6310ede) (ReplayFast.packedGroup 6 0x4e5c6b848c1a84e110460148b98d3a1a645f948b18a22409a456c11719e918ce319862f03ae456a431d2ff0897074c367844b2405187e30f8862811f0c3c04748a38d3a1a6c5fe489f9ace03745fb48978c4648da448cb23272e2b3240dc4e10a99147e448851f0a22206a28fd01d0a3e3c32448d00b201e1464785488b84724aa2443c04b00aa088a442c96900960e8a3e9c7d301e600b2135c26b15962af40bc8b0a91072c64581836915d12206189833890ef1b4c2d44091861e0242439cb1916422b6c5818125296521b6401886d07363adc16f48718d7a50d2437c43707423ffa436c7030e0e1c141cd919490cf1afca8843d38eba1cd41e948639c364f644b348618e8e0c1a42fc83b28a21db48d6485b8da6169a42bc16b07420822418c9f313391e5e3cb80cd0ab50e8641883a11a8d214e5b4864b1a29213e62981098d7e1b7449790b10211212e70988388213042467e4831874220c2423c6d3243920c65bb84191a3d20762f387fa900b1a6c58f480196322b6c5608f6716191ff633990328fc71f8c59147fb871e10223e9c7d300591f8e3258ac08fc326b40684329893e0ca23eac4e32ad91f4e4d692b889fb13f406d47c98d0a03423e1c0230b765002077c30f21c61e4c8a480ee8f2710c4142809b29491e1e23288a2839b075c0e647859b1e192c5c6477b872a51423bbc69b1acd1dce34c869b1b1103be077802c8ec72d1c3748c3c8ebf115c90989ac8e9f198475f41cd839a00b23a4c661005a0b94a4b472da80a18ca392d40524411c8635f885b02111c7e5ca87db1a6d1c5e261944107951c5614290e3066e204c7434701aad2194a37fc8430ca51bf6a2386528363007400881b08df70adc4f5415f82be0d5a37ccd9504a1132606e84c88def11a42328bde8deb212449890a51b211bce47f94348de305fc10446d595fe1ae63d587a501b51a865a28fbc8cff1ecca1a46779276119445c4663a4c61f5c9914653964a0e146ba4197832e0af230dc46b0485185635386e50d29183e025822a8c0b19a42d2419788fa065a223c6bf088d170ea3e86948b2b16542e145f3a14a225c71145e99faa47bc39e91fc8bbb106469b45d19ab606e4633403b86f632aa001c003007500c60018030801f000c00745c58006211a2e1c0030e01165600188528a6b000c4254527a2fe35a2285d0190a131bb480644fb8d7a3642260c9771cd2108c16144bf9d4643640f544bd8d7a2e2a25dc4db0ce2552225cce6514b912562098e36888f1af462f444189920524a8943e3a49a1f6a1eec2a92522045446043b1894608dc23a89dd10862e3c8fc927513ed0d7624f8e7304ca072412e43278922109c9e542af8d8a0aba170c47f02850abe3d9812522fe44bca1a425787c64602128c66d2065059618793f313f21ec408a943482bf05940af421990864afa0afc07f03d5051e3b48e13118e0e3c99840f1827e3e1201ec30f1c0900369598afc800f1dbc2854003800e29d400184a3088e03c42e2869d097a12fc54a832706de0dec3d89123149a28ec08a911a80170b7c3024003800627c2003c00313e2001c2e286d11602057c0039237088e36e442182172065001e22380f10b8a1a7411784c1097e001c00585e9063a1ae4990400b800e171400686bd001626a2006c843000e111c07885c50d3a08bc10c84c1097a12fc99084b91d8a3aec29386728017111c2e286bd0dbe24c44848a8d0b8a095c0784007855e1abc00185c5063a0c3436884fa800703c42e2869d088e00342ca8e4f000e002c00680f10b8a1a7422385950d5e0c3422186bf0db624c4424824102d611248388601097612f47238e4b0c3e000c01e825114e90036003800b0b661abc31d800d0d9a071ca73814710421fa41708d7306ba086a170c2d905c218ba0a3c6cd028d071e36685b30d5e207441187ef028f1134229830b29ca20e2006c1c70c76001c366800b0b8a1afc22380f10d3a1b741b79513125e29341bd81152162128451d909d223606dc4139220801703c41d8800d001611a40e3400d876212240e3400b8762071c2e286bf088e03c434e800b10b64272005c3b1028e071c31d85c50d7e03c434e822f0976130425e84bf036e002c006840b055e0894114816b0482223443c8e4707ba392a006c5c50d7e111c75280f080170ec40a381c7000e18042e286bf088e03c434e822f098212fc000800b09562344469887910921104120400b8dfe003400586fb03fa0f6424a87fa888300041d881c7000e18042e286bf088e03c434e803d1445071e4218a74828f001c2e286bf088e03c434e8219097612f42ca86db1c0641c44988849048609047278e471c96186c30f85270c2a19cc3008e5b007a390425e8e4b001a002c0f890051b62051c22081c707be489471e4441897a392c37f86fb110a220c4ad8863100228cc1e883df058a4a4c71e403d80161bec1ec9023110e00f21d8c5c50d7e111c078869d045e11041d88f3a855f14d42e2424d8e8a139a003c5c5000e0abc1264441888e397a157c0070b8a1afc22380f10d3a08bc26084bf154219144d78509055e05ac0d0824114ae223442490b110f2234c6fd844914c2096412d8441036e04542e18a750956105c5098ad3149a45fc54a45c38d5e111c25d88430c5617cc75545098d5e03c4234846b14ea295c3f9862a855f)) (q (ReplayFast.packedGroup 6 0x2bac662492388f606d44104207924620fc67e8923107e359c1038939855e35aa103c20718a5165634e869b17a11346234909f03ea28ba267c4d1099e1652491c923128a3422491c94512961afc34d86dd125e42c449c894d156a122412c81b71276236449189531016127424486e906f632849be8381084631aa4a9c37b1945248e4a2893912961afc34d86dd129a24bc8588ab50d9a33bc889880b093a11fc24486bf0d361b7449d88d90dd20e046728923190125365b4893912961a6ca8981251719252e1038c33128b0dbc49c494386220c4c2ad494196f2460469e487f90fe003a49cc93919f924fe413924905bd24e66b382070d3623c449c86dc927b2e846e78c36927324bc8588c5322fe35aa491c423050a4584158892291e31af435f8c4c8767121c1b183b290db192c602481f95d6373c65743b38956104c66042078766081c27ec36f1a1d0ece1d9820706de34221d9c207107e13f219dc9f71006201c08984a3046e11fc478871d0d72207c1af86af0f324e9475b83b3067513f634d86bd0dba24c442485b109fa24e45eb8aeb195913f634d86bd0dba24bc886886d1276236449888490b62081c9f7893909fa0e8449e84691b9e4e3c66f493d979a1e1c5e544fd8d361af436e893110921b4c27e8bd724c2345249cc36f040d24ae234938e89fb13f432c85a2925324c4424952691e303dc07588f090db1b3c889927b0f6224a2103c5b11ace081c67e47b388f61fc440f420797061ecc41e918513ee044c161880724a2071c6b59503107a044c3d8869b0d7a1b64497893112664434424888910e204544b381b703ba461425186cf046e2fdca938d4708fe081c43647b38f6635aa103d5031ae205ec104820708161054043945f19211ece34d86bd0dba1ecc497910d1d6650d23c1c20504c9161e02381568a83057487141a38d9e15040d180f501d2148c102826283471b3c2a081a30b0e081429187829253045443846f38f661bca0d1c47903460922493c92700c622ea493c0630f931f241b8837d19491f261bc836d19591e0e85c84570f922a6a14ed3350f05013e14e8053009e092a482c02f120a4e5204ccadb01322c0a168cfef05a23c3a491c84f0f7124668a38ae70669245ea3a86b7122d21b641b886d1071045e08b8d0f023230ca48bc0c30d7112be2388e1d095d244e3258d88909f0c4c7454063909e4f7c031435f9c260d7a485c6cd104e18e2080d1af056a0402483c8170f4a5002482c79d1b890b3e7f782cf1ffd240e39b939892031a0c340863091ff0e4c35c4881a4a2220238cc7ad0e32439247dc6cd222523de5ab8bb90afe3212466c2851163130c87148ad8096011c2fb488191021ee244bc07300ee50ea441c2850e2d021627f808490e74894a028404909f210c03142d3a0520b4c7f741f983f23bc22dcc6910b71211e7d4902f0b9e40323e9c2392275186619c8743066516e6a0d8460823716e4a0d8eb701b5045e08d811718c1154e34e864929c1137e41f8b1880c7018c41e84de87b322c481d409f87b2027a031c06309bf260442d42738d9e074c19440638c32137c0318b18820b09cc85240638aa6018c082875b8d5e3ae2082c0631356154c3ad90e50fe2158443b93490cc23afc09f81048eb7018c4d584df108e54d4427409f9a8234f42668d3a80c71b4c2a980630fe6439427e86590b55018e36984df0aa61804a81885b0aba1eb487287f1013e04fc3e985611ef60004339850d0a8e14b429c85451dca3de47bb8f7d00c61d6c01b92308fa71f4c4568c4c8fa7046408d8c2e8dc311dc86e44df89be18662a988cd10b517d636687a50f5627cc16f917289bf137c42383852abe17d431d8873112e27da2fac4df0c76211c1c2955f0aa621cc11b86cd09464bfc91b8e9d242638d4a1892d90c3226b40668695102e434226fc5f50da6216c2a989ab09be40cc37081a1265216a2370c13f0aa617d49a4885b070a53ac44184310dc202c40ce822903ae1f4a26fc9ab269243943f88561027e21dc75f81058fa60a3c08284df014e547a2fac85b108e0e14aaf85530f5a439494587e310e6027e36694d1013e4bfa27ec5b30fe64a2c35786cd0f4a1eac2fa85f905be4fec31785d709f923d6814900d1bba406a479c4e70e8a29122b0c8270ac123b6a7680b12809027e251823708ee48dc90988ed013d23c6102923691df1d9431a48ed87664772466d0e50fe21fac47148018d322ffa3d3c6b3057515863d382de8aa723b458c88ed10ee233432c88ef08ca154c2b088f1126224ec42488d9213e1e1c0b58b1110022b6c29b840b145d23c647688472abe429447845538aa615822c9c6bd0aa2164a2b0c8ed108e2b322a9c8cd0b6608dc36786af0d2a153c23f88f110ee196442392ff0ac204542a984f1224523c64768b20919b211c4768b2111de2b34466955f214923be58688ed90ee23c44768385108e23cc477869d08d64294498884929be090c0b59329113d23ce1c28d6a91e323b41c28d6b11de1a7485289311092231a477c847070a2fda476c3851a4d171e34e822f0d7a25ec06e85512472110c2e3918691d724c4424939718c5238e13783048ac34bfc36785b3046e1a540668561094648dc71a81dd1b5e4edc04848e1890a3cca46fc5c510d523364988849272e2c8a220c69d0881232e34c8c04918f) (q (ReplayFast.packedGroup 6 0x12242338494928324bc858894106f627321c4c207019e079425082eb061e11fc2fa89c1074238fc230838918ba1afc4c6869d17de2f945ed848912bd26364c5892f126209544248be51b9e346a175c9b918ba26344c5892f126224ec858884911b20bac84e84d106f62f0a175c80b19862fbc23689e11b9e09046b18d2102d61fcc9458963071e11ec1e682eb052a52024e7c69d2ac9262e35f898b0db5264e4c686dc93172ff40fe8d6683cb079434bc0cf17110796103869703ca216a34bc0cf18ba033c34b898b091a264a4e6cc23230232e24e4cba31b9e30e24e3cbfd1b9e34ca4d7c83f17051bc620786f0819f1b4c06785a6931f335c5e48cc10d7a2bf4418c469106105b63ce94d51ad5033e06786cf02da081a418c93b090a104c705430d926225b2067c0cf061a2d1a3c2c70d26190c3642d820709421b34067830d0f0a20f4a5688370f6a1edc18588308f0b033c3c2830d170622361bd8b628f0b1a6c06786bf0dba24ec46c830d040e17d44dc94390f0a2ccc5988787165d1e161d095011705196635781210cb236bc910430d840e128436686bf0d36263c41e9185295a4444185830d063a1ec434189a9111a2124858910d12621b6431d87850aa216442788631036e09642468b76931f1afc34d89af0dba24c44c78849135126be1038843061526a65b18aeb167120c613c8830819f033c42d442d885a4e02200c11910e10fd6154949d080206dcae183f493430de461544af8932471a067c207095e033c41e86cd094252b441b87b50f6e09e2193c37b183d033e19380cf095e50e44bac37b18550c9e19380cf18a521762e2885c929f04b41d5c1310059033e35f8afd019e1afc49790b123020eac1bd8cc1125e24ec46c82070bea122437486bf2162460468f493582620aac1ad43ab864e033c35f892f216246046a340cf9342081c25780cf125e42c484e81b7093208d424083ab071e118440588fb06961fea1d5c207095e24bc06786bf091242c412d8115075624ec46c86e90f970dec65a40cf895e0c9c35f80cf15f918be35b94750e1a248a067c931126a253c369892f019e50e46b5855111f2443435f869b0c021b3440588fb0f6218bc43885910ce6048c2868ccb0f3e51643e587290ea20ddc97d40cf8da6081c497910d09021adc24c86bf046a1a6c2d98d6b0aa21b3440588fb2b621ec43da87970ab618bc2c880cf0cb213c423083f529b1257e23284948757126411a847d061e03ec1d591630c323a12101c37b177d07f6234820312be28bc44681fd1b49080e84f846912be080c51744af864e081c257883d061620c641f8d6b1996180c5fb430b89421b34a4a87b5061620dc40187b7061e11fc2fa86b901164ff2257c327106226a425789af12ea212446989c717420dec5cd49c798a624ac624497595fa1af44ba44af8d7e12bc57e49a99062271c4d490a715f926a6498884912ea1af44d48bac938f081c24c8831064e1afc40588fb0f6a1edc57e892f1262270c8588849071e11ec0da9527213a06dc3fd834b08c21a1c50c49c3926224ec42488d911c2549c24486e9137f0dec5de48e1927623644988849125e42c434d881f09a24272418c3270d36081c4df88310bea0e844e18afd0d7a23c461d8c4311c22e924e1c9311276212446c893d13862e743c38b9e938711a46e7938f186920c635f85f513862bf22fac47f09420c3c75185f50d0e00bc9ca879d01ee42ac412899d05221fac13745f589420c3c2fa934b215603dc148883093871afc49790b1230224ec46c83a11a8e122451786e908d22f624e0c4a1061e10dc927879d005e17d24dfc2071373126418788fb0f6e11fc6f98131001202448b18395052526be498884918562bac5d6497f8fb62fda257c6bf125e26bc8588bf7156a2fb2193c98f095d00a68568327061e00a2257c97f095d26be4978931216221248c08aeb198125fe4cd8206895f25fc5d684af214e26a2257c6cd10860c7425795150afe30f24d4c00d185525fe4bf95570d3605f45f6497f935e555c34d89a90d9a0c74575897f2aca33024d7d557135d26c6751924f0f3a1eac0178e271cca05740988e84935f1a6c4d48dcf02fa347c42184ae93531afc424893115f9268635f8afc9333373c5758c1c932f24c442489959b9e2bac65a49938d9a0c740dc891314c524fe498884915d62d8a257c6cd092e20dc4038803061a1a1c8bc893f0d720c4c257402988e603ec01494632af5264628c9028931f1adc186498d8d3a2ff234bc6970619262e42191851aa126266708dcf17a1260e33d879f0ad525fe5b1864b19b121e68f282488c5f443485882310aa21644278862f0c6a16b40db8879089209624becc3b174a1f6c5a1402b805632623dfd02d0f7e40a24bbcbcd15d6328a4bacc2515d62e92149c15d0d720ce419b8313135a0a4c06d49718d7e00324b7c1b51d0525b635e8afc92d335fc9538b84840f55a4103471183ea1c424b2c4132aed17c624685f0878711ec1e1495f8d3a3d8a310c6bb12bd187e310861e877f0efc8f444918c7a385a1f5c49107d51bf603186fc92c7126475a49618e62320a4afc6991c0d25762448a0892b70b8c78d475589121d520f6c1f103d90f6e17183da84f3120413c4957882635424aac487091230ca4a6c64b2ac9252e34e8469068924ae209892a928b) (ReplayFast.packedGroup 6 0x8dc23a89dd1b7247e44e5403380521a6c0128033011a1aec32286db126221244e1893c811b2fd462886bf11c22bf2019c029004a255c34d86450d761b6c1048843126221246dc840b03c207a421c817d058a25cc32286bb0db624cc444892f21621b4c0dd95651ba60bac1058fd3138a2f64091811f006619c40b7850d011907864ab86bb0d36191436d8475108608240f08db9126622244988849125e42c4981940312e6102c32286d30376374c175820b022a43b43da87b704fe19b40f682dd20d1078634d81e084131a6c32286bb132e1b6a0bec97d2aca2f9a043d23725fe40d409e8248805300a416a95690d3600940438653161e1914ab28ad7046e128c3689237242638c425f8e34810f05f42518237004a021c103c30f0266081c4b34087804a53d40be86d1094611dc34d82c31aea1aec36d892f12664434444829d050a11c491b83ef0816082c104808702d613044fe8275109e06d4221941e84eb128c36889fd1c36450c9988e6304ea0f32238c1b7037a259c67381150cfe34fa14ec69b0d761b6c49988890876351c0de8c91082a082c104808702d60a72221c8ff07990fbe890830282fb11dc34d802503d2110c18784a11d4605f41f7828521c637d407b879d0f56267401789f287df19146a381bd2aca0fba221c69b02fa1914277956518a50fbe608841508763ef214ed1ef13fa0a7216ac0290d360094a2383ef08fa11c435d86450db624cc4448443161e2c1c0de95650de22b5c58b84a30da20b52221c69b0d76191436d8933111203ec2218527037a559461b840f21aa092a293c645187e092c0dd885689df339c0678c3e88e30fbc592817d088703ec23e923729de40d443c417d8d3605f21f7c3ef1325109e2058db8805724c427d8afc805300a401590d9120a09de86c8009026237ca015c0290d3600940158277084e1aec32286db126224cc4448b19121208d41c78477093a1a6c07d88cf1c3213bc125816b29561f74835832f078e102c42e44278d362c9467c80fb119e38646288b7d088509de0158029071e11dc34d80251aea1aec32286db125e24c4424890904ee2b2457d823f019e2c5c56b8dfd07e648dc18881df03523b7213bc69b0c8a1aec36d893112122124497847704ee37f41f98311061a35c411f8bf682030e3c24e842302010c361c787f3084e0f3213bc69b0c8a1aec36d8933111224c44848849125e11dc24e8025061a08fc27787f325161eac3d282772636036c238945d22c24df415c91e688e31fcc1c784770816108c2388871079911c61dc847089df313c0678cf688e34a2c1e19395065d0fce14283f2884f06a40ca81df0a46259a1f9c4771bfa0c4424e838f046e3adc148828f045a077c70d881d12cd0c365e780cf174104066e381b510120ac48b0402ba15a00a634d802500560c340149439163100a60148101164a045435d86450db624bc8588dd304322b6a186c02b0d360094ab489930d76191436d893110920fcc34d86450d761b6c4988849125e42c46f981150266374c49e426b90920c346b4402b8d360094015842704d611c42d8852688e3127427744278056109c1f7840b093a43d2213c0251372255a015c0250056109c23885b112bf1a6c293487182d621761758c528a4f314c0678cfc88e333e423885b118a111c635f8afd125e42c42934443a9fe04946b44427a8721a6c10c802504d62b6c0678b0284d750e4592402b8d3600944af89b90d76191436d8931109200ac13583f39592373c583426b8c8a1b443698843063a06bc135866d1f7100ae4af86450d361aec36d892f221a24cc444802b07dd08fe11785af24be08fc0bd8442811b217404643ef8d361aec32286db126221244bf8d2680571b4424e847125fe48dc1d384ad022a06dc0ed83ef07e6109c105815d1c36021c44087b113fa21c401549b9931a264e5fa8d2529ea15fa4c6c84327c1257e4ab895f0d361aec322898b8db624c44248973975a373c61e495f8d361aec32286db1266222406782eb19ca05e40f0495792ae111c57e495792621c7e424871f180d250618a84ae91af19b47e048cf81f611f49048249074e06444d68dfc88a3116c22883c88e23303c34bc285229909468c582508ceb2bc45758ac88cb3191449486da8ba74a5c17544438ba6110c4b944958fe60f02175c64527a905f6628817d1a85081e97884be83fb04cc9798e5483c32f5c6038bad019f123c72e40258d2e033c0fe802500c60782093ccd308ce31746a886bf09121252012c1fd004a033ca1c812683fb07940678d6683c32c7c1bc8cd2804b1b4c01285a683bb11a434e86bf091207f436d83450e2241c2012c1e5019e009408dc83f1acd009610380cf03ca0bac099927b004a359c4ab81dd0236235c46781e10cea264a0f0c207019e0794175813324f600946b3895703ba046c46b88cf214a36120eec46708d22f0a08dd38f06f632e2012c207019e0794175849f02664a040f081dd24f61b3c11b86d3061e11fc88d815d004a0d5c97790e90c32209c3b690e30f4a046c2d186592a6a244c36f8389926221244e3412786f6334a012c49f02664a040f081dd24f6051418d830f2236057497782c521c610dc1d08f6b1f1203044fb8803024e1c8c144802520b10bae10380cf03ca0bac1c48c5d03ca033c35f894113161a745f78be51786)))) (q (q (ReplayFast.packedGroup 6 0x1e64404822d036a1ecc3a18e8686c300a40128bfd0d3a0d8218ec029004a1b4c421831d122619b40d78fb909062f6c0bf8bfa890705e40bd8d2e888f00a422390ad17fa00a4012848708e23822223c02917fa00a4012869d0906121c015892f126242c44248dcf088d121e6b281dd18b1120e34e849d0052009442184751b1600ac4978931216221244e48dcf1cba033c6e9843f1312045492f8d2f1a5a0c7435793c90d1a18aca458b090fd21fbc6f98f390e1a27aa238c92f2162359caa68c5c888f3484aa689c886c30d846c54443870a2c7a21cd28b0fe61e541e3832f22590fde35787f31d010fd66a884951b110fa623784b087130c540164361871200aa11fc0250052362a104c94d1b0d00a6014883f005220f40b092bf041200a40128361107a2fdc34d83e90d76191436c892f12622124484881f15d608fc8c58cc686c308240b08029004a2fdc41e869b0e3a1abc5be8d750d761b6449789311092242411f8d70841300940148161107a02369f0808c82c308241fa8c5304120fd4014883d28ea342c39f879d090208d434d80250d7e10e43d787950f2235d432281bb0db2298c49789310906123c858890f11f220d42308dd30ff20454309867d0ad6034c125816107ee0d8467e443984120fd4014883d0d360094a3a87a51a161cfc240823529ea35d40dd8a630906123c2468cfd1a8e0c3c17387b7122d0fd6014883d10b60fbe24b87e7023d0fa666486031ad108261048c53005220f434d802517ee1afc6ba864503761b648438a63126210fc424925f1a4e462c6b84209805220f4012944707d22eb434d83ef0d76191436c892f12622124484899915d608fc10443ef9852180c62f43e98052511c34d86bf07d219140dd86d914c624c421f848d109211d441e83ef17da2f24981837717710fbe41e869b15d6265492f918b19b10fa6012944719b6301c3018d90878705e46fb43b3928a2fc2198c3a1086e3ef2175c1bd037630fa16ad24d2a4d00ae35d8e50805300ac2d8802885531f2445d4029805600a434d802505521aec32286db125e42c4aa682d512e90b761bd8c1a85ab0094014802b05521a6c35d86450db624bc858954d0d361b6c49d88d9125e4434630838118320dbc619830f02ca312424283850ec63d5c56d42a985520dec66d42a9894a50e4329408788fa03ec0434207a6625572015c02b040e00a414ec37b179108268c58c26805700a41038025005638244988849127623641548ff502d611a489292610d36373c575829d05aa0e049308aeb1d9e1a6c57b899519b2263c63b81330412462a16ac977194232a423d83810fe631ac211945c85533fd40b5926115d611a434d848709560ecc4ca8cd90816125214ec84915d609ae0ee8c2a8493260c006402b99b62bac424802a847b18ec36f4207804a00a411e836f070209ac11b84a30da209241038bd7246e484c25f427588fe09d2103c2370d36191435d86db127623644988909109224bc23f84691d9e08fca87912501a60a7410390d90d2e2b8214ec69b0db624c44248ff502d624ec46c8469224a33bc251823708fe0e3c1f98eb7079a04043f98c7c849309ac11b8025005208f41b786450d7611fc369824917ae0c3c048829d055204cc2d342a98946057c4b3429d8d361b6c1c0892f221a0a7460141ed8d5e07b2124c26b0da208dc34d8025005208f432286bb0db624ec46c836f12622424424892f08fe11a4767823f1b9e543c89280d3049202441548d1d160a1abc96781330e3a43a44b38e31120d0aa634d86db070224bc8868d35053b059447b41ed8f3a204c0f6945884d71a6c0128029047a191435d86db127623641c0836f125e42c4aa6893110921b4c1358251175a11fc2348ff52a1e44940b580d3053a1c4413b85a6853b11fc6068c2d0846220a135c69b131508f6252865304d60dbc11e8d17040f128c11b820684eb0e3c75b8100847b111c11e8afd125e24ec858910d11b20e0413a8ba918022edc55a816517d109d61c0844708d207748928c5f182e0594622426b894a194c1358487090a12246338d171ab604cc6f9426b8bba1bdc255871f11a5092634d86db126221246e78ce4847b30c40ee8bd284170df466541e18da2128c74a416f9c6a00ce18880b51c6100a60198028824700943804033828a216a014c029004a078401981230b6205ba0f6c4cb0bf9048e66485b117ea09ac575403383c200cc09181ed0052082c629869b004a53d435d86db125e42c411e879f03d224c447c86d3037637ec46b8e1901a6535469f423d984237ec65b420b804a00cc0f0812303da53d4629869b034e08c472e84490d361aec6b58551264216bc6b841a7871e069c70c8e8d08460f0a0f6c02503c235d2091c1e100521a6c012812303d90826211929083db2fd46288971199107860198843231600940bec6d30df100ce01985b1005200cc0be81e118a61a6c35d86450db624cc444895f03da0e842e941ed8d361aec32286db125e42c46e9811509421adc2408933111224c447c8ccb0f3e0ddc6b594d501a6092c0b582eb081608f4154835b0ace0fd20f0c03302fa00946ba417d90b6047e2398497046a210ca3a948f21f650a46dc833124a20cb44da846107d24faa019c029004a00cc08f899302df1a6c091c6bb0cb1047e012808d8da2128c909923725fe) (ReplayFast.packedGroup 6 0x357469c86a3094218cc187847f04aa04cc368896706ae04e40db829f13ee20f446a42558716121435184a103da07c49e78633061e0824185883d0dd211c412a88d08e3f250c34a447198b611c45d546a38e3e35da32cc6591b1911c63518f3284f7089411080ad0cd50996357847083db07b413286331302210c6bb41edaad207b2132c81f0c6611fc3d680ff21d21c7a0b4c2710d061a04132826308aa04bc291827b02d1207e25281ec903b0a4c319480da87218ca401cc09111e365a1fac3f522650e5609694d6831f0e540c7944c84132d1410447ef815a199c115464f904e550c13743b187624bfa319d5690c9d0c1632d85b30f3e1b3418288e310061fa431947e78d66258c21187930f365512380ce452706079a327c7011aed18de32786370f461ea43f4826f05cd1f6641e82608faf1accaa287a70fe21edc15f46478c8e360a3eac47b05b2208c4ed91608f931acc212838f0f365514740879312c51e6e23d84a10fe21e6a327cdff0c6e193c3f787b705cd1ece36887a30f521e4c15f89f704de204c98d43198f460c622f5d3c70bd518ce97e86328baf1ecc3d187a911c60b7c3f585d68f671accaa28dff0f4e1fc43db83048f3f1fbc3ea479b8fd61e6413791610f360adc0da45678f12400222eca510d661ed43db856704de09fc09085b523b220ac04185fd08ba15d23ccc6b30ace1e6c11647938f461ea411647838f521e9a3bdc567106d013e24086b728ee013a3b1c4550e2b116c1c98e848e230884311822a8a8315442ee4421825602ac37c822083db07b46c64175861e05d2007c8c9001d07b60f68d76852311fc187833521d212847518291133a1edc3da89f30d0e0aea0fec6610b4505d672a8175093e04cc0e481cf03fa057438843e1812a00b2130c6d10946428a0f6c70107861c7c8598c6909420a4c2a0830f08fe12240f686cd061617d42dc883d0e2a1a8caa880d321d24e541998907002604b4388944883db0a4c187833f08fe1c546c981ed0aa21b141308d991aba37ec44c8849090e3fd406980e301b20f841c083331a720a1464f429389420c3c23f8df302620024210916305260adc3db833c8e3f0dbc68c4715a8723022388c0ab02ad1c061bd8cdc8a6b14d489346f9831a067401645918d6e434ca399475279a342a1f0cdfb1136230c44e8859038a1b14244840d07160e040b983e10f823a3c2c846198d5e11ac23f94df048605ac06985f9102643a2130c30f0942122423f8aa52a02034c46890e9066618649ca90b1065e096c08a8e850fae098406146599b260abc68c41ed83da364a2a0c30f27ae3a7c75187930a8107b6362830f094220f4244847f0d462a94a8080d311a2234c87493950c3242c442488f90122096c7fa811502d6519c74289f30fb207b432c46f788562b4a378c2df0bad1a5e1428431116119fe1c0836f18fd19f61e588131bf1196669c81851b2d18ae59481c51661180e147802c8bbb1b04a4f45d386de0d9c5af456b907220dc9e387691c26203430b94e48a4f11ec0a144ef8d9e1e0a1f7c84307dd13162088b7689831a8c3cf80e515d6501ca3844b18e2a2954441433b82be51420a3c4a3022627dc11b924913e60cec0a343c3972e04441e144838f82283a1e1c3c316c6120c1b38b68890f1a8ca874483971214842408b6313522ce45c6879f11261a8c072855127fd11f623f852088e311fc412928b26d9111e92c936c888711fc3d58739104910fe21e84af0875109e4098e0f0d71108618784990ef5103e79a90831cf90fd63b5922506b50f0e23f852116d20dbc5c1436192a21dc4013433196d20dbc1b58b4e863b0d9c5b1423f846a11f4048421995820de45b1420983d20cc20d3c1270052046c0128127107a023401486d317fa1a746c5864518ba06ec10481e9034e34cc8c5866d0c8a547462e41a7834e3542104c0250052049c6c5883d011a31743228bfd0d3a08248568d32841306ec213817a834f103c0bdc3c31b9d049e0bd811f034e00a40128d8b0842191435d85b1088635446b3820901f6049a104c413049605ac6b78c5c82f70c7411f811f00522ff4704893b11b224ac6b3411f823e069c01480250da6210c8c5817b04320fbc489866d03d21c042218fd282f70094421808d023e210c8c59535034e00a401286d303d205ec1048645088619b47e94209841231620bdd5351a9e2f946a68c41005605ec72e8931087e22fa18ec029034e354208fc025023e0d840d3802908421c0410c884303d2111a08fc11f0b621b440d38029004a0c741d08d8b0c8a1aec6a88d67090a252c5fe411f87ea047c01481a7004a0e842388d331ace131462e44719a9e31646988d6503721afc232895c87eb069c012802907e9111e2218fc687eb362c35d864518ba11c422383f488e3346c4e78bda888f05e45fe4443837a06ec62043f5a6d235420d3c3f50b62069a210c4431acd069e210844707ea00a401281a718ba244c6c5877303761afc11886db1cba52c449784490912243c6b185af14d24c842c58d6088430fd4223849d08424f2a223c0250052362c32286df004a00a422384711b15111e1fa811f0246191436f892f216200a462e8d8527922c7a1fac029004a111c1b08bfd1b16382449888490906427c930816b07a20fd42118381192d120e6b3847b1bfa210c4ee842113ee)) (q (ReplayFast.packedGroup 6 0xfe41f9416996ca00a4679408d806603d467e4033811a00cc07a8d2702d20f941b58c8482d30d9c65a408d82d20a3c012884301190a3e1fc816884d31b4425186ad03c2311a0f2d4bf1a4505a601980f51a4d059e47a8fdc806703d4251803302d243c40b341db800e4c0470d4167a46e4bfc09582710142128c36892130df207241c582c3298a068c23b815d051e1a5ca8f84bd0cfa3b0c0b381db1e4232420edd4fd09c20fc20d1c367199505a601984a321e203d408fc3711631021e49884908067128c07a8033034611dc0b481db215e42b42568087023d059e36884a323d6131c70d411f86d62d5a043d23709461b4490981eb02ce456481a808705864f8441e82370da6047c0f286ad0d2a078482485712ad507963698d950cda07947c88fef068640b426382d3193507961b58bb883b72e0c0d1816908ee12f441e812701fe1eb487e826882d31b44012831f02d1068e18e81a30b62069c97f812b246e1b44251823703b611ec0f2928b063241420edc1a30b62069c97f812b246e1b44251823708f61acc0f2838f0bd6076c94691f683cb1acc23d9213046e40d46238e6f1469068e0d183f90049068e01281a306520ac4a8188b902de07946b5416982d20092134c36b1921079666586bd0db624c442489e11ae1078634781e482df0d9c5e0403380661b44251823703c2018c0b741e58d5a12ec2fe41e184d21b44251823725fe48dc0f08e3507d6033471881e522aa1a4c1b887e309de20f427144ef86ce2ac2271d55f15ee2b342368b210d7a1b6c498884924be2c8a263c9fd250509a623786d1094608dc97f8269246e484c0f0943107d607aa019c6d1094608dc91b8e3500660aa225ec4a3046e044c4fb8e130ed20c4c25c403380c600ca24ac6451705122e9a08fd48843162c53443f19aea190c6af43c78c7a3012158c47b056109a60f286b525d209a412740f586de03d4672400b89ca138c00543298d9e08dc945857122a903d61b78329078e0fc421080f51a2e34245eb86bb09461b4497f9237242604ac0e486f9107e0034656838102ba11c634b8c8088432da41f9c0291a110fc64d58024878f0dbc19483c707164bfc91b82c3025609c41c0949b19010f1e19480bb06de2f5c1b783c7107e2da468b8e09126224ec42488d9213e4984495838102d634546778c81084612521e3c36f107e066c34e8b691a1e33bc41890a4874f2bac5b0438b89360e3ca65842503a226ec1d3842082d3439407f87ad21fa0e2c3f8847b255e1b44251819b0ac210ec0b48e1a871703fc38c416981fe1eb423d8df9051e050444083110ed605a2102c6bb0979078e35d84fa8337128c93d88fb0bc2202c0f187fb0846179a0b4c19b040a18e42dd852281eb434ca4180f501d205a2197c6670b510ca61b7830d870a2c0a179c63d1a290bb61c28b0c857333643248cce856320f495742898d3a232a13ac36315ed08b62d9865b03a60fc4476920282df05bc91b4209809a161a0fdc6ad0ac907b600a801103dd051e7cb8f8d03f63bc209cc0131485024e31981391bce18cc04994390272260441e847f01fe1eb487481ed066e051c94590fd07e60c320a3c6330272439407f87ad066e1d1c0a083110626024c36884a308fe43a40f681f1028e04844fe822d050e13bc3af923703b610dc1618309015e19c4104886e845b18cc09c847f01fe1eb4874838a8413191c6cc4147a99e1fdc44087cf1c35024e319847f027203fc3d690e9012643f41c5409383da07c49e78093087a04e42ce95930acd024e0f681f1279e18cc09c847f0f5a1acc07f90e5050e050419b845706260a240498437028e048410490030d9a27f43e29000828f03fc87494cf0fee22043e781471075024e319813901fe1eb419b828902820c44189845708b60a1c23f90e521d21acc116827502420ac496e840905f6024c0ab42758fee17ac0a3c68b0b12167427641398c6611fc09c82b9046e051c18784c70266127c0478e6502e20d5c75180f702ba1db4155807f0d720ca422386812a89051e15c8633131a09d40a3813884eb20f413a81ed0c6650e409c82ed061a1fcc13a81ed03e20bb421d82b9094618cca1c883d061a04e4197839105e60a3c2c2430d83e244242fa847109161962179c27503da07c415c82ed08761b442518633027211fc38b83c71d0e1f4c744921302b90bb615c86d1094608dc09c863308fe0e3c6fe83f31d6e0c4417683cd10261fc419b822d01ee217c0ef87fa85db18cc09c82b907e60bb419b80f705e50bb6319847f02720ae41f98dfd06220c343688237246e53442f5890703b616fa13ac13904ea051e3198147057109d631981ed03e204e415c827509461b44142847f25fe48dc909867f21fa269419a82ed02ba250c1e6881514ed19fe97f812b0da20a143d287ab1026205c2ad8a77188e148c37882df01461ae4abc8e1a8cb3200c6bb45f599f62f546898ced111d11c66a28ced0cb109d611b849b04e90ae615c94470c650ae609c8471057207b40f88633061e11fc25085f51d2207a45a2867f1c4a10ec70e8e650da919fe0f486a08cb32fac4478d5488e304e4319827705710cbe23f87f325160f1c3ce802f065d0e2e33f8cfb06d6323a15dc6870d1a1dec50342b98cb231a212ac6b720d60aec1de880905724b7209cc633288e35dc351880d103a) (q (ReplayFast.packedGroup 6 0x6400b87e7058a11ec41e866d1b2a48dc1ce802b0c0204dc0ed8133093e08dc19f81b707ce40d40f584bf22b21184136901b1f2e05641a6834907da1b7c70d902d1fde3d7449787f90eae01bc1528039121e27fc4578e8f10fa062406a80d715e9006691b839d00561b4c00b87e70da211ec0678601093e08dc81a8e3125fe04dc12e8019147a28d40f083f3069a19b46ca89fd0f7d06d63f887eb036a09bc9874017802e1b4423d80cf0c0208dc1ce802b25fe108421d843f062e0d343eb87a9057d108691b8137026a11ec24f8237097e09b4216903503d654ec210442d8d660e3c3cd8e80884328f49a3435985164cf4261425f88b60e4c1378358802f48dc1ce802b25fe04cc99f839d00564bfc09b826d04be11bc0678601093e1b4c25690ad22b24dbc0f5801703c31ab43f981e121c1005e0678601215a40d41ce802b026e04d4237849f046e1b4c3368d951e1e28d425f834d06920fb48168fef1eba005c28685a887e7127c11b91b9036a0f220afc2ad0efa0c22091c45b02bd033e1ce802b2166033c091400b8b6608dc35695b10aae002a1f5c3531db639aa067c3f9019d0f96237842c87c32abc1be8b4882e304cc24f8237061e11dc38480ff1cca05c21b4c30f08ee53ea18cc08103b50b9e18a92b8819f033c1ce90b30055033e329839d0056175c012402baad200ac4d780ce82532cfc6fd8b72819f00cc06c80e300560dbc0678b330d3a2cfc0828b7a819f26bc6d18b4706de1804369812904fa2dea015c2e701c6180406c80330da6191418c81a70abe26048728101107a1f7401580cf0d3a1a6445c8381176900ae169802b1262212448483e106d22e649308c1487c32e849258c4e86330c64196c83d13020f8218cd0a9024d0b9e01982e701c6036418c848f0ba628c4858892f065a462c41e8e0907170dbc0b7432d8da60e2c2e981a70d66191424e847b0c0219b41968e4d20a20f9441e88230f261e8c380883487cb033c1b788b8871718040f4832d231620f42e980cf0d3a0dbc5fb432d8c021b4c6ca866d1f8206ec2e94319806603d406c42e788f6038c06c8033046a1adc07a8319107a342ca3a87f10fd60e2c24e9051065a1e5412582e7077a1f521c5c6010da620f48c5866d1b2a07a47e081bb07150f86014811a8717071441f8b72868741c40e28b7306530dec5ae43198066036407a80e301b218046d18d950ba6123ca5b8a3082c320fc62940e381b200cc07183190652256463384a5068615740b082af17150d0e37e94391bce0cc60d38b868653036418c836719b50c7e2ce8d808633038c4ac8318863b02841f0431981c613dc01242d38d3a1a645d340e381b200cc071883d107e314c169893902350b4e4c081a28383049c5bf40e381c604361b780d881c703640e0803301c604345fb869d051f04146b5427da96e45fa128d0a518c10706019816901b104360e0810d01762aec0938b94838305a40e0836f06ce3322109ce03024a35aa0e0c479294e00947cf836f0426540c0e0892f0dbd0706012848f0d7e42c48bf825916f606dc0dc860b1a7d05a61b78c52821b2aec05d802481eb0dbc1b38c2081c7249c329400f88d21a7424486bf15fa24bc498893b2a2642c442488d9070242746fd8487095601940e0841f0182038c00740d980763392046c8df143500ee01d89590119031e37c822a811b00ec019808d04a230cc0638d170c8618f46808d151daa181c68480f519dd031e0198251186600ec06394a70d7e02340f88cfd091204342ca86db29661d5449888491a2e07145258d0917ae3fd424380d9129600e40018381118a107a086c1690f5a03fc87e83811901031e329808d007633f40868b031a12110434d8bd70eaa07140638cee81eb1a6c07a410d811a2c0c2208bd7215205a2063c425071e11ec11a8199049641441e29277018e0432128c033186600ec3ad86bf011a14fc1288d0504fa18ec49394a719fa34546778d0917ae12243248afd08d234047aa8931015a06dc4248fe31fea102c8f1427d80761d6c29f8251294e1afc682808d0db624c44248cfd19de34245eb848906f6252c7fa8487195a10440b580d308e10946128875b124e3454324859d1a01094629f94a70eb611ec04686df126224ec42488d919fa33bc5eb828906f65404656840b082226042588c8082d30dec656403b8076339207ec5af0376192c34c86bf04621b64531892f12621124858890f10d210846e940f5838a3d5201dc03b092e210cacf403b806603d40468251007603fc3d690fd017633f41988169186500ee01d80fd19fa09f4619403b80760a3a13ec27d03ba0ac2147c8530dbe24bc498893b2162212446c828f1866427413e84d105630dec5dd428f96ca329467b89e1179d00ee23d8f9f10a61b7c49790b119fa30cc244909d036e09f45188ff112a6182c01d427d86f62d620b4c1dd17ad03d615480f5107a260441f816884a3049c5b44101850a0b1418d855d0abe1eb4336902b1fba1cbc13e88a512921e843c6878f0f4e0404816876b03d2209c306901a81eb00cc15480f51b46157c0b4812716ce2cf455984c9165903d636986fd01ea018c128866d0da639342d387ad21ca40ac3f887eb24b21ef43e2902d205220b43b08a4681eb19145b4408d907e33f2019c0f500660234672922b19f90236046803316d2) (ReplayFast.packedGroup 6 0x1b8414840db907a0e74a3d802a815f1a745fb408997c6033c65b403f8d761b7200cc03f073a00ac23d8019107a02241c780af09420aec8dc89af0c5e069a057c49307d1022601f8019004a20f48c58d95002e0e7401580890c5e51bc1034089834e0d345a386bf0db224bc49890b11092022403dcdfb16ed006623d803f004a0e7401586d3024e02bc00c8499071e01ec11a8da329ba523c25791b91b2a19b40be8191062a00b415a82551fde204c3d781930e8640a47438fdd08460b3406d8b4880f702bc01f8019071e0e740158499024e11ec03d928b0fe61e7401784af23720c5421c87af08461e143a18389079a065401682b5233a2d3c06ac37b169101ee01f82a50d76049c1a6839d0056126401280171b2a05f436d892f126242c4424807b01aa108c1ee40d5824e036c06a838116bd036e1bd80d1824e2e0a00cc017007e02bc06882a50032036a068c03f002e368c06840db824e0d3415286bb168e1b6c49790b1025237ec19440d1804a365409382a5168e1dcc1a18489091a2dca057d0ad1086005c01f802503d2049c1ce802b0da6462c1f28d950cda3f4c80a86df1262212403d808901aa07141bb8b5c8113009419883a7166d01ee5a08b2915d62cea01fc03f107a0e7401586d300f611ec8c584b70d661e8c49185d70f6e19b43e0902c80f720f48c581ba807f01ec044803f231625a2044c03f00f61b4c8c587fc80f7167403d403f80f6005c1ce802b007e022424c838f08f64a2c3f98a510bae1f9c3d187930c9e1fb406d82b70ff604ec14c83cd027a0d6a044c03f073a00ac03d84a108f61fcc52885d70c9e005c0f492f5073a00ac369859d0112360405740bb862a04b42ac80ed01a102be33887890f7d02261ca893501f200b427281a9014654aa01fc07b007e16744b4406da526460c3b88634807f1b4c03d8017073a00ac0de866d1c9a01b423d80b30f3202243f3803e81130e3c24c847b237212bc15b834b13d60afc344896e807f10b423d80b30f320e3c24c83d101760cfc1ce87fb1fde04ec14c91891fba3e5c1e6803f102640ac39780891e1e16749a2408980c20b2c71782a080db01ec36981bd0cda051400b839d005607a47e080fd058a02cc0a494f1203601b40448fff05ea0bbc17b8f0f1fba40a401a872b0a3246ec1404089a9e20b141ce8089015e028c43a82f109da059a044d4f120360ab478780890b3a1e044c88b8482931b4c1ce802b058a19b400b81e91f82051419f8fef0292057c7878097060202bc05182fb0a0a40a42768fdd2036542c806872b008638ba0afc15f018a2b8c00088272059057e1ce88af116a45144328a331f2e0ee41de8fdd205e1ccc01a828082930e7401586d308f612843368e4d04be118418a91b9002e07a47e08fef00d60b1419f8fff06b20f5415088b31192052404b802d02a60d6c0da882703d505261ea8f0f01120ca420e40fd80f606f4369866d002e210c059843b1ffe5414369866d03d23f0407e929318f2406cacb90290b3a2d4428c85111e1e403403a885081fb3ffc1678fef07aa322c6438b4d01fa3222059c7030e0a1e0a03dc14923160e7401581491b4601ec2eb86ff263a555435d8645297a2ce203dc14925161e8c3ce847b14a21fcc1ce802b0942005c017807b0f2641443f6864f062a036c15b87fb219a0d6a03dc1bd05a2005c0f4807b1f8252dc127407b8da606f433885471fc202cc0a481bd0da619c426d839d00560b4423d8a510fe64a2c32786ff00f61e7401787a3002e0aac0af86df125e42c40fc42ab8d5a0ab406d87ed0ae220a4141415f8d7605243568017073a00ac1ad8307022a0ee42fe85ad0d1245cc36f87f9125e42c4487861302be0e1417540b3837a1b4c338839d00560b4423d814914a21fcc94586ff00f6005c0f492f50f3a00bc3d184a1079e151c7f080b282bf374c56d40b38612057c15580db005a0c54732407b8fe64a2c1ce802b0942005c21d83f70e2a097c08a807b18f202cca5c829923f60f8436f892f2162374c60c42d18e3605220dec39d0bae00aa0a4c39d005605240ddc5d71b29052600b839d00561b4c0a4933f0bae1f9c336865303d23f041688aad05d606ec0de832685a30b440e281bd070a2cfa168c399070a06ec5b9424f8ca60f9c0fc82eb037626820fcc219025105260a484790d6a093c00b839d00561b4cab485d70cda0fb4216858324e505261ce802b0942005c369840f08f655a42eb843b0cda194c1c78e4d0dbe302c230892f126242c442481f902920454a5c928722ce374c1688219169d07e60fc838106ee2bc20a4cf7b1f3605249008f5c881f005c1ce802b0da647442eb842d0cda0fb632981e91f82302c0e281bb169a0e0c55643e795b606ec556439986fa307a1c4c1a9052a546a1a6c69d0d362cd21a4c8bf12610c5e79a840f21063c5479e42a5824e00940e0826d86f62d82134c55b288507e656e8ae51586278455741eb873209ba059c0b3296a454a0f0c1f503f106261c492ee82b3127c11b845b0cc6097a06acb2b16a62bac5a440cf88da1a7412040198c0212541bd9554802f005c0678601073a00ac24f8237022627dc3db92ff069a11ec25c4017802e0e7401592ff0266216a00bc6d3019e18041ce802b002e1f9c00c92ff026e03543f9923722b209a206ac39d00561b4c067860125fe))))) (q (q (q (ReplayFast.packedGroup 6 0x51fc01881011996294c35f86dd125e42c406b8be31bf62fd206bc931109224bc85886bf0b820e7400b81f108da090c12080e101ae057c0b3c25b04b201940ad818710f6171452d81c514dd05261ce80170062052400a415f891a351a0a4c43103421fcc9458adf079e4414228845507260e44146826f1d0a0e541d54101873a005c3ad803081fb1afc36e4015873a005c00a803128ae21da063c69d1791006600c897480d305246604031873a005ca538019018e30ac03486bf018e0e7400b813d17921a7429f85d70202332c6698afd0062544a07dd0a519ad01a60638bc90d7e1a7436d893b11b224c4424847b073a005c07d84692966427c517811502d6102c018838f03aa39ec98f929b0fd601a2018c46912762364517840b1262212484f869d2a1e00e4060892f216242740ad816b036e01942208231018e0cfc1ce801703e21b4c07e8149144232f45778cbf070200c42e2853518ee21ac0558a1b044e154433585390a5a177440788111b7636fc27a84ce829337ec66d40fd818e0e7400b85d71982110457b846912762364517840b1262212484f816b125e42c484e81b70da6104463b80ab03fa089a07dc15f018f0dec00c80c706f603ec1ce801728fe2fda07dc37b073a005ca3f869d0d7e03f436d94fd001a03ea07ec931109224bc858839d002e51fc07e95271aea1f2409440fd92622124575839d002e51fc07dc5d71acd00561ce8017002a11ec07d80fd0342462c94587f329f20f2ca8d83cd043e11542fd919700961d0473b8ed50c9e1c3451f40fd80320e7400b86d301fa529c0a48adb15ee1afc9928acd001a059a0a4c0fd073a005c00a847b01f60064aaf8adb0d7e1b6c4978931216221240a48b25159a2bdc57581678bae2c7a0a4cdfb162103f61ce8017294e0e7400b801508f603ec0b386bf0512052407e94bd180506261e38c0682fb1afca5e413d827a336a0b3c01918560dd460c40fb871e109407d415f8202332a07ec0fd297e12345f64159a97e363a0a4ccc1091a03f466b413d8c7a3362080c39d28fe005a07dc07f243102be00c80ae818f0e7400b80afa8fe314a00ac39d002e005421780c7163203ec1ce8017002a10bc21280af0eb6031c6a3848d294e22e408040c781f61afc1ce8017015e529c00a840b091204f431d814915ee119c255895d11a606dc424822302d6031a0a4c39d002e02bc3ad94a705120e7400b94a7118203ea09ec4890d7e252c09e8ac506e62b0a09ec6bf0912252c1ce80170eb637ac400834508ce0dfc63b413b996e17cc662410181fa35aa07dc39d002e03ec00a40af873a005c00a8425085e102c00c865308f6529c057863b020204ec0d0928b0fe61abc11185fb0bf234343a085b7079a07bc22a8ec90e2904ee31e83c729fa17c46ab40af873a005ca53842f0ca61aec212840b027604f4796848d038a02bc838413d8d7612244a58bed0d7607146b6895c827710bc60541378db624bc096d0b1025337ec6a3410195b62684629407b86fe01ea07ec11910cd03ee2178019181501e60e2895c802b03ec00c839d002e1284114822b031a06740cc847b00fe01e400a86cd03ae17a40c483fd06a645ca03cc0190da601e42eb85a680f307bcaa580791dbe2ba203fc38f03aa036c37c401583de005403f848a80d309bc25080690df60d6a07dc39d002e006407d847b0da603f408085a90da615148fd8e7f0166169a080c4a10442040409486cd03ae45cc2f487b724b904a625081ed002a4c5c99a8c7904bd040625082210e220ff40f68e6304be4c5a07ec39d002e529c31d80fd0dbd03ee1ce8017071e075423d80db0df20f043f5838f073a005c0ea80db0df24a6c98f849900d212bc4f582b710124b7206dc23b128100568fd91ef00fe07bc92e80152699031e84f8acc803342cc1ce8017003238b4368849f298e1b4c97f81350df211ec09480c7016216a2063c47b026a38b424f83eb243228f412f80490fe20f2a00cc39d002e031c21880190e16036c1bb8af6818f0e7400b80fb25fe04d409b80c681f70e7400b94a701f503f607e893081f70e7400b92ff026e04d437c86d1093e3b0c23d80fb02020f141e583930fe209bc0ac8e1a82030e7400b86d1093e3b0c23d812902020a2c15e4129871e436a080c39d002e11ec97f8137026a1be4368849f1d8618ec1f581010fe21b7c8fe893123de03f642480fd18ed040624f823708a20f2451a829504bd03f65dc94cd15d103ee23d92ff026e04d437c86d1093e3b0c0cd85d70eb6198407d810f0c3e54dc02c80fd052a0fac3c4825f07e6201c3db877481fb10c4116866101f654dca9540fba69209ca07cc6751625036e1ba837f199501ee1b98af68033127c1ce90f1002f00ac00c80db01f2005c07e89ae802f00641ce802b01f209dc00c839d005603e41878141004a036c102801701f608fc744824a802f040406d8017069a1b7449790b100f62d1a080c02501b62e5207ed1d1092611dc18789b081f30e74015801901b603e49fb89ae81f3216c00c8063073a00ac07c90d900321b4c07e855f1b2a393207cc01913020064ab486d3002e0e7406d86fd00c607a485480fd0abe36540808fc1087618ac5568fff0d3a2e34a5b9505284e04a206dc0db01f20cb400c40db81b603e207ec55f0cd903e600c839d0056049c18780ed8f5a) (ReplayFast.packedGroup 6 0x564003817680cb033c0ad80f50aba1704032869d02ce17042ae80650d3a003c06c827d17b9019635f81f129661d5436d8065126221241bd80390292427ca87836f030205cc0608a17011903d600380f502b7033c09a815b0d3a06440b3c6df026324bc49d90b111b242743c383810261056e2ae85c10d7e1b6c49d88d9126221242449071036e52cc0f8837b007205243c38381213e543c0c080c1143621ac0018a210dee27d201cc065001e26fc50e909f2a1e00e40ad8187018221fa09ac37b01fb001c61540e5800e314a067c167000e04d40678c4f17e6331c4b88d62819f22e40078bf7019e224c42488fd126203f46108c4b01ca09220bec42b07b9033e067817c826b059c09a859d2a0d064e49890a51ad504d60b38d7102ce22e40078007026a064c35f86db126221249cb8d268327059c5fb4079881a01e20b3c16703261a740ca837b03323354852836f125e24ec65490b111b20e0484e878718e206dc37b8cbc83331a749cb884901f724c407d4195801e1f2a0c9cbc902ce06440c9819517fe0a2485241958322064c34c90a51805064e497893b2162236484e878706e604c60db81308323003c4df417798ba05dc6154167800e059c169815911d6094207ac0f505b9063635e86d68313033c663817da72e32ba067caeb019e358c0c28d2082df231c0078d26826b22e461b8135109224c447886d682cf003c61e4159800e2eb20a4c4890d7e11948388345036e103420b8130826b2e849cb8c4e8263005409886f7040504c61bd8bae8197034c30d407b836608e48f6403187663582003c07b10b60ec4018813100f60aa491b81590196001c01886ad09461b4411b81d1039e07249988e6302921a3c14189fd02ce136c2a692ff026a0b920b3c07b10ed0566018807b02b1057e75e911882b31b4c19740cb806201ec00786d30195052635686950ab207ea065c9f71c36128c36892371d3207240a48e35278e0e6c06541499c360af43db87b5033e048470f85a88263196c2d986cf03a618c4911876f046e45542ab812125fa55b4225857525021134041411d876a1b72065c559046e42e474e80cb1032508a03dc031023a42cc03d8cdb06ce345a08ed0b31d320474660836719dd047601881a5216600cc08e81310762068a098c031034a42cc019811d076233f208ec6bb00321a74070c9df0f0d01eea64812f0256070c0e9865b09ba16cc43140318b6201ec0188b2301c2056466c40e1980a01ee01880e1023a01ec58080af9ad62c64044d4bf199501ee08e80310d3201ec0199397109224c4044836d214a343a044c275160501ee08e80e100621a6403d8089272e212449890a506f2335a044c379001e32d203dc1d3015e4e5c42488d30f0e2c4403d808915d104760708b01023a2fda044c80b01110476018810182022b32070c031001e038408e81310d7618f424894c1126221249cb8cb482630ec4329411d823a0ec45fb411d81c200c400784a50ca61aec31e84911262212408e9397298232d208ec0e102030de45e440e180622c9424889311092003c56693971619035e0f28cae815f003c586408988565272018c0310112129485980ae811300c4859808921660dbc1bd8ca8806300c41d890b300664e5c42488d31d3226ac498849101ae1a648528d6880630ec4859803081af1e1c6758363197d031e2068bec815f0ec4044ccc706ce33da034c63d0aa21b5c497910d121e165c76689fe806300640b78bce80330dbc5eb401586de0ac2007c019073a003c00a8033007601a41b18c5280330e74018800f873a005401d801901c6005c0348a53015e02240078363073a005c303860107e2351c76a82d51bf5003e1ce801501c602bc0448643002e0064529806903e2332c5e48a37199e3b540078cd2815f0e7400b801914a601a400a803b0d3a0e2a044c39d002e006452980690c0e005401d848f0b82038c35d860103e2380c36d9071023a24bc49881c521622124057836317c60224aa980e102cd02be1ce80170032294c30380af177d01a638d8019873a005401980690032005ca538bac80d300641ce80150076005c06b94a700d21a6445c8363178d01a61ce801501c6180400c8017294e062406b803b091e380c092806906c62fc2034c39d002a038c3008019002e529c0c4803b091e380c0928bc480330e7400a8033003200ec034836301ae314a00cc39d002a00ec0718601018e006406b836329f9035e1ce8959002d00661ce8017018e1a7400a80e3155624c4424954702d61b4c30080190076123c83881b701ae0d8c10940d7885e09ea063c39d002e00540718601027a00ec247869d1c0604944ac836f198902be1ce801501c600ec247869d20e2071470181251975006600a82a9073a005c00c84251b7100661ce801501c600ec00c836700d30e74018c015006630aa00cc69d091e0064018817d162100c634e86010da60714838817d264900662478601027a553c83881c515dd00560188015003100c61ce8017015e0056018839d002e181c06b810102920e7400b8031002a294c0d086af08f61fcc94581310c760dec35f8069018e1b6a098c4a10bf617e468687410d121a442da951b079a09bc41d93310cc61ebc1a780bb124a04c451e4069925e42c403440d7873a005c0188607073a005c0188a5328fe2fdc34e839d002e)) (q (ReplayFast.packedGroup 6 0x24c408a8849019604ea01dc01900621a74028803b051e01441b7803a80a3014406c836f1a4d014600c80310d3a01441b7828e80a3006401880030d3a343c67e8489214a24bc49890b1109203d484e9397213e102c0db80bd1a2900c6ab4800700a2031c00180190d3a0dbc6298d6b25fe48dc4d58e990d7a0454095812f036e09c418c8d750b3a05440188d6700d235c2063c00702b2000c6198cfd25fe48dc4d58e99025604bc13883191a2e04f407b803105e502f60b584d28063070c056866709c21fbc40d805905fa10d2001c007017a05d40018c5509420c3c00c869d08fe0a4c0878d49091a3d5443381b700624b5205ec003000e02f424b91151a020dac64a40bd800634041b78d5e8007001c001830f0da605042d1408d891a12246a34031822a0c2c2dc946706ae48944854003aad2023400c869d00060a3c67e4003821a006404686bf0d3a000c321864906de345468b8b810dba19dc6774003811a122400c84690d7e1a7408086d30db652cc018907112620604424861b06de03040a28a4b000621ac9b080e6811b001c0468051873a00ec0288168811b006434e808d19fa314c97f89ab017a04546b581e307e2359c379818c811b001c04680c682b3014461e413d803233bc6198485081a26ac0f1894a811b1b4c2bc85a325fe04ac91b827101421eb4872808d09ca25ac28f828726e50066ab4800728720062063c36f186500665fb813d02b2031c00c8007061e050445140c78032001c35f84652a261b7408a893b11b228bc6f980c682b300640038175175904f609e815902b603641578c0282b72f84087800682b3001c5fe847f01fe1eb4874810c827b001c0288bac821f12840878ea30522253c3ce87ab0ec600bc86b413bab46055a03fc42500fd04d601281c08263116c22341278e1e0d8206bc01b01ad043e07b836881f303e41a6410388a60aea047c237011d040618d800680570e740154017873a005a071c39d01c500ee1ce803a81fb07c409340298aba00a207cc1f1034d03d62348fe281d3116c33140e584721f0a070c5390b1d037e10d883281af008c16040cf90820e1a05ec0070f5a03fc23f90e921ca3a6497f9237011a0b0c095812f04e2070c27280a102be0a1c9b9821723de3242046d3a50946533c4d58e990da21ee48a1883a80a305d4019404f88d61a640c28030807342147db85cf213100c635f83490db5001eab4804f1996013c067803128e6001c018804f007253f40289506800f00c4a3980d7009e00e4018948f21f605ac069800700a235c40468d5e800f00c401c80d7009e505c00380bd0db624c447c890921f6034ca47816b1aea35c42d785d50fba05b483540d7809e00e46b340bd8d761afc628404f81be013c09a86bf06f61a6c05e80d70dba119434d84890d7e24bc49d90b111b2427412d8a2f036e045457b8cc10816105c3908c7715a632b205ec69b009e04d41bd80bc81bf0dec01c8cd281af1a6c35f80e0817b003c57694271961013e018813509121afc1bd8039001e013ca39948f21f60e3404a8cd30d36065423280bd00a20ae41a2840b082e103463b94a3198102f6232809509121afc369813d20e20d140db840b082e08a463b866b0a8a50ba042c1d921950146a4790fb071a0254a6e80e9039a062ca3980510cc21d3c3a484ff0a9a297c08182f70109023634d84cd0c92023449886d70cf619e405e408d91f2242473c4039811a00e466540cf86fa2c6201cc37d011a00e458c408d870a0232057c37b19ad02361bd8af700735244018c0cf0d3a08bc0468039022a001c00788f101ae02bc43386dd2a5a1124246892f1262443442480310312037c6618cb70aa2164c5c088690c12332206fc08d019e02bc09880d6815f023406780af0b3a023466580d7019e1a7401c811510ce023424780df19fa0c141f880f481bf033c34e808d000e23c436e8931109205ba06bc08d01c9033e5fb808d853a00e409a81150d3a544a01cc0070072023407e88f101ae1a7436e8931109203e4a5780cf2012330a06bc10f15922f045d08bf117de037c7694089811235aa067c00f01ad023600386d30072003c07e81010d3a02340678af1195e331409d8721214a04642358ca5126254b442485a9036e4e5c1218241198e034c0b58667031e0b9c1728222819f001c47880cf297e2c62080cbf701fb00e408080fd088204161bd8af681fb001c07e8c61297e2b6a067d4bd162902366108c4d297e2b5a032cc0322fe2f5a01cc08d00ca00e40678bc1194a1a740828cc4819f023401c836719f9023604680650d7e00e40678131198624a457e41318d7e00346b340cf826200e40678305029316741f841318262023434e80650d7e1b6c49888490072549a098c039199602340328039019e03d61828d750d3a1afc36d892f216204c431b80f506ee3242098c6bf026d03d6250817c811b00e45fb406581ca00e60328135019e00e4046837b08d21a7435f86d3026224bc498893b2162212446c909d213e28bc0db80f482632bf48528cd0811b1afc007837b17862ef40988afc807300e4067837b060a336c1bd86430b3a333a032c37b06de32b201cc065019e003c04680390d3a1a6c0b38bda8073023435f86db126221242449071036e52cc2e081f10da60dec01c846502920d1484f80f5881605ac26985a2811b) (q (ReplayFast.packedGroup 6 0xcc01e80250da200ec02787ad08fe294487287e9070a00a4aaf8b2106de4294581893b1bfe09bc46c82bf0185013e01e8025007655a401486d317062fdc003869d0dfa1eb435d86dd12622124a6f861b02d6034ca11832f0ade057a012c03b2ad200a401286530d76013c0038090809f55a402788a3070a00a4ab480250ca6026449d88d90f0e24bc88686bb16220dbc0808b02809f009432986bb114600a45fb8b19023a359a01ed569005200ec02780f50dfa0e140148b23007a2242027c02917062fdc6b88007272e1bf401ec849010d00ee2d88033805200cc01d804f007a014423f87ad21ca29443f483850dfa1aec232802915b601e4588836f16060c3c13793f304c900f601e804f807600ccab480290da62e0c5fb8b1918a6001c34e86bf08fe1bf439086dd19fa24bc49890b1109237eca6f861b1a8e05ac06980d9113d00ee01980290076013c85480f4809f00cc01d803d81f20e14ab480250ca61aec232802915b62c7c03c836f15fa2c44581892f221a040201dc4812ad200a45c18b1918a6001c01d86bf0e26034c6b3869b15fa24bc498910d11f235ac20087bd28e100ceab48029007a013c019806300a3001c5a38ac108822ce2019d569007a013c0198653018e00a4028800721ca1f740478b230882318a027c0291706038c027403d806600a401e80e70dfa03d2073c02901ea439408387dd02d6188405e403daad200a458c8c531ae2039c34c803d0211013e0148bf718a635c4a7e804e806755a401286530d761dcc0148099125e24ec88688d900660dbc3c3830d01f20e145888101870a0e045908b1f02ca2ba207cc02901eb001c10c40338ee655a40128653013224bc0148d671632314c6b894fd046235ac0198dea80171b4411b85b322aa1e7c2ab855905be002c70d927f2ade1dac09040e988fe03fc3d690e521d24e94a6787b91c361f3c3fb8747066d039eab480e70052001c1be8b5e81cf00a455c8ad7000e1c4c01e806329fa2bec13e8b14804b00a401280e380c6001a06cc7ad08ba508c5288dff0d160afa06ad569023e33f2068d4271aa5032e7c080c7870a2b32061c787162102f61c28b22817700a434e8f810dea1f6a04cc6bb00521b72048cac1167252f45b1408d822e0262034c0e9069d00fe3b3840480771ac45ba4029aad200a4369883d007626042d3403b807620fc105403b8052137a019c4490a8100a6ab4883f006635d401d80291a4e175c071403b907a00cc6ba9185007600fc0b08069135e1afc6a38bf707c64602034c03b17ee20f40148981199600fc0b086bf006635d41b38cfd060a35c42a9859d1abd00fe01d80290d660e7441e80331aea4614366823713ee128c4d589af086e0e8403481c7035e540c01f8fb10ad6188c72a40698f521e8c16f403ba92200a641e8029007600cc6ba89ab02c2046c5fb8d6b055e130467e830b199500eea1c8590806701a441e9429107e00ec6938017107e01a401d8d27021e332c300883d231653f40198bf70d3a35ac35d90b302c2130436c811b125e1f24096403b80d2266c1ce8069107a00cc35d86012166058441f8d6b17ee1a7404886af0076332c260811b0c6e02346a381c50292298a048c69d1ae253f4a704069aad200cc034883f17ee00ac35d89af092a421c6934069907e01a2047c63d121901a667e87d902c235ac41e82af06ce046c4c08cca80a3005c5b886d30cda36540d78b91030a3e5a01fc17902fe2fca019c3ef292200a4a1c9491107a1642014c11b005226ba00cc019001a00cc7c08a11002b119420c8931127622f446c86e9088a005407f803e8033000c00c803316e200340b8800e80330034a48800d0c02000c18f800d07f2000c5c18601001a000c3698b390d3a2aac498893b1092236430d94df272e1e1c069816b003204cc4b380bb17222ddc3d981df09ca057c2ce8670807f1eb419b83a921c900c607f87ad08fe43a2006d56900060344048800d0912000c00b86bf004a03f40188b6d16de1a6c57e837b10ce24bc5ad8115216237cc6fd8b6a8063000c07e8b890d36003400180170122119424486bf01fa219c36e8115125e24ec85888d9213a28bc0db840b082e0e841498ad301a9006600193ee801b55a400180510b6201a405e8133093e000c01280fd00322de409a8b330d7600345af8df3011e048c4b340198006009407e803104da00c400c800301fa2e2200cc003003203e407e893f007d00c6099849f046e000c012803112cd02f607e809100062e0a048c00301fa4fba034c00300a303f45a34031861e37cc19d401981fa2ce2001d569000e00c4187814100a21afc00c8003015a1a74034808d0942043c36e8867125e24c449d81152162212447c88d928ce09643da87b7036e024405e8d271a3e03d484f8dfb081605ac7508d36817b4e5c6ab87871ae1024623f830f0cce1abc13f8121104a1e743d584271d0a132c2da86191a6a51646994069800e0a4c0184051aad2001c018817518c2314c00c869d021e0a4c0ac90a50cee312201dc293094211fc18781031046208404880c30f5637c46ac833c806300c435f801900061a7400386d30076558c2ce8051091e219c36e8115024a24bc498813b1aa642c442480d31bf6186c0718d3480a3001c001803b0b3a558c01880190d3a1b4c06c8d0f19de3424246896d10ce) (ReplayFast.packedGroup 6 0x4b602794250203357c62a81011af2013c1bd8ccf05c2128468082af1af504ae0808d79098235ea080c04f0b3e0404088804e8253185c337412586fa333a091c3851639006e282801b003a26ca090c0f5018503561d681e101a9047e34586ee823b512c003411b80660226044800307060052044c0890075043e1d188852185005e00b836500650436354800282171d64962410989ce548452c41078dce1872081c74d0ea21d4c8374101a16a2c72063c5cb018d03fe211946481f303e464840b5887602d421e40fda6e6147a07dc41b082a351a07cc41b0826323207ac14701ea07cc1008fc081eb3c3c0fb8efc81df1d141cb40ed8ef203b2013cd9d25c6009a076cc97183232641578c8081d3117c38f40e7812a02840aa81530fc20c72071c6c908ae0c3c189884b27b5038636484a681b71b1c32f858c81034dc44b392ad0102456c70d40d9a166098203cc04f253a01e46af408fa46e21046d089f70c46023a03cc04f06de01e2047d2ff0946504c36582370d52050c4208da123e6167c710866f0f2e1e442b140878ada48bc6f24079a53a021c03c88410d961a9491b831925fe128ca09823701b220e44fb8e210dde34043b4870529ca054c3c085d90a3d01e603c94131a29021e11b86cb2826534425180e080f3021c047807928262da4a6880db0b4248dc0db941301c6504c97f812b246e0b1c5eb40e388d23404677864d12c9023ea098d16810f021ca098d0e810f036c91b81b725fe045403c94130b42167c0618641010e154449b84f31a01021e03c859f018619042d09237036e4bfc08a86010b82504c365823719fe021c0478937122224542a7884910b249842cc8bd10f621aac1a885c31c35038635488410ad6368206dd41319f9021ea098253010e13cc68340d98d4a14ca06ac3ad1dfa07fc7c640d381220346001801480b30574016833706aa0162065c543009613b2063c51b2202236a049c5510d3e133429d40038006024a061c003078502ee00186508167000c32a409989424f6a048c00318e9023e36085af0c7e13cc3084089892e4452043cd032826315a034c0ab02aa4ea2032c37b00ca000c049806900ff000c23f80930a4211fc3548841104620843d294cf021649440134065996a000c049859f00ca01e600180932826210413040659856000c049806500d319946d040658006024c3548da1108219a4070823119b62f2466b8ccf19b2334c36184cd0b5e4e5c7238894807b00f4031c385041501462be93ae809f000c6c140198032003a015c00321ed001e00394930055002e365835c800f002c003403d820a2c6201dc003193d00ce0018cdc806300a400a402b800631d45934029800638aa012c36f160500660018e66802f000c68c400b9082002a003c007070a00560018b26801f000c6bb4007800e00362399444800f001c00185691aed002e87d94731a1651d439f86b7046a1b24a6793a50fee09e48c990bb004d001e2d386051b41000e006800b000e00a400784a1002e000c1878477003208dc7328015070a0e0457440198052001c0078017001a002c2508ea30032000c37e8063006200ac24880250abe1b7ca8b95330512509c6c7402b8052003c00b8003006612847518019061e03b40154033861e11dc250828521c600546fa9339068e3992018c029001e005c00186fd215203bc0158099070a2012015c029001e005c00186fd125e42c40158dfb07020e14567402b925e42c40148017000600c4015869b100a3b046a5403195aa0dfc607402b80520344588402591460262006c007001600a4007830f08ee128400682371cca3cdc00b81971d4655a40018063004a1eb405986e104de09740348e1a804b00a4007801700061bf4012892f1262212447c8bf71632359c6b5889f0b8e53546e58d70802b11dc1428aff0d7237d2006c0150016001c014800f09423a8c00b80192ad2000c37e8063001a157c62986bb005222e4a7e8136801b00a4003800f002e55a400180150016128475180190dfa0034012c6bb0052026457e869d17dd006623b842501b601fc1c7931f03aa180a00ac0070052003c005823521b2005cab4800321521bf43bb8099001b24bc858812918a5001e00a800b005200340188019000e1f2a00ac015003355a40038d26802b001c176400b8016001c086400b800e55a401480d5000600ac69340078052001c07e8033009e00f420c802500760054099803112ce06dc14e869d02f6002c05d4015807600a400380fd009e005405d857f001718ec0054015805200f401980250032001c07e804f180e005411e800a807700a400380fd006600f4012805100620dec01d40518052255437488d111a642c442487db00ca2eb2027c0250512001c01e8033005203f41ce804f01d20a743ed884906f603ea027c0250512001c01e841908ca07c401490a7009e54542bf8bac809f00a424481dd10da0d1201ec0250052001cab48bf70d3a1f6c4248192804b00cc0148024807700a41358bc88067001cab48033007a013c37e803a809f00a4065403d80522fdc58c8f810dfa0222019c033070a00a400380fd21520414019403b870a0412019d5691632082c0148007215203f2003d5690052001c0018b83111a00a4006956900062e0c23f80ff0bfe4fba012d4910019001e0148025000e2d8c1be8ac0804b)))) (q (q (ReplayFast.packedGroup 6 0x3be73983531082044a02fc0a5060e017ca4d8c731d860332076c49f0d965314a1589fd0f02398c075c841013103a6074849f05c1015606680550c1d03a61c1899e801f046c00740e58ae6156a06cc8b7124102be94780a2811f1c0c2834079818a0f7c3ff40138b42004a032c841130100be004859f0b4201e4047802f175a30ac62e84c118c100be0048111005e02bc6b5402f80f203a436286c900f221042cf80090d521bbc31d80eb06f632b42508099005e1fe40328cb50186106412b80e5230a3302032c65f00c9023e42080d9011d03ae1b382af19a501e60048841176615a403c40e9822200246658bf70b3e35ac2608d6681cb0dec5b18bc9196a336c0bc8f5e81c7173442340d5847608e417240d3a33a31aa066c0cd203a40a4034900e819b033404080972015033680d80732019032e7bd8f7900d23dda01dc03b043e368205ac6c723ea14c476540b38d4a514a048c685023d00ee04884290006005401d837f001d02460688091007602240954091812210d2051c50d0165027e28684d6809f147402740978a36013a049c517009d020628a804e80ff144c02740738a22013a034c50f009d019e033810a80b314bc04040538e76032a017c52701a5008eac28336803712cc249813e8027451ca9b91050bbe1fd427588ad21910026001810d0b42002400992df0d8e515400185a10012004c28387030e1e4b7c03b8155272a167c086847f0dda4e7432f86571042250c3fb91cf21c602e2009c47f0006167c2d08009009e043400d863b0dda1b8c41188210f3a1eac3ee80130156197c332802f0046014c3bc8c9d0b5e326a029c7791936325c0498c98805f025405080690fee03a42de89ac8047000c2d0800908fe006c376810d1042004c10f866501564dcc029801b08fe043400186ed0012004c0559373042a199410f88230f561e942cf85a1004604bc41087eb2076403c7e184a909060b644d18405013e0002009c47f021a000c00d86ed10421b8c00481550b42167ca2580130bda4d64017401388fe0434001801b0dda2084004859f0dc6004c2ed80e90146055441187a5012e1684011804f0746000c00d80130dda462c097814d0741004e23f810d0006167c004815500361b8c376882110461e9404b80130b42013c03f866f00b2033405a80730816233407640b5818602d47cc81f51f850336001859f021a11fc00d86ed10461e9437180e50012004c0a691fe816b014c051845706be120c81d40738b3e1b8c2d08155012e1bb402980e301450166001859f021a11fc00d86ed10461e9437185a100fe00240aa8821012e054c097804f061e37cc05190e301f2043a029c10f009d004e086847f0006006c37688230f4a2084371859f0b4200240aa939502a604bc027921704c6115c24d82150666028c9ab840721c6004c32b83a1021d004e0098e3104d100be02381390171008e02580ee802701cc8e9921f03cd00260018da100260024001859f021a11fc37686e3104620843ce87a5005e033434a85e5232646fc2df81630442035406140138012000c2cf944b021a11fc363801b0dda197c32b88231042030c3ce87a5005e0394066810701aa4f940d680f700260ccc22b8f608037368400140098006043423f813300061b24004401380a604d410440098036016400487f3016a000c2d0859f2896043423f80e9123217dc075879d0f4a204c01794110d2a156c0098023035503ae086800308fe210441140598006167c086847f0f561d1c41183350dca03a2004c10d0006168423f859f021202d400486c700b2533c1de80ff026d016602787810a060c5a004c10d0006167c00d80b501d2002434a86ef0006167c23f881306720cd407583bb274a156a004c0030b3e043407485a108fe0424027845900124e54017879d066a493c3f282fd299e1fdc4db85030f9e4f1200dc0030b42167c344868f0d22006c2f7824c8037006c00180b50b4204da00dc0590006043423f80fd0fa202d409785a10b3e489409087f7274a03d400d41218b66178c07fcf010446048207ac10d0886218200dd2250fa21a443448435087a04c49b6845701ea006c78085e3044503d6348868f24d6189c20440598006043423f80fd0fa21a4434480b50b42013c2cf87f311e60ebc1de83bb0fe20cd419b845706220c4c0a88a47242e03d43c4831700361404072805881eb10c407f80c301ea07a4313896a81fb1a2405a8003021a204c37740b58006167c086847f0dda1b8c411879d0f4a00bc06680b50d2903362bb855b019a055a05ac0030dda038c086847f10461e74017859f052e04bc2d0804f0bb61f4403f86b90776049c05a865f19e2009c07e40b58cde02d430b95791ae504bea1280028147055425a8332812f4e542a58789025e028c04b8333135a250c07285e50cdd04e60d7954101d2438a09bc96b009d04d607b914d027104ce420882081df48fc07784ea825f0bfc3c4412d809e0f6480c402b80560342095c375006504960928f6906463db2092c321064a418207dca77005903e607c80fb098a2e0a07cc0f916ad048e28f804e82030c5c02740df81ba4f0203cc84128ea269c39f8525093a1aa436487af0e1a51bc06f88330c2e4cc2027c101009e01e458e404f809e048c6af884527be0492091c12300f20406080812d199e013ca06812b17f1) (ReplayFast.packedGroup 6 0x6600c804f0126402a010c3d70001005602184d880070a7c00a877f028a16a439b873900064c2200bd1d7226a1622001c77f028a16a437680030e7a0c0c2d286a7002e01c401080e100c500863bf85a90b4a1a9c39b870512060a1c079802101f6475a00bc7030efe000c39e83030a0e1cec0654015853e1dfc0a285a90e6e045400b808b002a00b200bc115022e366c00b402d80061cdc04580c92702018a00ac84500c5000e39b8301006a0054001814b1e25000e01a802d0682000a016c737002a0bdc7f940038e721cdc00a903f005a0b14391877f0e721cdc39e83010006005489f80ff2ab6180417b80350e0644cc00e8041009a00dc01c84d911ba42fc119875d00b100e6162877f0e721cdc39e830105ee000c0168035002a556c89f80ff0e0644cc00e80411ca61c142e085cf00723f447c7821d03624d6433983b72afe00847954039805a173c2e082c50efe1ce439b873d0602000c00a913f01fe556c30082f7006a1c0c899801d0082013439d805b0072419c7d38d9d010608740d893592082108c1db83df15f2261c674405b914242fc0628059a082367481540398b8200dc3819133003a1804382872329520a041ce87df00b241043148d9d0c4a00e47b78021048d01663ae8078809b3c0c7a68f451b3a41043ae87cd00f101067298723009e3c8c7978f031e9a010c1a085c909b2237447390bf037e215403380c50182053c1408f4b20823b8477c839d217620bc312926b048e00ce352802a802b00d4016800305ee0c0439e82c5006600547828f072b6e43040264015806600d4001937106021cf43bf814b0f8e01047f38e390dda168c00a81572ab615cc2c0939c80831f1c0168033058a56dc45090bf006a000c17b82c5009a3fe43768040809b1c0c383823306561d741e888ab000100ce01a802d05ee1cf43bf82c5006601340278fdd1fde56dc45087bd217e02fc816404d805a0c0439e87390e460b147828f0f009a3c5a019c033005a0c0439e87390e460b143e38f291ea63d24026c0432b6e172445488e5009900ce016873d0efe013c3e39069006a1dfc016804f05ee052c3e3907300ba000c9b88737058a56dc191806f114242fc3de832b21362e4c89f80ff00b2022c7e98cd3037200cc2cf8ad0806b00b400193710efe00d40278f7b000601849b882f71eea1ef402d4061a6e21cdc7bf405b80061dfc89f8035005a4dc439e87370e7236740418b931f0e3dcc7c5832307a500d6016800326e20bdc180873d0e6e1ce43bf87030e460b147748ee71dda3bbc02195b7114222a485f88e5226603fc02d84d912c248a42e48ee301ea020c775402d80064dc439d8f7700c200b417b873d0e761cdc16290111fb23fac01a95810f7a228480990bf017f209c05f823280df00d4906958080c30c0439d8f0a805b1cec80c87c700c1000e001873b005a402a001c73b060200b4785800301d9018639d87372021000e3bf809300de1cec01685090efe024c037873b0e7a00b403082c501ca000c82d40e58e7600d41919581114242fc6de82b306e200547bb8151120600ca037c02d06021cec785900b0e6e1cec0169011005a1cf439d8fd90e7600b403082c5006a560445090bf1b7a2b8c19f87c717264222030c2f71fd500b6037802d00c21dfc03f80030f8e409a001c6ed000616a2037c7370efe03a401640618efe00b403f804f05ee0c0439e8737058a0394836905d2b6e018445090bf15c6423c03790951726209c19f93bb212501be3bf873706021f1c072404d81fe1362016c301005a3c32020c77f008100b63bf8069005a01bc18082f71e0d010607c85a8805b2374450804106021cf439b877f0e0a1c8c16280ff01fa010cadb828126ba13647a2839d1dc2170410e81b1035e521402680210cde19cc355802d0dc6222a07ec3011e0901be162877f0e7a0c040378069008242fc6de9229067e2e4c79280f580860c0439b877f0e460b145c98f471e960874adb88a911ca03fc26c85c10ce61bb43e38f5080830bdc180873d0e6e1ce43bf82c5020e010407e80f51e823cc47a695812392228485f8dbd24520cfc5c98f4e820f3bdc77a8ef31df201bc0219581114242fc6de9229067e2e4c77d40fd820e173c180873d0e6e1dfc78f8f3f074a0c8c07e8fe8820f173c02082f706021cf439182c501fe136446e88e7217e21540a78f1d00de36f4914833f17263c9207fc77f01fb157407c85a481074dc417b80fd0192000c04185aa81fb1bb46ce8098811703240454025802e009458c40ed86021cec39b877f01d903e639c873701ee000a072c0e51e7e01a47a240f790824c2207ad06300fe3c9a077c6ed019903b6789901101d301fc80f40e5809e01fc84640739ffa3fec03990008063000c01840c9889a49f2044d29926cd017e3c480cc805335ac08c8c5280333c340348f0a8017002c3348029001619a402f400b8032002c02fc08906fa00ca005c01927f2051432f80190cca002c214821f086615b46f2941d0d921da4731933108a61b9c975828321763b7ca5c8a8509da048a010c0c901c90066031801708fa00a2007c3bf0365002e005800f002f0e141b88cfc801f002c007837106fa32b2007d4250016003c0448018801f005c005c00b06fa0e14007400b893e0b84074802101de099c24f94c503b6002c36580ed00bd)) (q (ReplayFast.packedGroup 6 0x440098004802f026400ac02f002d000603c8001015a13c4480400b80e604b400a800a802f009400acdb9002a10a405f8086802b124c8874011805e1692007cf71054e1742005c00b2485002600e801109da13a4383856f23ed001602c805c800701f402d8034800301fc03c80010026017403380028003000400280b1014a01e427584e9011e00fa001c0050136000410780b1014a01e4004800328b60144011807900120014052809b000202c4107800328b613b4381850700a24e7c092806315ed000e04185b30b4a15bc055400180020014001807f00f200240078021002a02c404d802b002601744d58013005a038c0128813002e0fd2016c0bd1ae100ae03c800901621692010c0b1014a01fc03c8009086608940e6862701961692007c07f00f20084341805d00ce0294010801500f200242dd80b1244a003c01e4021841a02c403f80790e590056058807900fe16cc0c1820d0e49003e0038eaf0365000e0008005016201e40664001800a000c05887810eca402c00280b100061e043b2803901121d8403c802d041a0be418082ff00620b1400780011f2a3fb47fe83d70b96355a007d06d20ee41747da908f212613e486082a2800b0014025807900ee027402f4005809600ec03c81f1000a029c023800f002a3ebc7d68fb1252a025c7d940158c02159c7fd80c71ffd003e03c803b000a011c11280a700620124025860103e2003c949862d252a00540158021006626f427c88a7123a40a42e580ba80670e7c06382e32322229c4648fef01660002010c02b201e40344ad80211fd500ae7cc8f97012e3e4a00ac0151f423e9404b8fa2802b3f647ef80c71fb9003e0248fdb008e3e5403c8009009600cc0538045008e00c4007887520161cd41258fed20363d6c16485cb09f22ed457288a901ba239400a400f8076029c03c8054800b01e400480b70a621524002901d0096402c0f8860100f200ec025820d001e076400480b720361ca406380a3123e251c6e48fab23061d2c174804e801f41d483b9079018e3eba002c04b00f2002405b85490a6200cc01d81f1044a01049d88043001e00147fe400f80f2002405b8531005618d401d822501aa01b41fd8057000e003a021c04320fa1cc484b40438e521c9c83f40058c023fb4021907d21163f3c84b806b07aa172405180af12360014885809e80871d4c16b804f1f9a0134474404180f2002405b85490a6200ec30081f10082010c827905d20be41540688fc8808701e400480b70a6200ec0298ffd00f202d4025853103e20104021405380f2002405b85310a924072021c6350c02209c171872b0206013c83d908f00a6010c1ed87bb2122204c846405389aa3f32020c0790a6218d4405806c806701fc03c8009006616cc44b88ad0306010405b404b80fe01e4004804b112e4cca025c08500f200240678fdb009601e400480cf00763ff2025c05300f20024067901d00f20024025803b01a60b8c03c8009019e083429e9333006201d47df935b1fd9034e29e8eac809f013c05140d191d2036405140cf809601dc29580b68197004c11d90e6805b00b401c88ee81670f5c20f403f941a16cc10680b2805700fc01540c981d600aa062c0ef005502d605a802a816702cc015406580ca00aa017c02f0055008e011802a81834a740154027804e00aa05fc0db005502e6292802a815b50dc0154087810e00aa04cc099005502ae30a802a815314a401540a1880600aa04ac5210055024e067802a812315a4015408b815200aa044ca6500550216ac2802a8107502c01540819b4200aa03fc6c7005501f6371802a80f7199401540798cbe00aa038c65d005501be334802a80d321040154067908a00aa030c59b00550176377802a80b71bb4015401f8dce00aa00cc6a90055004e353802a801300ac2cf80ab007602b4050800900263ff402d8ffe802700ac004859f015602b4009805f12f2338cad44013805600242cf80ad0156004c02f897919c6407c3e2901c802700ac0aa80a1015a02ac01d808100be24b44bc8ce3228e13ac3528fdf1e120cdc3a2801305b631b481b4009a52a00ac2cf80ad014202ac04a802b130a055472492250a0e0fd40048019003e3c2419b80d280b702040348ffb25da4002004c0090e190166364802a809f44dc8b8404da36e45c2020c20d011100fe2dd95bc806300fc0268031262a113c6ea403fa30a0764363865f0dd600fc027804110e614dca1d95bd008e14fc347800700f5013e01f91850dd6197c0ec8229010a088c2128789000e2e04a74804f0cbe088c36395bd02021a3c443807a807f2e0432f859f03b20164111884d007d01668c286eb0cbe1b1c0ec80410a7e054c05088730a6e56f434785bb00f6035c18e403f83b200fc32f859f0452088c0808425009e53a403e811d02ae0914201404fa2b623ea01fc7890856000c01f404d885200c201fc039007e1e02020c42b007500e63c480030f1500d601b8789000612843c58035106500de2bd80030f1100d63b093f4805b1e2400187808033141c38192df00ee01242aa829b017221049a4865f0122039a001c7390e6e000c07b80d080071cdc39c877f028a16a498480030efe05142d4873b0e061bb400c82f90a0e3fbc7f680691fd5006637680191fde3c1c0278fea80331bb441e922500323c3c285807f2035) (q (ReplayFast.packedGroup 4 0x254050800903d2024478880c2801b00346b58481012a13f2005c00b094202e2008c79d00250016ab4801f0032006c000883d000a01c4008401b800220f44c080208027006ca0380df002500860318012803f00bc329401b92f6004a00bc1190025000600b801d000255a46294001805e004c00e801f002e008408c86c500362fdc03480811f0a04fc04a808b0002118c3d88e6d1acd006e01780130042046400b801a80430074ab48d6a8037019c23a801b1f09007e00e8013005e005c00680290902025403480f0802f004c0608069002e018a00ec385002755a40178b19005e12940098481012a0092009c02f003a004c590401d805e01a400b810480270074009847f0129004e0178013163e2b6c1578b02803b00bc0098b1f159a130457b4013805e004c03281048003016425080a90192018400080371b3a0072009d56900250076062812c802f006438e40158032431a003c02f000d004e0178b18801700bc0464009805e04fa000c56f003e01f4000904d02521a52001c02f00490006000806f00050006037807900b6009c000806f00f6024c0914001842a016c000806f010100060178015000200440098017003a01ec10f807d001646ac7318021266601d41ff80088017000401c821f25be00bc00540218422072ca3e80ca803b) (ReplayFast.packedGroup 2 0xab48001003a35aa000c003000a11ac010801d00010016002801d17ed000e003847b012a000a003c01d1a4d0006000883d130200540088d66800b16c40068007168e0014300800b09020254050800903d2003a006c00d000a005c00386010902)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35718 : (runProg 6 (evenMask 217) (s35718,get4 s35718 0) p35718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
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
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h80 h88 h103 h104 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s35718 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3025 u63 63),(R (R Z7438 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z580,Z4270,Z580,Z580⟩,⟨Z1408,(R Z5166 u103 103),Z1408,Z1408⟩,⟨Z2189,Z6146,Z2189,Z2189⟩⟩,⟨⟨(R u65 Z129 65),Z3422,Z7740,(R u65 Z129 65)⟩,⟨Z907,(R (R Z4580 u60 60) u124 124),Z907,Z907⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5337 u60 60) u124 124),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 Z2313 109),Z6438,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z290,Z3682,Z290,Z290⟩,⟨Z1035,Z4820,Z1035,Z1035⟩,⟨Z1811,(R (R Z5548 u60 60) u124 124),Z1811,Z1811⟩,⟨(R u49 Z2505 49),Z6770,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z476,Z3996,Z476,Z476⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5007,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u104 Z1965 104),(R (R Z5776 u60 60) u124 124),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7078 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 (R Z3207 u125 125) 126),(R (R Z7457 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z612 u80 80),Z4321,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1440,Z5211,Z1440,Z1440⟩,⟨Z2224,Z6222,Z2224,Z2224⟩⟩,⟨⟨Z178,Z3488,Z178,Z178⟩,⟨Z957,(R (R Z4683 u60 60) u124 124),Z957,Z957⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5418,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2336 45),Z6554,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z316,Z3732,Z316,Z316⟩,⟨(R u24 Z1107 24),(R (R (R Z4880 u60 60) u103 103) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1838,Z5599,Z1838,Z1838⟩,⟨(R u113 Z2521 113),Z6799,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z501,Z4068,Z501,Z501⟩,⟨Z1322,Z5062,Z1322,Z1322⟩,⟨(R u104 Z2074 104),Z5935,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z2759 u62 62),Z7205,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 (R u126 Z3293 126) 127),(R (R Z7481 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z694 u16 16),Z4380,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1471 29),Z5249,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2246,(R (R Z6307 u16 16) u80 80),Z2246,Z2246⟩⟩,⟨⟨(R u1 Z195 1),Z3572,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z986,(R (R Z4748 u60 60) u124 124),Z986,Z986⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5451 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2393 45),Z6642,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R Z351 u103 103),Z3793,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u24 Z1154 24),Z4928,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1859,Z5656,Z1859,Z1859⟩,⟨(R u113 Z2554 113),Z6853,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z525,Z4136,Z525,Z525⟩,⟨Z1351,Z5091,Z1351,Z1351⟩,⟨Z2136,Z6002,Z2136,Z2136⟩,⟨(R u56 (R u24 Z2849 24) 56),(R (R Z7300 u16 16) u80 80),(R u56 (R u24 Z2849 24) 56),(R u56 (R u24 Z2849 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3353,Z7534,(R u1 Z91 1)⟩,⟨(R Z771 u80 80),(R (R Z4503 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5289 u60 60) u103 103) u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2277,Z6350,Z2277,Z2277⟩⟩,⟨⟨Z264,Z3635,Z264,Z264⟩,⟨Z1003,Z4787,Z1003,Z1003⟩,⟨Z1753,Z5512,Z1753,Z1753⟩,⟨(R (R Z2461 u16 16) u40 40),Z6726,(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1200,Z4960,Z1200,Z1200⟩,⟨Z1942,(R Z5717 u103 103),Z1942,Z1942⟩,⟨(R u113 Z2602 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z556,Z4196,Z556,Z556⟩,⟨Z1381,(R (R Z5124 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2171,Z6074,Z2171,Z2171⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7406 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3043 127),(R (R Z7443 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z588 u16 16),Z4278,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1412,(R (R Z5184 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2204,Z6162,Z2204,Z2204⟩⟩,⟨⟨Z162,Z3434,Z7765,Z162⟩,⟨Z922,(R (R Z4611 u60 60) u124 124),Z922,Z922⟩,⟨(R u29 Z1556 29),Z5356,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2318 109),Z6498,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z294,Z3708,Z294,Z294⟩,⟨(R Z1040 u88 88),Z4829,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1815,(R (R Z5556 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2509 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z484,Z4012,Z484,Z484⟩,⟨Z1254,(R (R Z5026 u60 60) u124 124),Z1254,Z1254⟩,⟨Z1975,(R (R Z5799 u60 60) u124 124),Z1975,Z1975⟩,⟨(R (R Z2679 u120 120) u124 124),Z7127,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3243 127),(R (R Z7468 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z616 u80 80),Z4331,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1445,Z5216,Z1445,Z1445⟩,⟨Z2232,Z6242,Z2232,Z2232⟩⟩,⟨⟨Z183,Z3495,Z183,Z183⟩,⟨Z967,(R (R Z4700 u60 60) u124 124),Z967,Z967⟩,⟨(R u24 Z1624 24),Z5424,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6566,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z323,Z3738,Z323,Z323⟩,⟨Z1127,Z4904,Z1127,Z1127⟩,⟨Z1847,Z5611,Z1847,Z1847⟩,⟨(R u49 Z2525 49),Z6805,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z505,(R Z4091 u103 103),Z505,Z505⟩,⟨Z1329,Z5067,Z1329,Z1329⟩,⟨(R (R u104 (R Z2081 u103 103) 104) u120 120),Z5958,(R (R u104 (R Z2081 u103 103) 104) u120 120),(R (R u104 (R Z2081 u103 103) 104) u120 120)⟩,⟨(R u126 Z2777 126),Z7214,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,(R (R Z7487 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z718 u80 80),(R Z4392 u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1476 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2253,(R (R Z6314 u16 16) u80 80),Z2253,Z2253⟩⟩,⟨⟨(R u65 Z227 65),Z3585,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z991,Z4757,Z991,Z991⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5458,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6658,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u24 Z356 24),Z3813,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1186,Z4937,Z1186,Z1186⟩,⟨(R u104 Z1863 104),(R (R Z5669 u60 60) u124 124),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2558 113),Z6868,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z539,Z4147,Z539,Z539⟩,⟨Z1356,(R (R Z5099 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2150,Z6018,Z2150,Z2150⟩,⟨(R u56 (R u24 Z2858 24) 56),Z7311,(R u56 (R u24 Z2858 24) 56),(R u56 (R u24 Z2858 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3366,Z7551,(R u1 Z101 1)⟩,⟨Z776,Z4520,Z776,Z776⟩,⟨(R u29 Z1503 29),(R (R Z5304 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2286,Z6374,Z2286,Z2286⟩⟩,⟨⟨Z275,Z3642,Z275,Z275⟩,⟨(R u24 Z1007 24),(R (R Z4796 u60 60) u124 124),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1760,Z5523,Z1760,Z1760⟩,⟨Z2473,Z6735,Z2473,Z2473⟩⟩,⟨⟨Z455,Z3898,Z455,Z455⟩,⟨(R u24 Z1206 24),(R (R Z4976 u60 60) u124 124),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z1947 u40 40),(R Z5726 u103 103),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2612 113),Z6950,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z561,Z4220,Z561,Z561⟩,⟨Z1390,Z5132,Z1390,Z1390⟩,⟨Z2176,Z6090,Z2176,Z2176⟩,⟨(R u126 Z2978 126),(R (R Z7412 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u45 (R u29 Z3125 29) 45),(R (R Z7448 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z595,Z4296,Z595,Z595⟩,⟨Z1418,Z5197,Z1418,Z1418⟩,⟨Z2211,Z6182,Z2211,Z2211⟩⟩,⟨⟨Z166,Z3454,Z7779,Z166⟩,⟨Z927,(R Z4627 u103 103),Z927,Z927⟩,⟨(R u93 Z1580 93),(R (R Z5370 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2324 109),Z6526,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z298,Z3718,Z298,Z298⟩,⟨(R u93 Z1076 93),(R (R Z4846 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z5566,Z1821,Z1821⟩,⟨(R u113 Z2513 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z491,(R (R Z4038 u60 60) u124 124),Z491,Z491⟩,⟨(R u93 Z1286 93),(R (R Z5039 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1998 u40 40),(R (R (R Z5825 u60 60) u103 103) u124 124),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2708 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3257 127),(R (R Z7472 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4338 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1453,Z5229,Z1453,Z1453⟩,⟨Z2237,Z6270,Z2237,Z2237⟩⟩,⟨⟨Z187,Z3501,Z187,Z187⟩,⟨Z971,Z4736,Z971,Z971⟩,⟨(R Z1655 u80 80),(R Z5435 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2362 109),Z6582,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z332,Z3759,Z332,Z332⟩,⟨Z1140,Z4909,Z1140,Z1140⟩,⟨(R u104 Z1851 104),Z5619,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2530 49),Z6815,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z509,(R (R Z4112 u60 60) u124 124),Z509,Z509⟩,⟨Z1341,Z5074,Z1341,Z1341⟩,⟨(R u45 Z2090 45),(R (R Z5971 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2787,Z7241,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3323,Z7494,(R u65 Z68 65)⟩,⟨Z722,Z4428,Z722,Z722⟩,⟨(R u93 Z1486 93),Z5262,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2265 u60 60),(R (R Z6326 u16 16) u80 80),(R Z2265 u60 60),(R Z2265 u60 60)⟩⟩,⟨⟨Z244,Z3614,Z244,Z244⟩,⟨(R u24 Z995 24),Z4769,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1730,(R Z5473 u103 103),Z1730,Z1730⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6678,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u104 Z383 104),Z3830,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1192,Z4942,Z1192,Z1192⟩,⟨(R u45 Z1873 45),(R (R Z5677 u60 60) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2578 49),Z6880,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z544,Z4164,Z544,Z544⟩,⟨Z1360,Z5106,Z1360,Z1360⟩,⟨Z2157,Z6034,Z2157,Z2157⟩,⟨(R u113 Z2927 113),Z7378,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3378,Z7612,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4535,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1528 93),Z5320,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2293 u124 124),Z6390,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z282,Z3649,Z282,Z282⟩,⟨Z1018,Z4802,Z1018,Z1018⟩,⟨Z1765,Z5532,Z1765,Z1765⟩,⟨(R u49 Z2490 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z463,Z3979,Z463,Z463⟩,⟨(R u56 (R u24 Z1211 24) 56),(R (R Z4988 u60 60) u124 124),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u104 Z1953 104),(R (R Z5735 u60 60) u124 124),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u113 Z2616 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z565,(R (R Z4243 u60 60) u124 124),Z565,Z565⟩,⟨Z1395,(R Z5140 u103 103),Z1395,Z1395⟩,⟨Z2180,Z6106,Z2180,Z2180⟩,⟨(R u126 Z2990 126),(R (R Z7417 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z3199 126),(R (R Z7452 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z605,Z4314,Z605,Z605⟩,⟨Z1425,(R (R Z5205 u60 60) u124 124),Z1425,Z1425⟩,⟨Z2219,Z6206,Z2219,Z2219⟩⟩,⟨⟨Z174,Z3462,Z7824,Z174⟩,⟨Z932,Z4655,Z932,Z932⟩,⟨(R u93 Z1590 93),(R (R (R Z5394 u60 60) u103 103) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2330 45),Z6542,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z309,Z3725,Z309,Z309⟩,⟨Z1091,(R (R Z4856 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1828,(R (R Z5578 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2517 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z497,Z4055,Z497,Z497⟩,⟨(R u93 Z1299 93),Z5057,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2002 u40 40),(R (R Z5854 u60 60) u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2720 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 (R Z3261 u125 125) 127),(R (R Z7477 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4358 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1463 u124 124),Z5238,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2241,(R (R Z6294 u16 16) u80 80),Z2241,Z2241⟩⟩,⟨⟨Z191,Z3517,Z191,Z191⟩,⟨Z982,Z4740,Z982,Z982⟩,⟨Z1659,Z5445,Z1659,Z1659⟩,⟨Z2382,Z6598,Z2382,Z2382⟩⟩,⟨⟨Z347,Z3763,Z347,Z347⟩,⟨(R Z1145 u88 88),(R (R Z4918 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z1855 104),(R (R Z5644 u60 60) u124 124),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2550 113),Z6847,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z518,Z4128,Z518,Z518⟩,⟨Z1347,(R (R Z5085 u60 60) u124 124),Z1347,Z1347⟩,⟨(R u109 Z2121 109),Z5990,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7277,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨Z87,Z3335,Z7521,Z87⟩,⟨(R Z747 u16 16),(R (R Z4460 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1491 93),Z5279,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2270,(R (R Z6342 u16 16) u80 80),Z2270,Z2270⟩⟩,⟨⟨Z256,Z3619,Z256,Z256⟩,⟨Z999,Z4774,Z999,Z999⟩,⟨Z1737,(R (R Z5491 u60 60) u124 124),Z1737,Z1737⟩,⟨(R (R Z2457 u16 16) u40 40),Z6702,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z406,Z3854,Z406,Z406⟩,⟨(R Z1196 u88 88),Z4952,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z1906 109),Z5693,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2588 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z548,(R (R Z4179 u60 60) u124 124),Z548,Z548⟩,⟨Z1370,Z5115,Z1370,Z1370⟩,⟨Z2164,Z6050,Z2164,Z2164⟩,⟨(R u113 Z2939 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3410,Z7699,(R u65 Z125 65)⟩,⟨Z894,(R Z4559 u103 103),Z894,Z894⟩,⟨(R u93 Z1532 93),Z5327,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2302 45),Z6422,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z286,Z3672,Z286,Z286⟩,⟨Z1025,Z4814,Z1025,Z1025⟩,⟨Z1788,Z5536,Z1788,Z1788⟩,⟨(R u49 Z2496 49),Z6759,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z471,Z3988,Z471,Z471⟩,⟨(R u24 Z1215 24),Z5003,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u104 Z1961 104),(R (R Z5758 u60 60) u124 124),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u56 Z2647 56),(R (R Z7073 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z573,Z4256,Z573,Z573⟩,⟨Z1402,(R (R Z5154 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2185,Z6126,Z2185,Z2185⟩,⟨Z2999,(R (R Z7422 u16 16) u80 80),Z2999,Z2999⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3037 127),(R (R Z7439 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z581,Z4272,Z581,Z581⟩,⟨Z1409,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1409,Z1409⟩,⟨Z2197,Z6150,Z2197,Z2197⟩⟩,⟨⟨(R u65 Z130 65),Z3427,Z7748,(R u65 Z130 65)⟩,⟨Z908,Z4595,Z908,Z908⟩,⟨Z1553,Z5345,Z1553,Z1553⟩,⟨(R u109 Z2314 109),Z6442,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z291,Z3684,Z291,Z291⟩,⟨(R Z1036 u88 88),(R (R Z4823 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1812 u103 103),(R Z5551 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2506 113),Z6774,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z477,Z4007,Z477,Z477⟩,⟨(R u56 (R u24 Z1220 24) 56),(R (R Z5009 u60 60) u124 124),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u104 Z1966 104),(R (R Z5780 u60 60) u124 124),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7080 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u126 (R Z3208 u125 125) 126),(R (R Z7458 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z613 u80 80),Z4326,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1441,Z5213,Z1441,Z1441⟩,⟨Z2225,Z6226,Z2225,Z2225⟩⟩,⟨⟨Z179,Z3489,Z179,Z179⟩,⟨Z958,(R (R Z4684 u60 60) u124 124),Z958,Z958⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5419,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2338 45),Z6558,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z318,Z3733,Z318,Z318⟩,⟨(R u24 Z1108 24),(R (R Z4886 u60 60) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1839 u40 40),(R Z5600 u103 103),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2522,Z6801,Z2522,Z2522⟩⟩,⟨⟨Z502,Z4080,Z502,Z502⟩,⟨Z1323,Z5064,Z1323,Z1323⟩,⟨(R (R u104 (R Z2077 u103 103) 104) u120 120),Z5939,(R (R u104 (R Z2077 u103 103) 104) u120 120),(R (R u104 (R Z2077 u103 103) 104) u120 120)⟩,⟨(R u126 Z2768 126),Z7208,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 (R u126 Z3294 126) 127),(R (R Z7484 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z695 u16 16),Z4384,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1472 29),(R Z5250 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2247,(R (R Z6309 u16 16) u80 80),Z2247,Z2247⟩⟩,⟨⟨Z218,Z3575,Z218,Z218⟩,⟨Z988,Z4752,Z988,Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5455,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2395 45),Z6646,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3794,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u24 Z1155 24),(R Z4929 u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1860,Z5657,Z1860,Z1860⟩,⟨(R u113 Z2555 113),Z6863,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z528,Z4140,Z528,Z528⟩,⟨Z1353,Z5093,Z1353,Z1353⟩,⟨Z2138,Z6006,Z2138,Z2138⟩,⟨(R u56 Z2851 56),(R (R Z7301 u16 16) u80 80),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3355,Z7536,(R u1 Z92 1)⟩,⟨(R Z772 u80 80),(R (R Z4504 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1500,(R (R Z5295 u60 60) u124 124),Z1500,Z1500⟩,⟨Z2279,Z6358,Z2279,Z2279⟩⟩,⟨⟨Z265,Z3637,Z265,Z265⟩,⟨Z1004,Z4789,Z1004,Z1004⟩,⟨Z1755,Z5514,Z1755,Z1755⟩,⟨(R u104 Z2466 104),Z6731,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨(R u65 Z441 65),Z3868,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1203 24),(R (R Z4963 u60 60) u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1943,Z5718,Z1943,Z1943⟩,⟨(R u113 Z2603 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z557,Z4204,Z557,Z557⟩,⟨Z1383,Z5127,Z1383,Z1383⟩,⟨Z2172,Z6078,Z2172,Z2172⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7407 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u127 Z3044 127),(R (R Z7444 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z590 u16 16),Z4280,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1413,Z5193,Z1413,Z1413⟩,⟨Z2207,Z6170,Z2207,Z2207⟩⟩,⟨⟨Z163,Z3439,Z7776,Z163⟩,⟨Z923,(R (R Z4612 u60 60) u124 124),Z923,Z923⟩,⟨(R u29 Z1564 29),Z5357,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2319 109),Z6506,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z295,Z3710,Z295,Z295⟩,⟨(R Z1041 u88 88),Z4831,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1817 u103 103),(R Z5559 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2510 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z486,Z4015,Z486,Z486⟩,⟨(R u29 Z1255 29),(R Z5030 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1990,(R (R Z5804 u60 60) u124 124),Z1990,Z1990⟩,⟨(R (R Z2680 u120 120) u124 124),Z7168,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3245 127),(R (R Z7469 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z617 u80 80),Z4332,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1447,(R (R Z5219 u60 60) u124 124),Z1447,Z1447⟩,⟨Z2233,Z6254,Z2233,Z2233⟩⟩,⟨⟨Z184,Z3496,Z184,Z184⟩,⟨Z968,Z4733,Z968,Z968⟩,⟨(R Z1629 u16 16),Z5425,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u109 Z2359 109),Z6567,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z328,Z3741,Z328,Z328⟩,⟨Z1128,Z4905,Z1128,Z1128⟩,⟨Z1848,(R (R Z5614 u60 60) u124 124),Z1848,Z1848⟩,⟨(R u49 Z2526 49),Z6809,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z506,Z4096,Z506,Z506⟩,⟨Z1335,Z5068,Z1335,Z1335⟩,⟨(R (R u104 Z2082 104) u120 120),Z5962,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u126 Z2778 126),Z7218,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,(R (R Z7488 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z719 u80 80),(R (R Z4409 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1483 29),Z5259,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2255,(R (R Z6315 u16 16) u80 80),Z2255,Z2255⟩⟩,⟨⟨(R u65 Z232 65),Z3591,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z992,Z4761,Z992,Z992⟩,⟨Z1712,(R (R Z5461 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u109 Z2412 109),Z6662,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u24 Z359 24),Z3823,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1187,Z4939,Z1187,Z1187⟩,⟨Z1864,(R Z5672 u103 103),Z1864,Z1864⟩,⟨Z2575,Z6874,Z2575,Z2575⟩⟩,⟨⟨Z541,Z4148,Z541,Z541⟩,⟨Z1357,Z5102,Z1357,Z1357⟩,⟨Z2151,Z6022,Z2151,Z2151⟩,⟨(R u56 (R Z2861 u40 40) 56),Z7323,(R u56 (R Z2861 u40 40) 56),(R u56 (R Z2861 u40 40) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3372,Z7582,(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4523 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1506 29),Z5313,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2289 u124 124),Z6378,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z276,Z3644,Z276,Z276⟩,⟨(R u24 Z1008 24),Z4799,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1761,Z5526,Z1761,Z1761⟩,⟨(R u104 Z2475 104),Z6741,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z459,Z3902,Z459,Z459⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4979,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R Z1948 u40 40),(R (R (R Z5729 u60 60) u103 103) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2613 113),Z6991,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z562,(R Z4224 u103 103),Z562,Z562⟩,⟨Z1391,Z5133,Z1391,Z1391⟩,⟨Z2177,Z6094,Z2177,Z2177⟩,⟨(R u126 Z2979 126),(R (R Z7413 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 Z3195 126),(R (R Z7449 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z599,(R (R Z4303 u60 60) u124 124),Z599,Z599⟩,⟨Z1419,Z5198,Z1419,Z1419⟩,⟨Z2212,Z6190,Z2212,Z2212⟩⟩,⟨⟨Z167,Z3455,Z7780,Z167⟩,⟨Z928,(R Z4628 u103 103),Z928,Z928⟩,⟨(R u93 Z1581 93),Z5376,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2326 109),Z6530,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z299,Z3719,Z299,Z299⟩,⟨(R u93 Z1077 93),Z4850,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,Z5567,Z1822,Z1822⟩,⟨(R u113 Z2514 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z492,(R (R Z4039 u60 60) u124 124),Z492,Z492⟩,⟨(R u93 Z1287 93),Z5042,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1999 u40 40),(R (R (R Z5829 u60 60) u103 103) u124 124),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2713 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 (R Z3258 u125 125) 127),(R (R Z7473 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u45 (R u29 Z637 29) 45),(R Z4340 u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1456,(R (R Z5232 u60 60) u124 124),Z1456,Z1456⟩,⟨Z2238,Z6278,Z2238,Z2238⟩⟩,⟨⟨Z188,Z3503,Z188,Z188⟩,⟨Z972,Z4737,Z972,Z972⟩,⟨(R (R Z1656 u80 80) u88 88),Z5436,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6586,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z334,Z3760,Z334,Z334⟩,⟨(R Z1142 u88 88),Z4910,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1852,(R (R Z5622 u60 60) u124 124),Z1852,Z1852⟩,⟨(R u49 Z2531 49),Z6839,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z510,Z4122,Z510,Z510⟩,⟨Z1342,Z5075,Z1342,Z1342⟩,⟨(R u109 Z2110 109),Z5974,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u56 Z2797 56),Z7242,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3325,Z7495,(R u65 Z69 65)⟩,⟨Z724,Z4432,Z724,Z724⟩,⟨(R u93 Z1487 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2266 u60 60),(R (R Z6330 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z247,Z3615,Z247,Z247⟩,⟨(R u24 Z996 24),Z4770,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1734,(R (R Z5478 u60 60) u124 124),Z1734,Z1734⟩,⟨Z2435,Z6690,Z2435,Z2435⟩⟩,⟨⟨(R u104 Z386 104),Z3843,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1193,Z4943,Z1193,Z1193⟩,⟨(R u45 Z1880 45),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2579 49),Z6882,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z545,Z4168,Z545,Z545⟩,⟨Z1362,Z5109,Z1362,Z1362⟩,⟨Z2158,Z6038,Z2158,Z2158⟩,⟨(R u113 Z2928 113),Z7382,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3382,Z7617,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4542 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1529 93),Z5321,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2294 u124 124),Z6394,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z283,Z3651,Z283,Z283⟩,⟨Z1019,Z4803,Z1019,Z1019⟩,⟨Z1770,Z5533,Z1770,Z1770⟩,⟨(R u49 Z2492 49),Z6750,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z465,Z3980,Z465,Z465⟩,⟨(R u24 Z1212 24),Z4991,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u104 Z1954 104),Z5738,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u113 Z2617 113),Z7064,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z567,(R (R Z4244 u60 60) u124 124),Z567,Z567⟩,⟨Z1396,Z5141,Z1396,Z1396⟩,⟨Z2182,(R (R Z6110 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u126 Z2991 126),(R (R Z7418 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 Z3204 126),(R (R Z7454 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z606,Z4316,Z606,Z606⟩,⟨Z1430,Z5208,Z1430,Z1430⟩,⟨Z2220,Z6210,Z2220,Z2220⟩⟩,⟨⟨Z175,Z3463,Z7829,Z175⟩,⟨Z933,Z4656,Z933,Z933⟩,⟨(R u93 Z1591 93),(R (R Z5400 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2331 45),Z6543,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z310,Z3726,Z310,Z310⟩,⟨Z1095,Z4862,Z1095,Z1095⟩,⟨Z1832,Z5589,Z1832,Z1832⟩,⟨(R u113 Z2518 113),(R (R Z6792 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z498,Z4056,Z498,Z498⟩,⟨Z1304,Z5058,Z1304,Z1304⟩,⟨(R u104 Z2067 104),Z5875,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z2731 u125 125),(R (R Z7199 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 (R Z3263 u125 125) 127),(R (R Z7478 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4359 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1464 u124 124),(R Z5239 u103 103),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2242,(R (R Z6298 u16 16) u80 80),Z2242,Z2242⟩⟩,⟨⟨Z192,Z3547,Z192,Z192⟩,⟨Z983,Z4741,Z983,Z983⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5446 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2383 45),Z6599,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z348 u103 103),Z3764,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1146,Z4922,Z1146,Z1146⟩,⟨(R u104 Z1856 104),Z5653,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2551 113),Z6849,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z519,Z4130,Z519,Z519⟩,⟨Z1348,Z5088,Z1348,Z1348⟩,⟨(R u109 Z2122 109),Z5991,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 Z2841 56),Z7286,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨Z88,Z3339,Z7524,Z88⟩,⟨(R Z748 u16 16),Z4469,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1493 93),Z5280,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2272,(R (R Z6343 u16 16) u80 80),Z2272,Z2272⟩⟩,⟨⟨Z261,Z3620,Z261,Z261⟩,⟨(R u24 Z1000 24),(R (R Z4781 u60 60) u124 124),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1749,(R (R Z5496 u60 60) u124 124),Z1749,Z1749⟩,⟨(R Z2458 u16 16),Z6706,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R u1 Z408 1),Z3856,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1197 u88 88),Z4953,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1920 u103 103),(R (R Z5695 u60 60) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2589 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z550,(R (R Z4180 u60 60) u124 124),Z550,Z550⟩,⟨Z1374,Z5118,Z1374,Z1374⟩,⟨Z2165,Z6058,Z2165,Z2165⟩,⟨(R Z2942 u125 125),(R (R Z7402 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3412,Z7734,(R u65 Z126 65)⟩,⟨Z904,Z4564,Z904,Z904⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5330,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2303 45),Z6426,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z287,Z3674,Z287,Z287⟩,⟨Z1029,Z4815,Z1029,Z1029⟩,⟨Z1789,Z5537,Z1789,Z1789⟩,⟨(R u49 Z2497 49),Z6760,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z472,Z3990,Z472,Z472⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z5004 u103 103),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u104 Z1962 104),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2652 u60 60),(R (R Z7075 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z574,Z4258,Z574,Z574⟩,⟨Z1404,Z5158,Z1404,Z1404⟩,⟨Z2186,Z6130,Z2186,Z2186⟩,⟨(R (R Z3020 u60 60) u63 63),(R (R Z7434 u16 16) u80 80),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3038 127),(R (R Z7441 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z585,Z4274,Z585,Z585⟩,⟨Z1410,(R (R Z5175 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2198,Z6154,Z2198,Z2198⟩⟩,⟨⟨Z139,Z3428,Z7749,Z139⟩,⟨Z920,Z4596,Z920,Z920⟩,⟨(R u29 Z1554 29),(R (R Z5349 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2315 109),Z6446,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z292,Z3688,Z292,Z292⟩,⟨(R Z1037 u88 88),Z4826,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1813 u103 103),Z5552,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2507 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z478,Z4008,Z478,Z478⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R Z5018 u60 60) u124 124),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z1967,(R (R (R Z5793 u60 60) u103 103) u124 124),Z1967,Z1967⟩,⟨(R Z2677 u120 120),(R (R Z7081 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 (R Z3209 u125 125) 126),(R (R Z7459 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z614 u80 80),Z4327,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1442,(R Z5214 u103 103),Z1442,Z1442⟩,⟨Z2229,(R (R Z6234 u16 16) u80 80),Z2229,Z2229⟩⟩,⟨⟨Z181,Z3491,Z181,Z181⟩,⟨Z959,(R (R Z4698 u60 60) u124 124),Z959,Z959⟩,⟨Z1606,Z5420,Z1606,Z1606⟩,⟨(R u109 Z2356 109),Z6562,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z320,Z3735,Z320,Z320⟩,⟨(R u24 Z1111 24),(R (R Z4891 u60 60) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u104 Z1845 104),Z5602,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2523 49),Z6802,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z503,Z4084,Z503,Z503⟩,⟨Z1327,(R Z5065 u103 103),Z1327,Z1327⟩,⟨(R (R u104 (R Z2079 u103 103) 104) u120 120),Z5947,(R (R u104 (R Z2079 u103 103) 104) u120 120),(R (R u104 (R Z2079 u103 103) 104) u120 120)⟩,⟨(R u126 Z2769 126),Z7209,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3300 127),(R (R Z7485 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z714,Z4386,Z714,Z714⟩,⟨(R u29 Z1473 29),Z5252,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2249,(R (R Z6310 u16 16) u80 80),Z2249,Z2249⟩⟩,⟨⟨(R u65 Z221 65),Z3581,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z989,Z4753,Z989,Z989⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5456 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2397 45),Z6651,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z353,Z3797,Z353,Z353⟩,⟨(R u24 Z1158 24),Z4932,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u104 Z1861 104),Z5658,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2556 113),Z6864,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z531,Z4141,Z531,Z531⟩,⟨Z1354,(R Z5094 u103 103),Z1354,Z1354⟩,⟨Z2144,Z6010,Z2144,Z2144⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z7305 u16 16) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3357,Z7546,(R u1 Z99 1)⟩,⟨(R Z773 u80 80),Z4516,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1501 29),Z5298,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2281,Z6362,Z2281,Z2281⟩⟩,⟨⟨Z267,Z3639,Z267,Z267⟩,⟨Z1005,Z4792,Z1005,Z1005⟩,⟨Z1756,(R (R Z5518 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u104 Z2469 104),(R (R Z6733 u16 16) u80 80),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R u65 Z446 65),Z3875,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1204 24),Z4968,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z1945 u40 40),Z5719,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2604 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z559,Z4211,Z559,Z559⟩,⟨Z1388,Z5129,Z1388,Z1388⟩,⟨Z2174,Z6082,Z2174,Z2174⟩,⟨(R Z2970 u60 60),(R (R Z7409 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3049 u124 124),(R (R Z7446 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z593,(R Z4284 u103 103),Z593,Z593⟩,⟨Z1414,Z5194,Z1414,Z1414⟩,⟨Z2209,(R (R Z6174 u16 16) u80 80),Z2209,Z2209⟩⟩,⟨⟨Z164,Z3451,Z7777,Z164⟩,⟨Z924,(R Z4623 u103 103),Z924,Z924⟩,⟨(R u29 Z1565 29),(R (R Z5360 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2321 109),Z6510,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z296,Z3715,Z296,Z296⟩,⟨Z1065,(R (R Z4835 u60 60) u124 124),Z1065,Z1065⟩,⟨Z1818,(R Z5560 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2511 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z488,(R Z4019 u103 103),Z488,Z488⟩,⟨(R u29 Z1267 29),(R (R (R Z5033 u60 60) u103 103) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1995,(R (R Z5808 u60 60) u124 124),Z1995,Z1995⟩,⟨Z2681,(R (R Z7173 u16 16) u80 80),Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3246 127),(R (R Z7470 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z618,Z4334,Z618,Z618⟩,⟨Z1450,Z5223,Z1450,Z1450⟩,⟨Z2235,Z6258,Z2235,Z2235⟩⟩,⟨⟨Z185,Z3498,Z185,Z185⟩,⟨Z969,Z4734,Z969,Z969⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5428 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2360 109),Z6574,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z329,Z3756,Z329,Z329⟩,⟨Z1131,Z4907,Z1131,Z1131⟩,⟨(R u104 Z1849 104),(R Z5617 u103 103),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2528 49),Z6811,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z507,Z4104,Z507,Z507⟩,⟨Z1336,(R (R Z5070 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2083,Z5966,Z2083,Z2083⟩,⟨(R u126 Z2780 126),Z7238,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3320,Z7490,(R u65 Z66 65)⟩,⟨(R Z720 u80 80),(R (R Z4411 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5260 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2257,(R (R Z6322 u16 16) u80 80),Z2257,Z2257⟩⟩,⟨⟨(R u65 Z233 65),Z3594,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z993,(R (R Z4765 u60 60) u124 124),Z993,Z993⟩,⟨Z1723,Z5467,Z1723,Z1723⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6666,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u24 Z365 24),Z3826,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1190,Z4940,Z1190,Z1190⟩,⟨Z1868,Z5673,Z1868,Z1868⟩,⟨(R u49 Z2576 49),Z6875,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z542,Z4156,Z542,Z542⟩,⟨Z1358,Z5103,Z1358,Z1358⟩,⟨Z2152,Z6026,Z2152,Z2152⟩,⟨(R u49 Z2895 49),Z7363,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3373,Z7598,(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4527,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1508 29),Z5314,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2291 u124 124),Z6382,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z277,Z3645,Z277,Z277⟩,⟨Z1009,Z4800,Z1009,Z1009⟩,⟨Z1762,Z5527,Z1762,Z1762⟩,⟨(R u104 Z2478 104),Z6743,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z460,Z3946,Z460,Z460⟩,⟨(R u24 Z1209 24),Z4982,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z1950 u40 40),Z5732,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2614 113),Z7004,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z563,Z4231,Z563,Z563⟩,⟨Z1393,(R (R Z5135 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2178,Z6098,Z2178,Z2178⟩,⟨Z2982,(R (R Z7414 u16 16) u80 80),Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z3196 126),(R (R Z7450 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z600,(R (R Z4304 u60 60) u124 124),Z600,Z600⟩,⟨Z1421,Z5201,Z1421,Z1421⟩,⟨Z2217,Z6194,Z2217,Z2217⟩⟩,⟨⟨Z172,Z3458,Z7781,Z172⟩,⟨Z929,(R (R (R Z4639 u60 60) u103 103) u124 124),Z929,Z929⟩,⟨(R u93 Z1582 93),(R (R Z5379 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6534,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z300,Z3721,Z300,Z300⟩,⟨(R u93 Z1082 93),(R Z4851 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1826,(R (R Z5569 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2515 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z495,(R (R Z4040 u60 60) u124 124),Z495,Z495⟩,⟨(R u93 Z1292 93),(R (R Z5044 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2000 u40 40),(R (R Z5840 u60 60) u124 124),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u113 Z2714 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 (R Z3259 u125 125) 127),(R (R Z7475 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4344,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1461 u124 124),Z5235,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2239,Z6282,Z2239,Z2239⟩⟩,⟨⟨Z189,Z3505,Z189,Z189⟩,⟨Z979,Z4738,Z979,Z979⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5440 u60 60) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u109 Z2364 109),Z6590,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z340,Z3761,Z340,Z340⟩,⟨(R Z1143 u88 88),Z4912,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1853,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1853,Z1853⟩,⟨(R u49 Z2532 49),Z6841,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z511,Z4124,Z511,Z511⟩,⟨Z1343,Z5081,Z1343,Z1343⟩,⟨(R u109 Z2115 109),Z5978,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 Z2828 127),Z7258,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3328,Z7513,(R u65 Z70 65)⟩,⟨(R Z745 u16 16),Z4436,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2267 u60 60),(R (R Z6334 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z249,Z3616,Z249,Z249⟩,⟨Z997,Z4772,Z997,Z997⟩,⟨Z1735,(R Z5481 u103 103),Z1735,Z1735⟩,⟨Z2447,Z6694,Z2447,Z2447⟩⟩,⟨⟨(R u104 Z392 104),Z3847,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1194,Z4946,Z1194,Z1194⟩,⟨(R u45 Z1886 45),Z5688,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2586 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z546,Z4171,Z546,Z546⟩,⟨Z1368,Z5110,Z1368,Z1368⟩,⟨Z2159,(R (R Z6042 u16 16) u80 80),Z2159,Z2159⟩,⟨(R u113 Z2933 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3384,Z7688,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4543 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5322,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2297 45),Z6410,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z284,Z3653,Z284,Z284⟩,⟨Z1023,Z4806,Z1023,Z1023⟩,⟨Z1782,(R Z5534 u103 103),Z1782,Z1782⟩,⟨(R u49 Z2493 49),Z6751,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z466,Z3983,Z466,Z466⟩,⟨(R u24 Z1213 24),Z4997,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1956,(R (R Z5740 u60 60) u124 124),Z1956,Z1956⟩,⟨Z2626,(R (R Z7069 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z568,Z4253,Z568,Z568⟩,⟨Z1400,Z5142,Z1400,Z1400⟩,⟨Z2183,Z6114,Z2183,Z2183⟩,⟨Z2992,(R (R Z7419 u16 16) u80 80),Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 (R Z3205 u125 125) 126),(R (R Z7455 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z607,Z4317,Z607,Z607⟩,⟨Z1434,Z5209,Z1434,Z1434⟩,⟨Z2222,Z6214,Z2222,Z2222⟩⟩,⟨⟨Z176,Z3464,Z176,Z176⟩,⟨Z934,(R (R Z4663 u60 60) u124 124),Z934,Z934⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5405 u60 60) u124 124),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2333 45),Z6546,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z314,Z3729,Z314,Z314⟩,⟨(R u24 Z1096 24),(R (R Z4865 u60 60) u124 124),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1833,Z5591,Z1833,Z1833⟩,⟨(R u113 Z2519 113),Z6793,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z499,Z4060,Z499,Z499⟩,⟨Z1307,Z5060,Z1307,Z1307⟩,⟨(R u104 Z2069 104),Z5879,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2734,(R (R Z7200 u16 16) u80 80),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3264,(R (R Z7479 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z671,(R (R Z4360 u60 60) u124 124),Z671,Z671⟩,⟨(R Z1465 u124 124),(R (R Z5244 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2243,(R (R Z6299 u16 16) u80 80),Z2243,Z2243⟩⟩,⟨⟨Z193,Z3564,Z193,Z193⟩,⟨Z984,Z4744,Z984,Z984⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5447,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2384 45),Z6630,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R Z349 u103 103),Z3765,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1147 u88 88),Z4923,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z1857 104),Z5654,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2552 113),Z6850,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z522,Z4132,Z522,Z522⟩,⟨Z1349,Z5089,Z1349,Z1349⟩,⟨(R u109 Z2128 109),Z5994,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z7296 u16 16) u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3351,Z7532,(R u1 Z89 1)⟩,⟨Z767,Z4472,Z767,Z767⟩,⟨(R u93 Z1494 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2273,(R (R Z6346 u16 16) u80 80),Z2273,Z2273⟩⟩,⟨⟨Z262,Z3632,Z262,Z262⟩,⟨(R u24 Z1001 24),Z4784,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1750,(R (R Z5500 u60 60) u124 124),Z1750,Z1750⟩,⟨(R (R Z2459 u16 16) u40 40),Z6710,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨Z429,Z3857,Z429,Z429⟩,⟨(R Z1198 u88 88),Z4954,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1924,(R (R Z5699 u60 60) u124 124),Z1924,Z1924⟩,⟨(R u49 Z2590 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z551,Z4192,Z551,Z551⟩,⟨Z1377,(R Z5119 u103 103),Z1377,Z1377⟩,⟨Z2166,Z6062,Z2166,Z2166⟩,⟨Z2946,(R (R Z7404 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3413,Z7735,(R u65 Z127 65)⟩,⟨Z905,(R (R Z4578 u60 60) u124 124),Z905,Z905⟩,⟨(R u93 Z1534 93),Z5333,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2306 45),Z6430,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z288,Z3675,Z288,Z288⟩,⟨Z1030,Z4816,Z1030,Z1030⟩,⟨Z1799,(R (R Z5539 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u49 Z2498 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z474,Z3991,Z474,Z474⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5005,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u104 Z1963 104),Z5768,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2664,(R (R Z7076 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z575,Z4260,Z575,Z575⟩,⟨Z1406,(R (R Z5162 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2187,Z6134,Z2187,Z2187⟩,⟨(R (R Z3021 u60 60) u63 63),(R (R Z7435 u16 16) u80 80),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3042 127),(R (R Z7442 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R Z587 u16 16),Z4276,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1411,(R (R Z5180 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2199,Z6158,Z2199,Z2199⟩⟩,⟨⟨Z141,Z3430,Z7758,Z141⟩,⟨Z921,Z4603,Z921,Z921⟩,⟨(R u29 Z1555 29),(R Z5355 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2317 109),Z6494,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z293,Z3707,Z293,Z293⟩,⟨(R Z1038 u88 88),Z4827,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1814 u103 103),Z5553,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2508 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z483,Z4010,Z483,Z483⟩,⟨(R u24 Z1222 24),Z5023,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z1969,Z5796,Z1969,Z1969⟩,⟨(R Z2678 u124 124),Z7091,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3242 127),(R (R Z7460 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z615,Z4328,Z615,Z615⟩,⟨Z1444,Z5215,Z1444,Z1444⟩,⟨Z2230,Z6238,Z2230,Z2230⟩⟩,⟨⟨Z182,Z3493,Z182,Z182⟩,⟨Z960,(R (R Z4699 u60 60) u124 124),Z960,Z960⟩,⟨(R u24 Z1611 24),Z5421,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u109 Z2357 109),Z6565,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z321,Z3737,Z321,Z321⟩,⟨Z1114,(R (R Z4895 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1846,(R (R Z5605 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u49 Z2524 49),Z6803,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z504,Z4088,Z504,Z504⟩,⟨Z1328,Z5066,Z1328,Z1328⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),Z5954,(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨Z2770,Z7210,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,(R (R Z7486 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z715,Z4388,Z715,Z715⟩,⟨(R u29 Z1475 29),Z5253,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2251,(R (R Z6311 u16 16) u80 80),Z2251,Z2251⟩⟩,⟨⟨(R u65 Z226 65),Z3582,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z990 24),Z4755,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5457,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2409 109),Z6654,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z354,Z3799,Z354,Z354⟩,⟨Z1167,(R (R Z4934 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u104 Z1862 104),(R (R Z5660 u60 60) u124 124),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2557 113),Z6865,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z536,Z4144,Z536,Z536⟩,⟨Z1355,Z5095,Z1355,Z1355⟩,⟨Z2145,Z6014,Z2145,Z2145⟩,⟨(R u56 (R u24 Z2855 24) 56),(R (R Z7306 u16 16) u80 80),(R u56 (R u24 Z2855 24) 56),(R u56 (R u24 Z2855 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3359,Z7547,(R u1 Z100 1)⟩,⟨(R Z774 u80 80),Z4519,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2283,Z6366,Z2283,Z2283⟩⟩,⟨⟨Z270,Z3641,Z270,Z270⟩,⟨(R u24 Z1006 24),Z4793,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1759,Z5521,Z1759,Z1759⟩,⟨(R u104 Z2472 104),Z6734,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R u65 Z447 65),Z3881,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4970,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R Z1946 u40 40),(R (R Z5722 u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2605 113),(R (R Z6945 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z560,Z4219,Z560,Z560⟩,⟨Z1389,(R Z5130 u103 103),Z1389,Z1389⟩,⟨Z2175,Z6086,Z2175,Z2175⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7410 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u45 (R u29 Z3124 29) 45),(R (R Z7447 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z594,Z4288,Z594,Z594⟩,⟨Z1416,Z5196,Z1416,Z1416⟩,⟨Z2210,Z6178,Z2210,Z2210⟩⟩,⟨⟨Z165,Z3452,Z7778,Z165⟩,⟨Z926,(R Z4624 u103 103),Z926,Z926⟩,⟨(R u29 Z1567 29),Z5368,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2322 109),Z6518,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z297,Z3716,Z297,Z297⟩,⟨(R u93 Z1070 93),Z4838,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1820,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1820,Z1820⟩,⟨(R u113 Z2512 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z489,Z4031,Z489,Z489⟩,⟨(R u93 Z1281 93),Z5036,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1996,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1996,Z1996⟩,⟨(R u49 Z2682 49),Z7183,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3254 127),(R (R Z7471 u16 16) u80 80),Z35⟩,⟨(R u45 (R u29 Z628 29) 45),Z4336,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1451,Z5224,Z1451,Z1451⟩,⟨Z2236,Z6266,Z2236,Z2236⟩⟩,⟨⟨Z186,Z3500,Z186,Z186⟩,⟨Z970,Z4735,Z970,Z970⟩,⟨(R Z1654 u88 88),Z5432,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6578,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z331,Z3758,Z331,Z331⟩,⟨Z1139,Z4908,Z1139,Z1139⟩,⟨(R u104 Z1850 104),Z5618,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2529 49),Z6813,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z508,(R (R Z4111 u60 60) u124 124),Z508,Z508⟩,⟨Z1337,Z5073,Z1337,Z1337⟩,⟨(R u45 Z2084 45),(R (R Z5970 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2783 u120 120),Z7239,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3321,Z7492,(R u65 Z67 65)⟩,⟨(R Z721 u80 80),(R (R Z4412 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1485 93),Z5261,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2260,(R (R Z6323 u16 16) u80 80),Z2260,Z2260⟩⟩,⟨⟨(R u65 Z239 65),Z3613,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z994 24),Z4768,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1729,(R (R Z5470 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u109 Z2421 109),Z6674,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z380,Z3829,Z380,Z380⟩,⟨Z1191,Z4941,Z1191,Z1191⟩,⟨Z1871,Z5674,Z1871,Z1871⟩,⟨(R u49 Z2577 49),Z6878,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z543,(R Z4158 u103 103),Z543,Z543⟩,⟨Z1359,Z5104,Z1359,Z1359⟩,⟨Z2156,Z6030,Z2156,Z2156⟩,⟨(R u113 Z2921 113),Z7364,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3375,Z7601,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4529,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1527 93),Z5317,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2292 u124 124),Z6386,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z281,Z3647,Z281,Z281⟩,⟨Z1017,Z4801,Z1017,Z1017⟩,⟨Z1763,(R (R Z5529 u60 60) u124 124),Z1763,Z1763⟩,⟨(R Z2484 u80 80),Z6745,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z462,Z3976,Z462,Z462⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4985,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u104 Z1951 104),Z5733,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2615 113),Z7017,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z564,Z4235,Z564,Z564⟩,⟨Z1394,Z5139,Z1394,Z1394⟩,⟨Z2179,Z6102,Z2179,Z2179⟩,⟨(R u126 Z2989 126),(R (R Z7416 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z3198 126),(R (R Z7451 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z601,Z4313,Z601,Z601⟩,⟨Z1424,Z5202,Z1424,Z1424⟩,⟨Z2218,Z6198,Z2218,Z2218⟩⟩,⟨⟨Z173,Z3460,Z7784,Z173⟩,⟨Z931,(R (R (R Z4640 u60 60) u103 103) u124 124),Z931,Z931⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5387 u60 60) u124 124),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2329,Z6541,Z2329,Z2329⟩⟩,⟨⟨Z308,Z3724,Z308,Z308⟩,⟨(R u93 Z1083 93),Z4852,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1827,(R (R Z5574 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2516 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z496,Z4052,Z496,Z496⟩,⟨(R u93 Z1293 93),(R (R Z5048 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2001 u40 40),(R (R Z5844 u60 60) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2719 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 (R Z3260 u125 125) 127),(R (R Z7476 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4357 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1462 u124 124),Z5236,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2240,Z6290,Z2240,Z2240⟩⟩,⟨⟨Z190,Z3506,Z190,Z190⟩,⟨Z980,Z4739,Z980,Z980⟩,⟨(R (R Z1658 u80 80) u88 88),Z5443,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6594,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z343,Z3762,Z343,Z343⟩,⟨(R Z1144 u88 88),Z4915,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1854,(R (R Z5640 u60 60) u124 124),Z1854,Z1854⟩,⟨(R u113 Z2549 113),Z6842,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z512,Z4126,Z512,Z512⟩,⟨Z1345,Z5082,Z1345,Z1345⟩,⟨(R u109 Z2116 109),Z5986,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z2831 127),Z7273,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3333,Z7516,(R u65 Z71 65)⟩,⟨(R Z746 u16 16),(R (R Z4459 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5277 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2269,(R (R Z6341 u16 16) u80 80),Z2269,Z2269⟩⟩,⟨⟨Z255,Z3618,Z255,Z255⟩,⟨Z998,Z4773,Z998,Z998⟩,⟨Z1736,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1736,Z1736⟩,⟨(R Z2456 u40 40),Z6698,(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3852,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1195 u88 88),(R (R Z4949 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z1905 109),(R (R Z5690 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2587 49),Z6916,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z547,Z4172,Z547,Z547⟩,⟨Z1369,(R (R Z5112 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2161,Z6046,Z2161,Z2161⟩,⟨(R u113 Z2934 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3385,Z7698,(R u65 Z118 65)⟩,⟨Z883,(R (R Z4544 u60 60) u124 124),Z883,Z883⟩,⟨(R u93 Z1531 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2299 45),Z6414,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z285,Z3671,Z285,Z285⟩,⟨Z1024,(R (R Z4810 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1787,Z5535,Z1787,Z1787⟩,⟨(R u49 Z2494 49),Z6755,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z470,Z3986,Z470,Z470⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z4999 u60 60) u124 124),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1960,(R (R Z5744 u60 60) u124 124),Z1960,Z1960⟩,⟨Z2628,(R (R Z7072 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z569,Z4254,Z569,Z569⟩,⟨Z1401,(R (R Z5145 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2184,Z6118,Z2184,Z2184⟩,⟨(R Z2996 u124 124),(R (R Z7421 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u126 (R Z3206 u125 125) 126),(R (R Z7456 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z611,Z4320,Z611,Z611⟩,⟨(R Z1437 u60 60),Z5210,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2223,Z6218,Z2223,Z2223⟩⟩,⟨⟨Z177,Z3467,Z177,Z177⟩,⟨Z936,(R (R Z4664 u60 60) u124 124),Z936,Z936⟩,⟨(R u93 Z1593 93),(R (R Z5409 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2334 45),Z6550,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z315,Z3730,Z315,Z315⟩,⟨(R u24 Z1106 24),(R (R Z4873 u60 60) u124 124),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1834,(R (R Z5595 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2520 113),Z6797,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z500,Z4064,Z500,Z500⟩,⟨Z1321,Z5061,Z1321,Z1321⟩,⟨(R u104 Z2071 104),Z5899,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u56 Z2750 56),(R (R Z7201 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u56 Z3284 56),(R (R Z7480 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z693 u16 16),Z4378,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1468 29),Z5247,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2244,(R (R Z6306 u16 16) u80 80),Z2244,Z2244⟩⟩,⟨⟨Z194,Z3566,Z194,Z194⟩,⟨Z985,Z4745,Z985,Z985⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5448,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2386 45),Z6638,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z350 u103 103),Z3773,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1148,Z4926,Z1148,Z1148⟩,⟨Z1858,(R Z5655 u103 103),Z1858,Z1858⟩,⟨(R u113 Z2553 113),Z6851,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z524,Z4134,Z524,Z524⟩,⟨Z1350,Z5090,Z1350,Z1350⟩,⟨Z2133,Z5995,Z2133,Z2133⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z7298 u16 16) u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3352,Z7533,(R u1 Z90 1)⟩,⟨Z768,Z4492,Z768,Z768⟩,⟨(R u93 Z1496 93),(R Z5286 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2275,(R (R Z6347 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨Z263,Z3633,Z263,Z263⟩,⟨(R u24 Z1002 24),Z4785,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1751,Z5509,Z1751,Z1751⟩,⟨(R (R Z2460 u16 16) u40 40),(R (R Z6716 u16 16) u80 80),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩⟩,⟨⟨(R u65 Z434 65),Z3861,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1199 u88 88),Z4955,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1931,(R (R Z5714 u60 60) u124 124),Z1931,Z1931⟩,⟨(R u49 Z2591 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z555,Z4194,Z555,Z555⟩,⟨Z1380,Z5121,Z1380,Z1380⟩,⟨Z2170,Z6066,Z2170,Z2170⟩,⟨Z2956,(R (R Z7405 u16 16) u80 80),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3417,Z7738,(R u65 Z128 65)⟩,⟨Z906,(R (R Z4579 u60 60) u124 124),Z906,Z906⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5335,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2312 45),Z6434,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z289,Z3680,Z289,Z289⟩,⟨Z1031,(R Z4818 u103 103),Z1031,Z1031⟩,⟨Z1800,Z5542,Z1800,Z1800⟩,⟨(R u49 Z2502 49),Z6766,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z475,Z3992,Z475,Z475⟩,⟨(R u24 Z1218 24),Z5006,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u104 Z1964 104),(R (R Z5771 u60 60) u124 124),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2670,(R (R Z7077 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z579,Z4265,Z579,Z579⟩,⟨Z1407,(R Z5165 u103 103),Z1407,Z1407⟩,⟨Z2188,Z6142,Z2188,Z2188⟩,⟨(R Z3023 u60 60),(R (R Z7437 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35718 ok35718)
