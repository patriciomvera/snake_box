import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s38639 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 958553) (lf 792711608869699592) (lf 57349)) (node (lf 15503646887) (lf 10940022812) (lf 9002902911963730853926) (lf 15503646887)) (node (lf 17114325151) (lf 105564659515436) (lf 17114325151) (lf 17114325151)) (node (lf 15101304989) (lf 9371954894725486215220) (lf 15101304989) (lf 15101304989))) (node (node (lf 9740205138888510980100) (lf 3293443) (lf 828759097855115276) (lf 9740205138888510980100)) (node (lf 8707709974640019669132) (lf 918828892922937388) (lf 9003056057440805912656) (lf 8707709974640019669132)) (node (lf 128107132035209) (lf 138552156323916) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906709733) (lf 1144031961552699470) (lf 15906709733) (lf 15906709733))) (node (node (lf 1225023080250851336) (lf 3391797) (lf 1107982274886811662) (lf 1225023080250851336)) (node (lf 99517816152213) (lf 1008922877850550356) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553901350691461298487368) (lf 7084324430306089467934) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 139104127639725) (lf 972862741059141644) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10478164980977407000588) (lf 3473761) (lf 828759098526203926) (lf 10478164980977407000588)) (node (lf 516147) (lf 864791188308672528) (lf 516147) (lf 516147)) (node (lf 135804116066455) (lf 7822284272944942678060) (lf 135804116066455) (lf 135804116066455)) (node (lf 1085498367919587504) (lf 138001058758712) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1335435) (lf 2056427) (lf 9002758780282980319240) (lf 1335435)) (node (lf 15637815461) (lf 15033172003) (lf 1107994371796418630) (lf 15637815461)) (node (lf 1459221259950292996) (lf 116559910174766) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 8523604047) (lf 9371846814931498893376) (lf 8523604047) (lf 8523604047))) (node (node (lf 13624500363) (lf 3195149) (lf 8560226075896518934540) (lf 13624500363)) (node (lf 131403384971431) (lf 1080959579020197934) (lf 131403384971431) (lf 131403384971431)) (node (lf 5167996941) (lf 139652339056726) (lf 5167996941) (lf 5167996941)) (node (lf 6912794663) (lf 9372081019704308629600) (lf 6912794663) (lf 6912794663))) (node (node (lf 46731190509573) (lf 3408193) (lf 9002947934765865107470) (lf 46731190509573)) (node (lf 1499191) (lf 10603446288) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 8264961087021922041886) (lf 14430150867) (lf 14430150867)) (node (lf 9298226494919463764140) (lf 936833944174329870) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10551960982613777399830) (lf 3342703) (lf 8707800033984021921814) (lf 10551960982613777399830)) (node (lf 1466523) (lf 954875276826345488) (lf 1466523) (lf 1466523)) (node (lf 123709622509781) (lf 8265105209906579554348) (lf 123709622509781) (lf 123709622509781)) (node (lf 8389566549) (lf 1130512370469748792) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 10000343173) (lf 1148555360443678910) (lf 8707754990291166740488) (lf 10000343173)) (node (lf 11745468587) (lf 864780749122306076) (lf 7674737348549831868472) (lf 11745468587)) (node (lf 1035945575462789314) (lf 105565330604086) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 123709890961617) (lf 8855446067257749012544) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 112711552966797) (lf 3391773) (lf 6124994650483552600078) (lf 112711552966797)) (node (lf 16174686381) (lf 105564055650368) (lf 16174686381) (lf 16174686381)) (node (lf 8707854109071898132620) (lf 8264925057125391384604) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506789404873) (lf 1130504670667014152) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7822230220957683957892) (lf 3342663) (lf 7674584206371291693076) (lf 7822230220957683957892)) (node (lf 135802102669491) (lf 864776894657298448) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510599237781) (lf 9371864810638310735902) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203907735727) (lf 138000521674774) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 15033958558) (lf 3539325) (lf 1098975077108449316) (lf 15033958558)) (node (lf 8389107741) (lf 86871887822876) (lf 8389107741) (lf 8389107741)) (node (lf 680011) (lf 7379562416274619760686) (lf 680011) (lf 680011)) (node (lf 1135041811574325428) (lf 1130534361642156102) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 4765048839) (lf 1024097) (lf 9076861008551869251592) (lf 4765048839)) (node (lf 11068532865973856010252) (lf 783715955963707422) (lf 8781587036667273412678) (lf 11068532865973856010252)) (node (lf 7047094345) (lf 131954281152576) (lf 7047094345) (lf 7047094345)) (node (lf 1892515) (lf 9372026963314640552008) (lf 1892515) (lf 1892515))) (node (node (lf 81605370723245044522893318) (lf 3211559) (lf 792724803412082702) (lf 81605370723245044522893318)) (node (lf 8929043885775664726162) (lf 1135017070347386952) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 7896125283639350624284) (lf 1712209) (lf 1712209)) (node (lf 9224444023324234301610) (lf 698139315498287116) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 963857191810515078) (lf 3424597) (lf 9076861015148939018260) (lf 963857191810515078)) (node (lf 9076653868811560468630) (lf 954857684640038928) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103366625961301253300994070) (lf 9372026940224896368670) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7584194665) (lf 1062939682415673380) (lf 7584194665) (lf 7584194665))) (node (node (lf 12148056197) (lf 107215269134352) (lf 9076734923155465437220) (lf 12148056197)) (node (lf 8523358271) (lf 95668115193886) (lf 8523358271) (lf 8523358271)) (node (lf 1663131) (lf 8265096203806836424750) (lf 1663131) (lf 1663131)) (node (lf 1144050111280365782) (lf 1130534363923857512) (lf 1144050111280365782) (lf 1144050111280365782))))) (node (node (node (node (lf 286727) (lf 7852466233) (lf 8559928836122088685576) (lf 286727)) (node (lf 11879637157) (lf 11678277678) (lf 8560262118987189125158) (lf 11879637157)) (node (lf 12953575601) (lf 116559775957036) (lf 12953575601) (lf 12953575601)) (node (lf 16980353229) (lf 8265060179407863906358) (lf 16980353229) (lf 16980353229))) (node (node (lf 13490004103) (lf 3416479) (lf 1044931879969292300) (lf 13490004103)) (node (lf 61026049777679) (lf 1080971124496269356) (lf 9076870055333542608976) (lf 61026049777679)) (node (lf 1044949476249747592) (lf 15033172046) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906676901) (lf 1144052852273938510) (lf 15906676901) (lf 15906676901))) (node (node (lf 3422724115) (lf 3408183) (lf 8560117990604973473806) (lf 3422724115)) (node (lf 134702859493557) (lf 1080987066810892384) (lf 134702859493557) (lf 134702859493557)) (node (lf 101553901350691461164236816) (lf 9371720695450234617886) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057823917) (lf 1130533258238197772) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10537312397) (lf 3162467) (lf 1044931880640380950) (lf 10537312397)) (node (lf 417835) (lf 1144014369366392848) (lf 417835) (lf 417835)) (node (lf 9076770979996205891734) (lf 7822320301741961707564) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1990771) (lf 138002669371472) (lf 1990771) (lf 1990771)))) (node (node (node (lf 7158066364012550996100) (lf 139104664527037) (lf 972874285662797832) (lf 7158066364012550996100)) (node (lf 12416589961) (lf 16107462768) (lf 1071971072335528016) (lf 12416589961)) (node (lf 47834058006599) (lf 138550143057966) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114603743) (lf 8265060184905422045248) (lf 17114603743) (lf 17114603743))) (node (node (lf 24740957921293) (lf 3326223) (lf 8707908114877520871436) (lf 24740957921293)) (node (lf 8781505959783715651750) (lf 954862087988478004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162573) (lf 138554572243056) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257863) (lf 135250333098102) (lf 15638257863) (lf 15638257863))) (node (node (lf 10182981059645083369476) (lf 3547567) (lf 9002983963562884136974) (lf 10182981059645083369476)) (node (lf 65425170178103) (lf 12214255632) (lf 65425170178103) (lf 65425170178103)) (node (lf 16309182611) (lf 864777995108745246) (lf 16309182611) (lf 16309182611)) (node (lf 69826572574799) (lf 1062934733740933134) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12819095703) (lf 3391859) (lf 6789149506826970382372) (lf 12819095703)) (node (lf 2056347) (lf 116553870327824) (lf 2056347) (lf 2056347)) (node (lf 123159866687700) (lf 9371954890327439704108) (lf 123159866687700) (lf 123159866687700)) (node (lf 68727329169461) (lf 1130533261190987832) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 11074183301) (lf 9408965512754617893054) (lf 8560226073697495678984) (lf 11074183301)) (node (lf 15772016811) (lf 918841536836894748) (lf 9076689898154307928120) (lf 15772016811)) (node (lf 1035945575395639430) (lf 116560447045686) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1013431976714764496) (lf 9372026958916594040896) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 918828892453707914) (lf 3522845) (lf 7674521152677973508110) (lf 918828892453707914)) (node (lf 1466419) (lf 1008911880586788928) (lf 1466419) (lf 1466419)) (node (lf 61028331806791) (lf 9371756723147742019612) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175145189) (lf 1130517864806744072) (lf 16175145189) (lf 16175145189))) (node (node (lf 47830836371475) (lf 3539277) (lf 936845489449074708) (lf 47830836371475)) (node (lf 135802102669479) (lf 1080949679992307728) (lf 135802102669479) (lf 135802102669479)) (node (lf 990910679573217428) (lf 1134993975838097438) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9372026984762366017710) (lf 1044920335768289302) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1351843) (lf 3473791) (lf 7969822192339821985828) (lf 1351843)) (node (lf 16980123837) (lf 100066027552796) (lf 16980123837) (lf 16980123837)) (node (lf 1810643) (lf 8265006131814288850990) (lf 1810643) (lf 1810643)) (node (lf 8523800631) (lf 1130538759688732742) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13355786375) (lf 8389402689) (lf 6789068428839538032652) (lf 13355786375)) (node (lf 130303739125925) (lf 918841536971112478) (lf 8707836089169320017990) (lf 130303739125925)) (node (lf 7047028745) (lf 13422411848) (lf 7047028745) (lf 7047028745)) (node (lf 1990851) (lf 1080976068271784012) (lf 1990851) (lf 1990851))) (node (node (lf 86871016292486) (lf 3326247) (lf 7969741115451901263886) (lf 86871016292486)) (node (lf 29140480991253) (lf 1008918477656555596) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523155985) (lf 9371864809538799108124) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727060930605) (lf 1130493675819008012) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7896026205551422750854) (lf 3473751) (lf 7305649325995941199894) (lf 7896026205551422750854)) (node (lf 4362543159) (lf 900815587817930768) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038389123694614) (lf 7822203208151649861676) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13577312605488510992464) (lf 891803996086911014) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 8412526040113556504708) (lf 112161125400592) (lf 9076861023945032040484) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 109961766567966) (lf 4228243487) (lf 4228243487)) (node (lf 6510321741) (lf 9371954891426951331886) (lf 6510321741) (lf 6510321741)) (node (lf 1144050110474928310) (lf 1071986464089030764) (lf 1144050110474928310) (lf 1144050110474928310))))) (node (node (node (node (lf 1204357) (lf 7047159865) (lf 7305586267904576503816) (lf 1204357)) (node (lf 12416589991) (lf 12886237248) (lf 936849889374634040) (lf 12416589991)) (node (lf 869299194305118384) (lf 138550008840236) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1826911) (lf 8855401025763917086774) (lf 1826911) (lf 1826911))) (node (node (lf 2885804043) (lf 3547567) (lf 7305739392490930634764) (lf 2885804043)) (node (lf 91277957943849737030778894) (lf 864786796906020910) (lf 9076861052532334362712) (lf 91277957943849737030778894)) (node (lf 5302231115) (lf 117661971955796) (lf 5302231115) (lf 5302231115)) (node (lf 7449944167) (lf 9371954912317672259668) (lf 7449944167) (lf 7449944167))) (node (node (lf 12013707411) (lf 3359035) (lf 7674737325460087685134) (lf 12013707411)) (node (lf 134702859460757) (lf 1144037461594194016) (lf 134702859460757) (lf 134702859460757)) (node (lf 132506252353737) (lf 8264925058224903012382) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104127590605) (lf 1107970729880502284) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14832345229) (lf 3424615) (lf 7305739397988488773654) (lf 14832345229)) (node (lf 1548459) (lf 1008911876090232848) (lf 1548459) (lf 1548459)) (node (lf 5973401685) (lf 7896125292435443646508) (lf 5973401685) (lf 5973401685)) (node (lf 16443662547) (lf 138004279984232) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2483101701) (lf 1139548160517701820) (lf 1098975075229401096) (lf 2483101701)) (node (lf 828759099600830600) (lf 17046986878) (lf 1062968271127281752) (lf 828759099600830600)) (node (lf 47834057990151) (lf 109963242962996) (lf 47834057990151) (lf 47834057990151)) (node (lf 17114587295) (lf 1008911876090347584) (lf 17114587295) (lf 17114587295))) (node (node (lf 81000833945388945089052676) (lf 3490065) (lf 6124985643284297842702) (lf 81000833945388945089052676)) (node (lf 8781505959233624260750) (lf 1144013272338382900) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082829) (lf 7526983236581629083676) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911015) (lf 698140414741495816) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339626117) (lf 3260741) (lf 9003056021156922195982) (lf 99516339626117)) (node (lf 30239992635415) (lf 638992) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933397) (lf 8265042151815214858270) (lf 5704933397) (lf 5704933397)) (node (lf 61029808201775) (lf 138000521658388) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 12953313437) (lf 3449251) (lf 8560036937906308562980) (lf 12953313437)) (node (lf 4362575917) (lf 1080980466318344208) (lf 4362575917) (lf 4362575917)) (node (lf 778333) (lf 7379508373079091216430) (lf 778333) (lf 778333)) (node (lf 139104664461525) (lf 936857584546742342) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1543577607) (lf 8523849793) (lf 8560262102494514708488) (lf 1543577607)) (node (lf 59926403964965) (lf 1008895937198424092) (lf 8781587028970692018232) (lf 59926403964965)) (node (lf 7047028807) (lf 138550679928886) (lf 7047028807) (lf 7047028807)) (node (lf 1892581) (lf 1080973869248528456) (lf 1892581) (lf 1892581))) (node (node (lf 25839664226315) (lf 3473695) (lf 6125057700878335901710) (lf 25839664226315)) (node (lf 3691405331) (lf 1135014321366990912) (lf 3691405331) (lf 3691405331)) (node (lf 61029271330887) (lf 864776895597117468) (lf 61029271330887) (lf 61029271330887)) (node (lf 1925227) (lf 1130531058946473992) (lf 1925227) (lf 1925227))) (node (node (lf 10256777044238822162438) (lf 3457359) (lf 9002839851673342902292) (lf 10256777044238822162438)) (node (lf 135801968418967) (lf 1080950779503951888) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 8265105202209998159902) (lf 1761367) (lf 1761367)) (node (lf 1144045712696983726) (lf 1130534358420930582) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1351717) (lf 1335312) (lf 9076626836764408348708) (lf 1351717)) (node (lf 12684992669) (lf 10469621788) (lf 12684992669) (lf 12684992669)) (node (lf 1827027) (lf 7822320302841473335342) (lf 1827027) (lf 1827027)) (node (lf 69826975031351) (lf 1130533262801600592) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11208417415) (lf 7584096321) (lf 6125057699778824273932) (lf 11208417415)) (node (lf 103915728511117) (lf 1134996726899245086) (lf 9076843028238220197958) (lf 103915728511117)) (node (lf 119311039013063) (lf 131954818023496) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315726437) (lf 9371909871923351961676) (lf 7315726437) (lf 7315726437))) (node (node (lf 783713206178758790) (lf 3506477) (lf 828759097989333006) (lf 783713206178758790)) (node (lf 64325255864341) (lf 1135019269370642508) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750412305) (lf 1144000075715428380) (lf 53331750412305) (lf 53331750412305)) (node (lf 68726792233005) (lf 96766419492876) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 221203) (lf 3359067) (lf 792724803948953622) (lf 221203)) (node (lf 12416639157) (lf 1135002771930857488) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415303) (lf 7527082324569524437036) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192074449) (lf 1130522264866586662) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10846928735012479320070) (lf 116561319460880) (lf 972874287676063782) (lf 10846928735012479320070)) (node (lf 12953575599) (lf 117658348077086) (lf 12953575599) (lf 12953575599)) (node (lf 8389369941) (lf 9298023803242437673012) (lf 8389369941) (lf 8389369941)) (node (lf 7986913337) (lf 1108015261108060268) (lf 7986913337) (lf 7986913337))))) (node (node (node (node (lf 1204359) (lf 1007731) (lf 792724803009429512) (lf 1204359)) (node (lf 15637880999) (lf 13691805772) (lf 936857585956028486) (lf 15637880999)) (node (lf 5704884297) (lf 105564793733166) (lf 5704884297) (lf 5704884297)) (node (lf 6510338079) (lf 9371954895824997842998) (lf 6510338079) (lf 6510338079))) (node (node (lf 11476770955) (lf 3260681) (lf 7674737324360576057356) (lf 11476770955)) (node (lf 131403519221927) (lf 107214061289518) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980235) (lf 139652204838996) (lf 13758980235) (lf 13758980235)) (node (lf 7449927751) (lf 9371954913417183887446) (lf 7449927751) (lf 7449927751))) (node (node (lf 7748434236364146507923) (lf 3506491) (lf 7969930266636251168782) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 1144046259834699888) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131956429430984) (lf 7084360459103108497438) (lf 131956429430984) (lf 131956429430984)) (node (lf 9298240007368016167116) (lf 96767426281486) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 34636696838159) (lf 3342697) (lf 9002839852772854530070) (lf 34636696838159)) (node (lf 1564843) (lf 918844280247222288) (lf 1564843) (lf 1564843)) (node (lf 6510288981) (lf 1008900880974069804) (lf 6510288981) (lf 6510288981)) (node (lf 16309182643) (lf 134152231018612) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 2483200005) (lf 115457101795695841518534718) (lf 9076626821371245559816) (lf 2483200005)) (node (lf 1044936280432230536) (lf 774708756574732316) (lf 1099005864239333480) (lf 1044936280432230536)) (node (lf 12027736550504451858438) (lf 123157382692916) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 12986944728738600517712) (lf 8855392024062220468288) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112711552835723) (lf 3277077) (lf 7969660050658608447502) (lf 112711552835723)) (node (lf 12953460911) (lf 1144021519950659638) (lf 12953460911) (lf 12953460911)) (node (lf 130306960629901) (lf 774704903049543708) (lf 130306960629901) (lf 130306960629901)) (node (lf 9076870068535266164902) (lf 1130494775062216712) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 810733704834072708) (lf 3211591) (lf 6124994653782087483412) (lf 810733704834072708)) (node (lf 93696104730989123407855638) (lf 16107044880) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 918821190637289502) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203907735787) (lf 1130538756333289492) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12886196380) (lf 3391869) (lf 972874287541846052) (lf 12886196380)) (node (lf 4094074909) (lf 1144037459110920208) (lf 4094074909) (lf 4094074909)) (node (lf 761883) (lf 7896026214343152943150) (lf 761883) (lf 761883)) (node (lf 1135041812513980628) (lf 1044943975603830854) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 2617368583) (lf 8523751521) (lf 8781695088973470040072) (lf 2617368583)) (node (lf 11068532865973856059428) (lf 1134996726765027356) (lf 9076861034940148318264) (lf 11068532865973856059428)) (node (lf 44535120453641) (lf 12885540928) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876131) (lf 8855446071655795523656) (lf 1876131) (lf 1876131))) (node (node (lf 43433863536651) (lf 3260709) (lf 7674584203072756809742) (lf 43433863536651)) (node (lf 16308936883) (lf 109964249645128) (lf 16308936883) (lf 16308936883)) (node (lf 100948774286038799349235726) (lf 7527172387765978988572) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726059) (lf 1098963530357309448) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615985488007) (lf 3211601) (lf 8707800032884510294036) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 819749693805658128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254295) (lf 8855446048566051340318) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129856946257) (lf 138000521789476) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10773348927598900822020) (lf 94568939094032) (lf 8560226089090658467876) (lf 10773348927598900822020)) (node (lf 1564735) (lf 131951865233436) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 1008901980485697582) (lf 1728715) (lf 1728715)) (node (lf 140204310323415) (lf 1130531064315183192) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1122313) (lf 3195139) (lf 7674584201973245181964) (lf 1122313)) (node (lf 6936768500368374268044) (lf 783720904101576748) (lf 8781623070961850581072) (lf 6936768500368374268044)) (node (lf 119310502125705) (lf 116561923440716) (lf 119310502125705) (lf 119310502125705)) (node (lf 893029) (lf 9298239989218691383372) (lf 893029) (lf 893029))) (node (node (lf 44531361882121) (lf 3457327) (lf 1044931880103510030) (lf 44531361882121)) (node (lf 93091568025198314593337380) (lf 131954482479182) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750395921) (lf 8855446047466539712540) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104396091627) (lf 1130504670935449612) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1269907) (lf 3539291) (lf 7969741119849947774998) (lf 1269907)) (node (lf 516157) (lf 918833285130780688) (lf 516157) (lf 516157)) (node (lf 118211661586583) (lf 7527091331768779194412) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507057856689) (lf 1130534359494672422) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12282355879) (lf 138549404860432) (lf 7305739406784581795878) (lf 12282355879)) (node (lf 12819292319) (lf 139648580960286) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 8265096207105371308084) (lf 8389369885) (lf 8389369885)) (node (lf 7986815065) (lf 1130538762775740532) (lf 7986815065) (lf 7986815065)))))) (node (node (node (node (node (lf 155653) (lf 958521) (lf 7305550239107557474312) (lf 155653)) (node (lf 15503515783) (lf 13087506460) (lf 9076689888258703278118) (lf 15503515783)) (node (lf 1581121) (lf 109962706092076) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 7896107283534492270646) (lf 14832804045) (lf 14832804045))) (node (node (lf 1188989884648439812) (lf 3318163) (lf 891809492638416908) (lf 1188989884648439812)) (node (lf 8707709976289488437388) (lf 918841537910636588) (lf 9076843033735778336848) (lf 8707709976289488437388)) (node (lf 128107668906121) (lf 139651667968076) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443580645) (lf 1080987063388209230) (lf 16443580645) (lf 16443580645))) (node (node (lf 1225023080250834952) (lf 3424565) (lf 7305739393590442262542) (lf 1225023080250834952)) (node (lf 134702322573461) (lf 1080980471888609364) (lf 134702322573461) (lf 134702322573461)) (node (lf 101553901283135817486237712) (lf 7527046288075924013086) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 130307900154029) (lf 1044920335097200652) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10478164998020038606868) (lf 3490145) (lf 891809493309505558) (lf 10478164998020038606868)) (node (lf 516139) (lf 918834384642424848) (lf 516139) (lf 516139)) (node (lf 9076798002144061571270) (lf 7896071249239915102252) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1085498367919390896) (lf 108863463579718) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1597579) (lf 2072701) (lf 828759097586679816) (lf 1597579)) (node (lf 12416491657) (lf 15033720928) (lf 972891880533196880) (lf 12416491657)) (node (lf 1459221260487163908) (lf 117659421818926) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 6375989279) (lf 918839882334961728) (lf 6375989279) (lf 6375989279))) (node (node (lf 7453250302387237781643) (lf 3244301) (lf 8707800028486463782924) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 1135002774548742190) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241787981) (lf 131956428636256) (lf 6241787981) (lf 6241787981)) (node (lf 108203214782563847118569510) (lf 9372081028500401651824) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 46732801187861) (lf 3440961) (lf 9076734911060837531662) (lf 46732801187861)) (node (lf 31339772796967) (lf 11543085072) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309199059) (lf 9297978755151535980574) (lf 16309199059) (lf 16309199059)) (node (lf 9298240007367613317292) (lf 1130517865209397262) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10551960982613777399822) (lf 3375473) (lf 8560262110191096102934) (lf 10551960982613777399822)) (node (lf 2056371) (lf 1080976068271767568) (lf 2056371) (lf 2056371)) (node (lf 119311441764553) (lf 9371909854331165917228) (lf 119311441764553) (lf 119311441764553)) (node (lf 8389566517) (lf 1130517868027969592) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 11074084997) (lf 1148555360443547838) (lf 9002902895471056437256) (lf 11074084997)) (node (lf 11611234443) (lf 878307490923020316) (lf 7969885253729721565240) (lf 11611234443)) (node (lf 963880284776317062) (lf 109963377180726) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15101305049) (lf 9298167925027583557696) (lf 15101305049) (lf 15101305049))) (node (node (lf 774704907278172292) (lf 3440925) (lf 792716007318929422) (lf 774704907278172292)) (node (lf 132504104607917) (lf 107215269249088) (lf 132504104607917) (lf 132504104607917)) (node (lf 1062970472097464460) (lf 9297942725255005323292) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175145191) (lf 891797947497889800) (lf 16175145191) (lf 16175145191))) (node (node (lf 954862087519248516) (lf 3391821) (lf 7969732111551181389844) (lf 954862087519248516)) (node (lf 105015777091751) (lf 900805692213133328) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704738771093) (lf 963857187447881758) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203773485231) (lf 1130504671606538262) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 15033958556) (lf 3359103) (lf 1107982276363206692) (lf 15033958556)) (node (lf 12953559221) (lf 94568469331996) (lf 12953559221) (lf 12953559221)) (node (lf 679963) (lf 7527136368864564609070) (lf 679963) (lf 679963)) (node (lf 2023543) (lf 1098987171132375110) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9597689991) (lf 1024065) (lf 6051171644292049518604) (lf 9597689991)) (node (lf 97318390292621) (lf 878297595452440606) (lf 9002947965552190685254) (lf 97318390292621)) (node (lf 5436416009) (lf 138551351017536) (lf 5436416009) (lf 5436416009)) (node (lf 1990891) (lf 9372081006510169096264) (lf 1990891) (lf 1990891))) (node (node (lf 96217938911371) (lf 3227943) (lf 6789149494732342476814) (lf 96217938911371)) (node (lf 1482805) (lf 1144024269602144328) (lf 1482805) (lf 1482805)) (node (lf 44535523156041) (lf 8265060165114212745244) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941613) (lf 1130484879725854732) (lf 1941613) (lf 1941613))) (node (node (lf 963870386419851410) (lf 3539285) (lf 6125057705276382412822) (lf 963870386419851410)) (node (lf 1515577) (lf 1080958476085461008) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 9372080983420424912926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129722695761) (lf 96768164585510) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15369412773) (lf 109955994902544) (lf 8560262117887677497380) (lf 15369412773)) (node (lf 4228309039) (lf 98966650126366) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956932425629850) (lf 8855401021365870575662) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1144050111280365750) (lf 1130537662458789992) (lf 1144050111280365750) (lf 1144050111280365750))))) (node (node (node (node (lf 9518673074317735018500) (lf 860249) (lf 8707502788712033533960) (lf 9518673074317735018500)) (node (lf 12416508069) (lf 13087653934) (lf 9002983976757023670310) (lf 12416508069)) (node (lf 12953559225) (lf 117659287601196) (lf 12953559225) (lf 12953559225)) (node (lf 14832738461) (lf 963870381587415094) (lf 14832738461) (lf 14832738461))) (node (node (lf 13490004101) (lf 3449251) (lf 1071953477733564428) (lf 13490004101)) (node (lf 11142112669538808283150) (lf 1135001675037114412) (lf 8707908156658962727000) (lf 11142112669538808283150)) (node (lf 1044953874296258696) (lf 16107044942) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16443547813) (lf 9371909876321398472788) (lf 16443547813) (lf 16443547813))) (node (node (lf 5570207763) (lf 3424567) (lf 8781478919489890746382) (lf 5570207763)) (node (lf 101716973625493) (lf 1080987068958376032) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556937) (lf 7084333437505344225310) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104396091597) (lf 1071941932861472780) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12684861589) (lf 3195235) (lf 1071953478404653078) (lf 12684861589)) (node (lf 94905178124558540946620442) (lf 918839882200645648) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076798002144061472918) (lf 8855337969871575646252) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986913395) (lf 118759068229720) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1089541) (lf 1139548161054703836) (lf 1044931879700856840) (lf 1089541)) (node (lf 15637881009) (lf 16107724912) (lf 1098992670099800144) (lf 15637881009)) (node (lf 56630687899719) (lf 139649654702126) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101321375) (lf 9298077853035035983936) (lf 15101321375) (lf 15101321375))) (node (node (lf 42333143965709) (lf 3375377) (lf 8781695091172493295628) (lf 42333143965709)) (node (lf 8781442908838841073806) (lf 1008905279020367907) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7315496973) (lf 139654083887216) (lf 7315496973) (lf 7315496973)) (node (lf 15638257831) (lf 698134917183275016) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516339626131) (lf 3178821) (lf 9076770939857856561166) (lf 99516339626131)) (node (lf 31339772698647) (lf 12885426192) (lf 31339772698647) (lf 31339772698647)) (node (lf 8929188018558074372242) (lf 7896071241543333707806) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826572574767) (lf 1071941932995690510) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12819095695) (lf 3424627) (lf 7305658340891777351716) (lf 12819095695)) (node (lf 9224227824150015983770) (lf 131948912164880) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 119311374647496) (lf 9298239971626505338924) (lf 119311374647496) (lf 119311374647496)) (node (lf 139104664576213) (lf 1130534360702631992) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 738671712145571973) (lf 1040509) (lf 8707800026287440527368) (lf 738671712145571973)) (node (lf 8633859947400709554314) (lf 107212853329948) (lf 7969930289725995352120) (lf 8633859947400709554314)) (node (lf 1646665) (lf 117659958689846) (lf 1646665) (lf 1646665)) (node (lf 843877) (lf 9372081002112122585152) (lf 843877) (lf 843877))) (node (node (lf 7527046286980775231620) (lf 3359007) (lf 7969669057857863204878) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 1080969474624847936) (lf 3691421747) (lf 3691421747)) (node (lf 44535523106831) (lf 8264961085922410414108) (lf 44535523106831) (lf 44535523106831)) (node (lf 15638241481) (lf 972862740790706184) (lf 15638241481) (lf 15638241481))) (node (node (lf 47832446984211) (lf 3359055) (lf 972874286468104212) (lf 47832446984211)) (node (lf 135802102669463) (lf 1134992876326060048) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098997070630109332) (lf 1144001175227056158) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1080995317913796782) (lf 1130531059885998102) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1368227) (lf 3506559) (lf 8560118002699601379364) (lf 1368227)) (node (lf 12685058221) (lf 105563585773596) (lf 12685058221) (lf 12685058221)) (node (lf 1810635) (lf 8855301942174068244526) (lf 1810635) (lf 1810635)) (node (lf 7986798647) (lf 1044949473161969744) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 10134610055) (lf 925793) (lf 7674512144379207122956) (lf 10134610055)) (node (lf 130303739125901) (lf 89620801503262) (lf 9002983994349209714758) (lf 130303739125901)) (node (lf 48933703852041) (lf 116561655005256) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990819) (lf 1135019264605536332) (lf 1990819) (lf 1990819))) (node (node (lf 95667109314694) (lf 3375405) (lf 8560036925811680657422) (lf 95667109314694)) (node (lf 64324987412517) (lf 1008918479804039244) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843434569) (lf 1008892084881047580) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722466349) (lf 747682759690207244) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1269787) (lf 3490135) (lf 7674584207470803320854) (lf 1269787)) (node (lf 4362543157) (lf 954858784151683088) (lf 4362543157) (lf 4362543157)) (node (lf 119311441748167) (lf 8264925065921484406828) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192107241) (lf 1130512369261789222) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1368103) (lf 112163272884240) (lf 828759099599945766) (lf 1368103)) (node (lf 8523341871) (lf 112160789856286) (lf 8523341871) (lf 8523341871)) (node (lf 8389402717) (lf 9372080992216517935150) (lf 8389402717) (lf 8389402717)) (node (lf 9372058511608756486326) (lf 1130534364192292972) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1335429) (lf 13872483031964266987576) (lf 792723703497785352) (lf 1335429)) (node (lf 11879637129) (lf 13087801408) (lf 972878686393663544) (lf 11879637129)) (node (lf 1630403) (lf 139649520484396) (lf 1630403) (lf 1630403)) (node (lf 6510338135) (lf 9371909859828724056118) (lf 6510338135) (lf 6510338135))) (node (node (lf 5033287691) (lf 3383707) (lf 7674674273965792755724) (lf 5033287691)) (node (lf 97318524510375) (lf 900827139535339566) (lf 9076861061328427384936) (lf 97318524510375)) (node (lf 7181295691) (lf 123159530176596) (lf 7181295691) (lf 7181295691)) (node (lf 7047274567) (lf 9372081013107238862932) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161191059) (lf 3391803) (lf 7969885230639977381902) (lf 14161191059)) (node (lf 134702322458773) (lf 1135039058432458864) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159329734856) (lf 8855220868584682405918) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127590573) (lf 1130538755796418572) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 121506572181645) (lf 3178857) (lf 7674674279463350894614) (lf 121506572181645)) (node (lf 1548443) (lf 1080969471201902608) (lf 1548443) (lf 1548443)) (node (lf 53332287348809) (lf 8265060173910305767468) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443662515) (lf 129754184507500) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 73733) (lf 9335178535360133824700) (lf 7305739390291907379208) (lf 73733)) (node (lf 1044936280432230564) (lf 17047249022) (lf 1071975470382039128) (lf 1044936280432230564)) (node (lf 12027736550504854519879) (lf 112162266251316) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1843297) (lf 1080969471202017344) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017453136196747268) (lf 3522833) (lf 792714907807285262) (lf 81000834017453136196747268)) (node (lf 11879702701) (lf 900827140072210486) (lf 11879702701) (lf 11879702701)) (node (lf 130305886871693) (lf 8264852999531353325596) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781959) (lf 1130485978969063432) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108525670533) (lf 3293509) (lf 9076842997451894620174) (lf 117108525670533)) (node (lf 65424633159703) (lf 14227767312) (lf 65424633159703) (lf 65424633159703)) (node (lf 7852466261) (lf 8855337962174994251806) (lf 7852466261) (lf 7852466261)) (node (lf 69826438094895) (lf 1130504671472320532) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 15100797085) (lf 3187075) (lf 828759099465728036) (lf 15100797085)) (node (lf 4362575901) (lf 1135023662652096528) (lf 4362575901) (lf 4362575901)) (node (lf 761939) (lf 8264952088618760306734) (lf 761939) (lf 761939)) (node (lf 139104664461493) (lf 1130517868967493702) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2617319431) (lf 1040497) (lf 8707836055084459556872) (lf 2617319431)) (node (lf 33538124849165) (lf 1008913529384468508) (lf 9002947957855609290808) (lf 33538124849165)) (node (lf 4899528713) (lf 139650191573046) (lf 4899528713) (lf 4899528713)) (node (lf 1925349) (lf 8855392028460266979400) (lf 1925349) (lf 1925349))) (node (node (lf 25840603766799) (lf 3490079) (lf 792723703900438542) (lf 25840603766799)) (node (lf 7717969971) (lf 1144019869408149568) (lf 7717969971) (lf 7717969971)) (node (lf 52232104501263) (lf 7896071240443822080028) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449976939) (lf 1062934733338279944) (lf 7449976939) (lf 7449976939))) (node (node (lf 10256777044239291965446) (lf 3490127) (lf 7674737328758622568468) (lf 10256777044239291965446)) (node (lf 105015642742935) (lf 1134993975837704208) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106587207) (lf 8855401012569777553438) (lf 48934106587207) (lf 48934106587207)) (node (lf 1974385) (lf 1130537656955863062) (lf 1974385) (lf 1974385))) (node (node (lf 29140078338053) (lf 1597456) (lf 7674737337554715590692) (lf 29140078338053)) (node (lf 16980091053) (lf 116558702215196) (lf 16980091053) (lf 16980091053)) (node (lf 1827019) (lf 8855337970971087274030) (lf 1827019) (lf 1827019)) (node (lf 140204310421719) (lf 1071971070926241872) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13355901063) (lf 14167666970339222224960) (lf 792723703766220812) (lf 13355901063)) (node (lf 130304007577741) (lf 1135014319085289502) (lf 9076861042636729712710) (lf 130304007577741)) (node (lf 128107132035271) (lf 138551887888456) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852597349) (lf 8855446073854818779212) (lf 7852597349) (lf 7852597349))) (node (node (lf 9346855575561) (lf 3359023) (lf 891809492772634638) (lf 9346855575561)) (node (lf 33538661720085) (lf 1144026466477916236) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843434513) (lf 8265096193911231774748) (lf 62127843434513) (lf 62127843434513)) (node (lf 110016824881924623630630988) (lf 138000521592844) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 221195) (lf 3391835) (lf 6789149499130388987926) (lf 221195)) (node (lf 12953526455) (lf 1144009971319816208) (lf 12953526455) (lf 12953526455)) (node (lf 119311441649815) (lf 7822230229749414133804) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192074417) (lf 1044926383417786406) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10847144907794593103878) (lf 123156241842192) (lf 1044931881714122790) (lf 10847144907794593103878)) (node (lf 12953575583) (lf 123155906297886) (lf 12953575583) (lf 12953575583)) (node (lf 6241820701) (lf 918833285265195060) (lf 6241820701) (lf 6241820701)) (node (lf 974953) (lf 1108015258960576620) (lf 974953) (lf 974953))))) (node (node (node (node (lf 1335431) (lf 2072827) (lf 6789149491433807593480) (lf 1335431)) (node (lf 15637733513) (lf 1335374) (lf 972886382975057990) (lf 15637733513)) (node (lf 6778691661) (lf 109962840309806) (lf 6778691661) (lf 6778691661)) (node (lf 6376054863) (lf 900825483825446976) (lf 6376054863) (lf 6376054863))) (node (node (lf 13624254603) (lf 3293449) (lf 8560181039900245147660) (lf 13624254603)) (node (lf 131404458762415) (lf 1008901980485435427) (lf 131404458762415) (lf 131404458762415)) (node (lf 1053954476615417994) (lf 123159664394326) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927719) (lf 9372026971011221946454) (lf 7449927719) (lf 7449927719))) (node (node (lf 1220629) (lf 3522875) (lf 8560226076996030562318) (lf 1220629)) (node (lf 9002839869819446395028) (lf 1144052854756982908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1080987069898653896) (lf 7822230222052832739358) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9298240007368016167084) (lf 1130504671069667342) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 52228882882575) (lf 3244397) (lf 8560181045397803286550) (lf 52228882882575)) (node (lf 1564827) (lf 109956397858832) (lf 1564827) (lf 1564827)) (node (lf 5973385289) (lf 1135001672419491884) (lf 5973385289) (lf 5973385289)) (node (lf 9224480056519836713138) (lf 138005085290612) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 172037) (lf 140204310388959) (lf 7674737322161552801800) (lf 172037)) (node (lf 1044936280432214152) (lf 878296495806578716) (lf 1108013063494090856) (lf 1044936280432214152)) (node (lf 12027736550504854511622) (lf 131953475846196) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 123710025179345) (lf 9298113881832055013440) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 95118293049477) (lf 3162391) (lf 8559955861018387841038) (lf 95118293049477)) (node (lf 16174686383) (lf 900825489529700416) (lf 16174686383) (lf 16174686383)) (node (lf 1062970472298815690) (lf 7895981168451274506268) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1908841) (lf 96767426232328) (lf 1908841) (lf 1908841))) (node (node (lf 954848892909928580) (lf 3227975) (lf 792716007721582612) (lf 954848892909928580)) (node (lf 93696104703966975552176150) (lf 16912449552) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704738771155) (lf 8265060166213724373022) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507192090799) (lf 747682760361295894) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 15033680028) (lf 3416479) (lf 1044931881579905060) (lf 15033680028)) (node (lf 8389107765) (lf 1135039055815114768) (lf 8389107765) (lf 8389107765)) (node (lf 778323) (lf 8264961095818015064110) (lf 778323) (lf 778323)) (node (lf 1135041812513980596) (lf 1130531063107223622) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4764852231) (lf 8523751489) (lf 9003056017858387312648) (lf 4764852231)) (node (lf 11068532857727317475340) (lf 1135014318951071772) (lf 7969930297422576746566) (lf 11068532857727317475340)) (node (lf 48933166964745) (lf 116561118134336) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925351) (lf 9298167929425630068808) (lf 1925351) (lf 1925351))) (node (node (lf 43433863667727) (lf 3309861) (lf 7969732108252646506510) (lf 43433863667727)) (node (lf 12282388627) (lf 963880284506996808) (lf 12282388627) (lf 12282388627)) (node (lf 100949364581849158054887438) (lf 7822320292945868685340) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040943819) (lf 1107970729612066824) (lf 16040943819) (lf 16040943819))) (node (node (lf 118208171532423) (lf 3244369) (lf 8560262109091584475156) (lf 118208171532423)) (node (lf 9076653869361651925158) (lf 900814488306286608) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 47834326425623) (lf 9298167906335885885470) (lf 47834326425623) (lf 47834326425623)) (node (lf 7584211049) (lf 828752501791981604) (lf 7584211049) (lf 7584211049))) (node (node (lf 12148121765) (lf 107213926793232) (lf 8707800041680603316260) (lf 12148121765)) (node (lf 4362592311) (lf 138548935098396) (lf 4362592311) (lf 4362592311)) (node (lf 2056403) (lf 1080959575597367342) (lf 2056403) (lf 2056403)) (node (lf 140204310323383) (lf 1062968269717995608) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 40133315338247) (lf 3219847) (lf 7969732107153134878732) (lf 40133315338247)) (node (lf 8707709976289488486564) (lf 810742501865848876) (lf 9076770976141740277840) (lf 8707709976289488486564)) (node (lf 128106595147913) (lf 117661435084876) (lf 128106595147913) (lf 128106595147913)) (node (lf 958565) (lf 1135023662652096590) (lf 958565) (lf 958565))) (node (node (lf 1224988445433233416) (lf 3506479) (lf 1062946278613024782) (lf 1224988445433233416)) (node (lf 93091568025198314593337364) (lf 138549404860494) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843418129) (lf 9298167905236374257692) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057873101) (lf 891797947766325260) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1269899) (lf 3318163) (lf 8560036930209727168534) (lf 1269899)) (node (lf 499763) (lf 98961281417232) (lf 499763) (lf 499763)) (node (lf 135804116164759) (lf 8264961094718503436332) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507057660081) (lf 1130537658029604902) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11745419399) (lf 138551552344080) (lf 7969822193439333613606) (lf 11745419399)) (node (lf 17114325175) (lf 95669054717996) (lf 17114325175) (lf 17114325175)) (node (lf 15101305045) (lf 9371909858729212428340) (lf 15101305045) (lf 15101305045)) (node (lf 7986815033) (lf 792710509358055432) (lf 7986815033) (lf 7986815033)))))) (node (node (node (node (node (lf 90119) (lf 7852597337) (lf 7674485120582419595272) (lf 90119)) (node (lf 100617059360903) (lf 10940039198) (lf 8707800042780114944038) (lf 100617059360903)) (node (lf 1441187619047702584) (lf 112161729380396) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980353237) (lf 8855337975369133785142) (lf 16980353237) (lf 16980353237))) (node (node (lf 1188989885118226438) (lf 3326211) (lf 936845488912203788) (lf 1188989885118226438)) (node (lf 1433647) (lf 1008900885470511148) (lf 9003074071839315427408) (lf 1433647)) (node (lf 1044953874766045382) (lf 14227767374) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15638241445) (lf 1135030259721961550) (lf 15638241445) (lf 15638241445))) (node (node (lf 1204243) (lf 3522869) (lf 7674674275065304383502) (lf 1204243)) (node (lf 103916265447589) (lf 1135023665269669972) (lf 103916265447589) (lf 103916265447589)) (node (lf 101553901350691461298487312) (lf 8264916051025648255006) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 139104396091621) (lf 1130531059214909452) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10478164998020038606860) (lf 3514795) (lf 936845489583292438) (lf 10478164998020038606860)) (node (lf 516123) (lf 100060793061392) (lf 516123) (lf 516123)) (node (lf 8191327264458147414166) (lf 8265006130714777223212) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085498367650955440) (lf 138001998282822) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1335443) (lf 8389566573) (lf 891809492369981448) (lf 1335443)) (node (lf 15637880997) (lf 15033983072) (lf 1044949474571255888) (lf 15637880997)) (node (lf 1459221260487196676) (lf 123156980039726) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 8523603999) (lf 7822338327135587500096) (lf 8523603999) (lf 8523603999))) (node (node (lf 1155085) (lf 3162383) (lf 9076734909961325903884) (lf 1155085)) (node (lf 131403384938639) (lf 1144009973803499566) (lf 131403384938639) (lf 131403384938639)) (node (lf 7315529805) (lf 138553498501216) (lf 7315529805) (lf 7315529805)) (node (lf 16040927463) (lf 11812429947) (lf 16040927463) (lf 16040927463))) (node (node (lf 10182836931262867980292) (lf 3473729) (lf 8560262105793049591822) (lf 10182836931262867980292)) (node (lf 31339772796951) (lf 11677319184) (lf 31339772796951) (lf 31339772796951)) (node (lf 16309215443) (lf 7379562407478526738462) (lf 16309215443) (lf 16309215443)) (node (lf 1957999) (lf 972862741193359374) (lf 1957999) (lf 1957999))) (node (node (lf 86441664369572064459407374) (lf 3482023) (lf 9076861016248450646038) (lf 86441664369572064459407374)) (node (lf 1400987) (lf 1135019264605519888) (lf 1400987) (lf 1400987)) (node (lf 123709622509769) (lf 8855446056262632734764) (lf 123709622509769) (lf 123709622509769)) (node (lf 7852564533) (lf 1130531062167699512) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 10000375941) (lf 1148555359906676926) (lf 9076689871766028861448) (lf 10000375941)) (node (lf 15772000427) (lf 900827138327379996) (lf 8560181064089500958776) (lf 15772000427)) (node (lf 1035937878814244998) (lf 112162400469046) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15101305041) (lf 9371954901322555981888) (lf 15101305041) (lf 15101305041))) (node (node (lf 918820095354028164) (lf 3473693) (lf 6789077437138304417806) (lf 918820095354028164)) (node (lf 16174817457) (lf 954868685058244672) (lf 16174817457) (lf 16174817457)) (node (lf 1062970472298815628) (lf 7822230220953321111580) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 15638257865) (lf 1130512367248523272) (lf 15638257865) (lf 15638257865))) (node (node (lf 1237015) (lf 3457357) (lf 8560027921910960783380) (lf 1237015)) (node (lf 135802505339063) (lf 918820090991050768) (lf 135802505339063) (lf 135802505339063)) (node (lf 134705007206549) (lf 1008893184392675358) (lf 134705007206549) (lf 134705007206549)) (node (lf 140203773452463) (lf 891797948437413910) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 303139) (lf 3383707) (lf 7305739405685070168100) (lf 303139)) (node (lf 12953559213) (lf 95667980976156) (lf 12953559213) (lf 12953559213)) (node (lf 104576584825608356753915930) (lf 864786791201767470) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7986896951) (lf 1130537660177088582) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 10134560903) (lf 8389533793) (lf 792711609138135052) (lf 10134560903)) (node (lf 130304007577771) (lf 900809546275553310) (lf 9076734941847163109446) (lf 130304007577771)) (node (lf 7047159881) (lf 139650862661696) (lf 7047159881) (lf 7047159881)) (node (lf 1925315) (lf 963882476215320652) (lf 1925315) (lf 1925315))) (node (node (lf 96217938911367) (lf 3260711) (lf 7305658328797149446158) (lf 96217938911367)) (node (lf 31339638579237) (lf 112161125417036) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750412365) (lf 8855355975473992138780) (lf 53331750412365) (lf 53331750412365)) (node (lf 68726792478765) (lf 698140415009931276) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 963870385950048390) (lf 3359063) (lf 792723704437309462) (lf 963870385950048390)) (node (lf 35737953558581) (lf 1135001672419213328) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511405016791359471638) (lf 7379481350381815316524) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7584194641) (lf 138000521805862) (lf 7584194641) (lf 7584194641))) (node (node (lf 99517413499013) (lf 109962102112272) (lf 9076770951952484466724) (lf 99517413499013)) (node (lf 4228309023) (lf 100066161770526) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 8855446057362144362542) (lf 1810525) (lf 1810525)) (node (lf 1144050111280234678) (lf 1108013062084804712) (lf 1144050111280234678) (lf 1144050111280234678))))) (node (node (node (node (lf 1106053) (lf 860217) (lf 9076437670186895654920) (lf 1106053)) (node (lf 11208532105) (lf 12080930868) (lf 9076861025044543668262) (lf 11208532105)) (node (lf 12953559217) (lf 123156845821996) (lf 12953559217) (lf 12953559217)) (node (lf 16980353181) (lf 1008906378532208694) (lf 16980353181) (lf 16980353181))) (node (node (lf 109960357789828) (lf 3482023) (lf 1098975075497836556) (lf 109960357789828)) (node (lf 11142328842320922066958) (lf 1135014320024813612) (lf 9003056061838852423768) (lf 11142328842320922066958)) (node (lf 1044953874766045320) (lf 16912449614) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1099008067021611172) (lf 8855446078252865290324) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 82814444134824463330082835) (lf 3506487) (lf 9002839848374808018958) (lf 82814444134824463330082835)) (node (lf 134702591025317) (lf 1135030262339436640) (lf 134702591025317) (lf 134702591025317)) (node (lf 132505178579145) (lf 7527055295275178770462) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104396091565) (lf 1130534357749841932) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14832345237) (lf 3309923) (lf 1098975076168925206) (lf 14832345237)) (node (lf 1564861) (lf 105558351282192) (lf 1564861) (lf 1564861)) (node (lf 9076798001593970114710) (lf 9371846803936382615596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 111830139851395719213236274) (lf 138003206242392) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 872488965) (lf 1139548161054703804) (lf 1062946278210371592) (lf 872488965)) (node (lf 15637815433) (lf 16912769148) (lf 1107999869354557520) (lf 15637815433)) (node (lf 47833655336967) (lf 100067638165556) (lf 47833655336967) (lf 47833655336967)) (node (lf 17114587351) (lf 9371864829330008408128) (lf 17114587351) (lf 17114587351))) (node (node (lf 42334217707533) (lf 3408145) (lf 8781713105571002810380) (lf 42334217707533)) (node (lf 8781505959783715651726) (lf 1008905283517022260) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947084) (lf 139654889193596) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577847527) (lf 698136016694919176) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108525670547) (lf 3195205) (lf 8707908115977032499214) (lf 117108525670547)) (node (lf 65424767508519) (lf 13422362640) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 8855301933377975222302) (lf 1744981) (lf 1744981)) (node (lf 62129856700463) (lf 1130534357884059662) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14966579343) (lf 3252619) (lf 7674593222366639472676) (lf 14966579343)) (node (lf 1548349) (lf 138546787237904) (lf 1548349) (lf 1548349)) (node (lf 123159866687688) (lf 9372026947921477763116) (lf 123159866687688) (lf 123159866687688)) (node (lf 139104664576181) (lf 1130537659237564472) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1105927) (lf 8523849841) (lf 9002947931467330224136) (lf 1105927)) (node (lf 1417261) (lf 954870333855924252) (lf 8560226100085774745656) (lf 1417261)) (node (lf 5436416071) (lf 123157516910646) (lf 5436416071) (lf 5436416071)) (node (lf 827427) (lf 7822338331533634011208) (lf 827427) (lf 827427))) (node (node (lf 918828892453707908) (lf 3408159) (lf 8559964868217642598414) (lf 918828892453707908)) (node (lf 3557187603) (lf 1080971125838446656) (lf 3557187603) (lf 3557187603)) (node (lf 61028331806735) (lf 9297978754052024352796) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175145161) (lf 1130522262853320712) (lf 16175145161) (lf 16175145161))) (node (node (lf 47832447049751) (lf 3408207) (lf 1098975076034707476) (lf 47832447049751)) (node (lf 100617327796375) (lf 864777994168942608) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364884) (lf 8265096195010743402526) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1144046262788374702) (lf 1062934734277804054) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1400995) (lf 3211649) (lf 8707691955289546227748) (lf 1400995)) (node (lf 12685058205) (lf 109961632350236) (lf 12685058205) (lf 12685058205)) (node (lf 2056413) (lf 9298023799943902789678) (lf 2056413) (lf 2056413)) (node (lf 7986667575) (lf 1130531063778312272) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11208351879) (lf 925761) (lf 9002677717688710758412) (lf 11208351879)) (node (lf 97318390243469) (lf 107212987547678) (lf 9076770970644182138950) (lf 97318390243469)) (node (lf 57729796874249) (lf 117661166649416) (lf 57729796874249) (lf 57729796874249)) (node (lf 8929278100447367282850) (lf 1144026463994495052) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95668115988618) (lf 3391789) (lf 9002758783581515202574) (lf 95668115988618)) (node (lf 31339638464533) (lf 1080976071694614604) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523123217) (lf 1080949679992717340) (lf 44535523123217) (lf 44535523123217)) (node (lf 68726792429645) (lf 96766418706444) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 237595) (lf 3211609) (lf 8560027923010472411158) (lf 237595)) (node (lf 1405158271937331252) (lf 1008901980485435408) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 135804250415315) (lf 9297942734051098345516) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507192107217) (lf 936839992360697894) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 30239724199943) (lf 10939383824) (lf 891809494383247398) (lf 30239724199943)) (node (lf 8523341855) (lf 10603839518) (lf 8523341855) (lf 8523341855)) (node (lf 6510321693) (lf 8264961099116549947444) (lf 6510321693) (lf 6510321693)) (node (lf 974965) (lf 1099008061853302892) (lf 974965) (lf 974965))))) (node (node (node (node (lf 1597573) (lf 1024123) (lf 7305649318299359805448) (lf 1597573)) (node (lf 15637815463) (lf 13423108168) (lf 1062950678941237304) (lf 15637815463)) (node (lf 1663171) (lf 98967723868206) (lf 1663171) (lf 1663171)) (node (lf 6510338127) (lf 8855446061760190873654) (lf 6510338127) (lf 6510338127))) (node (node (lf 80396297311661228071944203) (lf 3178761) (lf 8560117989505461846028) (lf 80396297311661228071944203)) (node (lf 105015240155303) (lf 918829992434565166) (lf 9076870070726705397868) (lf 105015240155303)) (node (lf 5302214667) (lf 131955623329876) (lf 5302214667) (lf 5302214667)) (node (lf 7047274535) (lf 8855446079352376918102) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013723795) (lf 3440955) (lf 8560181040999756775438) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 1135039060579942512) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 131955422757064) (lf 9297942726354516951070) (lf 131955422757064) (lf 131955422757064)) (node (lf 130307497500845) (lf 675618017685717006) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 8117414155484147122316) (lf 3211625) (lf 7969822184643240591382) (lf 8117414155484147122316)) (node (lf 2056381) (lf 1135012667535654928) (lf 2056381) (lf 2056381)) (node (lf 6510288983) (lf 8855355984270085161004) (lf 6510288983) (lf 6510288983)) (node (lf 16577880275) (lf 138004548419692) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2483134469) (lf 2089087) (lf 7674674271766769500168) (lf 2483134469)) (node (lf 1044931881714614408) (lf 734173611149213724) (lf 1098997068146311256) (lf 1044931881714614408)) (node (lf 12027664488512367419398) (lf 12080234548) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 6510321745) (lf 1135012667535769664) (lf 6510321745) (lf 6510321745))) (node (node (lf 95118293049483) (lf 3358995) (lf 7305577264003856629774) (lf 95118293049483)) (node (lf 106114751783085) (lf 963877534855512118) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510062301325) (lf 7379472334386467536924) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577781927) (lf 738675560167014408) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136348821) (lf 3342661) (lf 8781713106670514438158) (lf 117110136348821)) (node (lf 93694038668630720082395158) (lf 14362001424) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973385237) (lf 9298059819944828796958) (lf 5973385237) (lf 5973385237)) (node (lf 110621361578709332567834670) (lf 1130512368053829652) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 15101075615) (lf 3219847) (lf 891809494249029668) (lf 15101075615)) (node (lf 8389140541) (lf 1144030862041055248) (lf 8389140541) (lf 8389140541)) (node (lf 761931) (lf 7379517380278345973806) (lf 761931) (lf 761931)) (node (lf 139104664330421) (lf 972886381565771846) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4764803079) (lf 1040481) (lf 9002983960264349253640) (lf 4764803079)) (node (lf 59926403915789) (lf 1080953531236483100) (lf 9076734934150581715000) (lf 59926403915789)) (node (lf 48933703852103) (lf 109964048269376) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990885) (lf 9298113886230101524552) (lf 1990885) (lf 1990885))) (node (node (lf 43432789811215) (lf 3178789) (lf 6789140487533087719438) (lf 43432789811215)) (node (lf 12282405043) (lf 1144021520621748288) (lf 12282405043) (lf 12282405043)) (node (lf 61028197523471) (lf 9298023790048298139676) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040960235) (lf 1130533257969762312) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615985488019) (lf 3539279) (lf 8560181044298291658772) (lf 100615985488019)) (node (lf 135802505322663) (lf 1144001175226662928) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254343) (lf 9298122870339612098590) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856946281) (lf 1130538756467507222) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 55528894341157) (lf 107212852920336) (lf 8560181053094384680996) (lf 55528894341157)) (node (lf 16980091037) (lf 117658213859356) (lf 16980091037) (lf 16980091037)) (node (lf 2056415) (lf 8265060175009817395246) (lf 2056415) (lf 2056415)) (node (lf 140204310421687) (lf 1130534362313244752) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13356032135) (lf 3162371) (lf 6789140486433576091660) (lf 13356032135)) (node (lf 130304812884133) (lf 1144003926154002462) (lf 8560262142076933308496) (lf 130304812884133)) (node (lf 114912455614601) (lf 139651399532616) (lf 114912455614601) (lf 114912455614601)) (node (lf 860261) (lf 9298167931624653324364) (lf 860261) (lf 860261))) (node (node (lf 44531361898509) (lf 3408175) (lf 936845489046421518) (lf 44531361898509)) (node (lf 64324987297813) (lf 1144026468625399884) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535388905489) (lf 8855401011470265925660) (lf 44535388905489) (lf 44535388905489)) (node (lf 110016382146554406048989228) (lf 828747552983023628) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1286299) (lf 3473755) (lf 7305658333195195957270) (lf 1286299)) (node (lf 12953526453) (lf 864790088797028368) (lf 12953526453) (lf 12953526453)) (node (lf 135804250415255) (lf 8264952087519248678956) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507191877809) (lf 1130531060959739942) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10847144912192639614982) (lf 131952334995472) (lf 1098975077242667046) (lf 10847144912192639614982)) (node (lf 17114341567) (lf 131951999451166) (lf 17114341567) (lf 17114341567)) (node (lf 8389369933) (lf 8265060178308352278580) (lf 8389369933) (lf 8389369933)) (node (lf 974937) (lf 1130538762238869612) (lf 974937) (lf 974937))))) (node (node (node (node (lf 1597575) (lf 2089211) (lf 7305658325498614562824) (lf 1597575)) (node (lf 12416589989) (lf 1597518) (lf 1044943977013116998) (lf 12416589989)) (node (lf 1459221260487196744) (lf 112161863598126) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 8523604055) (lf 8855337980866691924032) (lf 8523604055) (lf 8523604055))) (node (node (lf 11476787339) (lf 3326217) (lf 9076689873965052117004) (lf 11476787339)) (node (lf 131403519221903) (lf 1008901984982138926) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 131955757547606) (lf 1679437) (lf 1679437)) (node (lf 7986798663) (lf 9298240000213807661152) (lf 7986798663) (lf 7986798663))) (node (node (lf 29139004465171) (lf 3350935) (lf 8707800029585975410702) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 1144052856904466556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 8264952079822667284510) (lf 1728595) (lf 1728595)) (node (lf 8855504637150434525356) (lf 891797947900542990) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10551816850382935736334) (lf 3162479) (lf 9076689879462610255894) (lf 10551816850382935736334)) (node (lf 2056383) (lf 1080973869248479248) (lf 2056383) (lf 2056383)) (node (lf 6510288969) (lf 8265096202707324796972) (lf 6510288969) (lf 6510288969)) (node (lf 2007157) (lf 135251742646390) (lf 2007157) (lf 2007157)))) (node (node (node (lf 303109) (lf 140204310388927) (lf 7969885227341442498568) (lf 303109)) (node (lf 1400875) (lf 783715955829489692) (lf 1099008063262589036) (lf 1400875)) (node (lf 118210990497927) (lf 138550545711156) (lf 118210990497927) (lf 118210990497927)) (node (lf 15101321433) (lf 9371900858127027437632) (lf 15101321433) (lf 15101321433))) (node (node (lf 112710479093893) (lf 3277079) (lf 9002677718788222386190) (lf 112710479093893)) (node (lf 132504104607919) (lf 918839888039215168) (lf 132504104607919) (lf 132504104607919)) (node (lf 990906280989769868) (lf 8264916049926136627228) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7584161865) (lf 138000521560072) (lf 7584161865) (lf 7584161865))) (node (node (lf 954862087519248530) (lf 3260743) (lf 792723704303091732) (lf 954862087519248530)) (node (lf 93696104730988573316399126) (lf 17046683664) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311307530389) (lf 8855355976573503766558) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203907735783) (lf 1130494776001740822) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 123158188507292) (lf 3473789) (lf 1062946280089419812) (lf 123158188507292)) (node (lf 4094009373) (lf 1144046255204073488) (lf 4094009373) (lf 4094009373)) (node (lf 778315) (lf 8855256906177794457646) (lf 778315) (lf 778315)) (node (lf 1135041812513849524) (lf 1062958374113345606) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 2617434119) (lf 8523620417) (lf 9076842994153359736840) (lf 2617434119)) (node (lf 11068532865973856059404) (lf 1144003926019784732) (lf 8560226107782356140102) (lf 11068532865973856059404)) (node (lf 57729259986953) (lf 117660629778496) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990887) (lf 9371954905720602493000) (lf 1990887) (lf 1990887))) (node (node (lf 81605370651179753903570950) (lf 3326245) (lf 8560027918612425900046) (lf 81605370651179753903570950)) (node (lf 16308953267) (lf 1008916280780783688) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644900102929465358) (lf 8265042150715703230492) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 1130538755527983112) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782210711) (lf 3342673) (lf 9002983966861419020308) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 918828887084204048) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 9371954882630858309662) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129856913489) (lf 1130504672546062372) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11611185285) (lf 95668450738192) (lf 8781587017975575740452) (lf 11611185285)) (node (lf 4362592303) (lf 139648446742556) (lf 4362592303) (lf 4362592303)) (node (lf 1728667) (lf 1135002771931119662) (lf 1728667) (lf 1728667)) (node (lf 140204310192311) (lf 1062977065811017832) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1188959098322862084) (lf 3252619) (lf 8560027917512914272268) (lf 1188959098322862084)) (node (lf 8707655931444491223180) (lf 864785697394393132) (lf 8707908152260916215888) (lf 8707655931444491223180)) (node (lf 128107668971721) (lf 123158993305676) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852564517) (lf 1008923970718318670) (lf 7852564517) (lf 7852564517))) (node (node (lf 10035389073414974177288) (lf 3522863) (lf 1071953477867782158) (lf 10035389073414974177288)) (node (lf 101716973740197) (lf 138551552344142) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843385361) (lf 9371954881531346681884) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057873069) (lf 936833944040112140) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1286173) (lf 3375457) (lf 9002758787979561713686) (lf 1286173)) (node (lf 499755) (lf 954862082686615568) (lf 499755) (lf 499755)) (node (lf 135804653068487) (lf 7527136367765052981292) (lf 135804653068487) (lf 135804653068487)) (node (lf 132506789224625) (lf 1130538757541249062) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15503581351) (lf 139648916504592) (lf 7674737338654227218470) (lf 15503581351)) (node (lf 12819226783) (lf 98967589650476) (lf 12819226783) (lf 12819226783)) (node (lf 15101305037) (lf 8855446060660679245876) (lf 15101305037) (lf 15101305037)) (node (lf 7986683961) (lf 9076428662987640897544) (lf 7986683961) (lf 7986683961)))))) (node (node (node (node (node (lf 155655) (lf 7852597305) (lf 7969633025762309292040) (lf 155655)) (node (lf 8486322024707295297670) (lf 11544059948) (lf 8781587019075087368230) (lf 8486322024707295297670)) (node (lf 12953575609) (lf 11543363628) (lf 12953575609) (lf 12953575609)) (node (lf 14832803997) (lf 9371846809433940754486) (lf 14832803997) (lf 14832803997))) (node (node (lf 1188989885118226436) (lf 3350935) (lf 972874285931233292) (lf 1188989885118226436)) (node (lf 34637770711055) (lf 1008913530458210348) (lf 9076861048134287851600) (lf 34637770711055)) (node (lf 972891882211819656) (lf 14362001486) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16443613413) (lf 1144037459110920270) (lf 16443613413) (lf 16443613413))) (node (node (lf 1543675923) (lf 3359031) (lf 7969822180245194080270) (lf 1543675923)) (node (lf 103916265447573) (lf 1135023667417153620) (lf 103916265447573) (lf 103916265447573)) (node (lf 101553901350691461298454544) (lf 9297933719155262193694) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507057823949) (lf 1062934733606715404) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 85837127663780156267462668) (lf 3539297) (lf 972874286602321942) (lf 85837127663780156267462668)) (node (lf 1007679) (lf 1080963973643681808) (lf 1007679) (lf 1007679)) (node (lf 9076798002144061571222) (lf 7527172396562072010796) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1085497268139327664) (lf 114361021718608) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 1597587) (lf 114852565098911132447113276) (lf 936845488643768328) (lf 1597587)) (node (lf 15637717129) (lf 16107044899) (lf 1062963873080770640) (lf 15637717129)) (node (lf 1630279) (lf 131953073193006) (lf 1630279) (lf 1630279)) (node (lf 15101321431) (lf 7896125303430559924288) (lf 15101321431) (lf 15101321431))) (node (node (lf 24740152582155) (lf 3244303) (lf 8560262104693537964044) (lf 24740152582155)) (node (lf 7010555477762724118670) (lf 864790095440904244) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448781) (lf 139653010145376) (lf 5436448781) (lf 5436448781)) (node (lf 16577798375) (lf 129752774959212) (lf 16577798375) (lf 16577798375))) (node (node (lf 10182981046450943836164) (lf 3506497) (lf 8781623034677966864398) (lf 10182981046450943836164)) (node (lf 34638441930791) (lf 12080021520) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134419) (lf 7527136360068471586846) (lf 14430134419) (lf 14430134419)) (node (lf 62129856929839) (lf 1130531059349127182) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10671546511) (lf 3359091) (lf 792724804888477732) (lf 10671546511)) (node (lf 2056363) (lf 1144026463994478608) (lf 2056363) (lf 2056363)) (node (lf 123709622493385) (lf 9298167914032467279916) (lf 123709622493385) (lf 123709622493385)) (node (lf 7852433461) (lf 1062950677531951160) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 11074117765) (lf 1148553160883421374) (lf 7969930263337716285448) (lf 11074117765)) (node (lf 11745452171) (lf 918823944650850332) (lf 8781541992974418231352) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 12214452278) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101272273) (lf 9298239982621621616704) (lf 15101272273) (lf 15101272273))) (node (node (lf 918828891447050372) (lf 3490077) (lf 7305586271203111387150) (lf 918828891447050372)) (node (lf 1080969475564880044) (lf 963875884313002048) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 61028331806795) (lf 8264952078723155656732) (lf 61028331806795) (lf 61028331806795)) (node (lf 132506789388489) (lf 936833943771676680) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 30238650327059) (lf 3490125) (lf 9002749779680795328532) (lf 30238650327059)) (node (lf 101717107859607) (lf 85767141687312) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269854716114) (lf 1080950779504345118) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144046262788374758) (lf 1130512368188047382) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 319523) (lf 3408255) (lf 7674674287159932289060) (lf 319523)) (node (lf 12953559197) (lf 98966515908636) (lf 12953559197) (lf 12953559197)) (node (lf 1827037) (lf 7896071250339426730030) (lf 1827037) (lf 1827037)) (node (lf 8523800663) (lf 1107994370387132486) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 11208302727) (lf 8389533761) (lf 792714907673067532) (lf 11208302727)) (node (lf 95119232770189) (lf 900827138461597726) (lf 8560262136579375169606) (lf 95119232770189)) (node (lf 5973286921) (lf 112163608428616) (lf 5973286921) (lf 5973286921)) (node (lf 1925283) (lf 1008918473160114252) (lf 1925283) (lf 1925283))) (node (node (lf 783713206178758790) (lf 3309863) (lf 7674593210272011567118) (lf 783713206178758790)) (node (lf 31339638579221) (lf 112163272900684) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843434573) (lf 9298077833243826683932) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930637) (lf 738675560435449868) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 963870386419851398) (lf 3424599) (lf 6789140491931134230550) (lf 963870386419851398)) (node (lf 3825655861) (lf 864786790262095888) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215052822) (lf 7527055302971760164908) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7584161873) (lf 1130504672680280102) (lf 7584161873) (lf 7584161873))) (node (node (lf 125906229502117) (lf 109964249595920) (lf 9076843009546522525732) (lf 125906229502117)) (node (lf 8523341879) (lf 105563719991326) (lf 8523341879) (lf 8523341879)) (node (lf 6510321749) (lf 9298167915131978907694) (lf 6510321749) (lf 6510321749)) (node (lf 1112522164304265398) (lf 1130538761970434152) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1138821) (lf 729145) (lf 6124994647185017716744) (lf 1138821)) (node (lf 15637733541) (lf 12215148598) (lf 891813893100847160) (lf 15637733541)) (node (lf 12953526449) (lf 131952938975276) (lf 12953526449) (lf 12953526449)) (node (lf 9298167940976408625308) (lf 8265105215404137693238) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 1006739467) (lf 3514795) (lf 1107982274752593932) (lf 1006739467)) (node (lf 11142328850567594852366) (lf 1144008874291871788) (lf 9076843038133824847960) (lf 11142328850567594852366)) (node (lf 1663051) (lf 17046683726) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 9298167936022699835476) (lf 1892455) (lf 1892455))) (node (node (lf 10134659219) (lf 3277113) (lf 9076626824669780443150) (lf 10134659219)) (node (lf 134702591025301) (lf 1135030264486920288) (lf 134702591025301) (lf 134702591025301)) (node (lf 132506252353741) (lf 7895990176750040891422) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057627309) (lf 1098963530625744908) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12684861581) (lf 3342691) (lf 1107982275423682582) (lf 12684861581)) (node (lf 1548467) (lf 954868679756480528) (lf 1548467) (lf 1548467)) (node (lf 1777753) (lf 7822338316140471222316) (lf 1777753) (lf 1777753)) (node (lf 16577896691) (lf 127555161251944) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1409359877) (lf 1139548161054572732) (lf 1071953477465128968) (lf 1409359877)) (node (lf 15637880969) (lf 16913031292) (lf 1044953872617767000) (lf 15637880969)) (node (lf 56630687948871) (lf 105565196386356) (lf 56630687948871) (lf 56630687948871)) (node (lf 14967038111) (lf 963875879145553984) (lf 14967038111) (lf 14967038111))) (node (node (lf 42334217805837) (lf 3457297) (lf 9076861010750892507148) (lf 42334217805837)) (node (lf 8781505959783715618958) (lf 1135006073083625524) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323595) (lf 6346391615862070296604) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911047) (lf 698139315229851656) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136283283) (lf 3227973) (lf 8781695092272004923406) (lf 117110136283283)) (node (lf 65424767508503) (lf 13690830864) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973385299) (lf 900806792127774750) (lf 5973385299) (lf 5973385299)) (node (lf 61030076637231) (lf 96767426330644) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 8191210140077751713934) (lf 3424633) (lf 7969741127546529169444) (lf 8191210140077751713934)) (node (lf 4362575925) (lf 139646433083408) (lf 4362575925) (lf 4362575925)) (node (lf 123159866671304) (lf 9372080991117006307372) (lf 123159866671304) (lf 123159866671304)) (node (lf 134706483601589) (lf 1130538758749208632) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1006706695) (lf 8523849825) (lf 9076734907762302648328) (lf 1006706695)) (node (lf 24741897609229) (lf 1008892084880695324) (lf 8707800052675719594040) (lf 24741897609229)) (node (lf 5973286983) (lf 131953610063926) (lf 5973286983) (lf 5973286983)) (node (lf 13060808272824844976162) (lf 1008916274136858696) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 1171471) (lf 3440927) (lf 9076473702282449567758) (lf 1171471)) (node (lf 7717953587) (lf 1135012670153392192) (lf 7717953587) (lf 7717953587)) (node (lf 61028197556295) (lf 9371765730346996776988) (lf 61028197556295) (lf 61028197556295)) (node (lf 1080992019110461640) (lf 1044920334828765192) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10256777031044682629126) (lf 3440975) (lf 8560117993903508357140) (lf 10256777031044682629126)) (node (lf 135801968418983) (lf 900806791724777488) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269854716052) (lf 9298113863140357341214) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1144046262788341934) (lf 1071941933532561430) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1466531) (lf 286736) (lf 9002839860469435924516) (lf 1466531)) (node (lf 16980091061) (lf 112160655638556) (lf 16980091061) (lf 16980091061)) (node (lf 1810587) (lf 900815588220796974) (lf 1810587) (lf 1810587)) (node (lf 65428660084791) (lf 1062963871671484496) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 13355835527) (lf 794689) (lf 792716007184711692) (lf 13355835527)) (node (lf 130304007577765) (lf 1080971123556745246) (lf 9003056051943247773766) (lf 130304007577765)) (node (lf 57730333745161) (lf 123158724870216) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876069) (lf 8265096220299510841420) (lf 1876069) (lf 1876069))) (node (node (lf 95668115988614) (lf 3457325) (lf 9076545759876487626766) (lf 95668115988614)) (node (lf 64325255864357) (lf 1080976073842098252) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192783) (lf 1134992876326469660) (lf 62128917192783) (lf 62128917192783)) (node (lf 68726792429613) (lf 96767426265100) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 253979) (lf 3277145) (lf 9076536757075279380502) (lf 253979)) (node (lf 106115288719541) (lf 1080959575597105168) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610110881991) (lf 9371729710346070769708) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507192107185) (lf 1130517866820010022) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 56628540203047) (lf 13086867472) (lf 936845490657034278) (lf 56628540203047)) (node (lf 12953575607) (lf 116558836432926) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 7822284277342989189172) (lf 6241820749) (lf 6241820749)) (node (lf 7986913385) (lf 1108015258624950299) (lf 7986913385) (lf 7986913385))))) (node (node (node (node (lf 1138823) (lf 1040507) (lf 7674584199774221926408) (lf 1138823)) (node (lf 12416508041) (lf 13423370312) (lf 1098979475960266808) (lf 12416508041)) (node (lf 1728707) (lf 100067235512366) (lf 1728707) (lf 1728707)) (node (lf 8523620447) (lf 9298167919530025418806) (lf 8523620447) (lf 8523620447))) (node (node (lf 9597722763) (lf 3211529) (lf 8707691942095406694412) (lf 9597722763)) (node (lf 97318524477583) (lf 95668451000366) (lf 9076897092324469669996) (lf 97318524477583)) (node (lf 15772262603) (lf 138552693194836) (lf 15772262603) (lf 15772262603)) (node (lf 7986864231) (lf 9298167937122211463254) (lf 7986864231) (lf 7986864231))) (node (node (lf 14161207443) (lf 3473723) (lf 9076689875064563744782) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 1144046257687216240) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 131956429430988) (lf 9371729702649489375262) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104127393965) (lf 738675560569667598) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1302559) (lf 3309929) (lf 8560117995003019984918) (lf 1302559)) (node (lf 1564851) (lf 1144019866924613648) (lf 1564851) (lf 1564851)) (node (lf 5973401673) (lf 9298077842039919706156) (lf 5973401673) (lf 5973401673)) (node (lf 16577880243) (lf 130853696135278) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 106501) (lf 8523800687) (lf 7969822176946659196936) (lf 106501)) (node (lf 1044936279761125512) (lf 878288799225069596) (lf 1108004267401068632) (lf 1044936279761125512)) (node (lf 12027736546106405347334) (lf 117659824472116) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 6510288977) (lf 1144019866924728384) (lf 6510288977) (lf 6510288977))) (node (node (lf 112710479093899) (lf 3227925) (lf 7674512145478718750734) (lf 112710479093899)) (node (lf 132503030849709) (lf 1144014371850010678) (lf 132503030849709) (lf 132503030849709)) (node (lf 130306155323533) (lf 7527046286976412385308) (lf 130306155323533) (lf 130306155323533)) (node (lf 15503777959) (lf 747682759421771784) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136283269) (lf 3162439) (lf 9076861011850404134926) (lf 117110136283269)) (node (lf 93696104730989123407855654) (lf 15033171984) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852433429) (lf 9371846796239801221150) (lf 7852433429) (lf 7852433429)) (node (lf 110620845065368920025317422) (lf 1062934734143586324) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 15101075613) (lf 3375485) (lf 936845490522816548) (lf 15101075613)) (node (lf 4094074925) (lf 1080981565829988368) (lf 4094074925) (lf 4094074925)) (node (lf 1007709) (lf 819750794927980590) (lf 1007709) (lf 1007709)) (node (lf 134705544077493) (lf 1130522267014070342) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1543626759) (lf 1040449) (lf 8707908112678497615880) (lf 1543626759)) (node (lf 11068316684945203691532) (lf 1080971123422527516) (lf 8560262128882793775160) (lf 11068316684945203691532)) (node (lf 57729796874311) (lf 112163071557696) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876163) (lf 9298122893429356281928) (lf 1876163) (lf 1876163))) (node (node (lf 43433863553039) (lf 3195173) (lf 7305649321597894688782) (lf 43433863553039)) (node (lf 12148170899) (lf 918844288233209928) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929465414) (lf 9371810766343270563868) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726091) (lf 1071941932593037320) (lf 15906726091) (lf 15906726091))) (node (node (lf 118208171532435) (lf 3178833) (lf 8560226080294565445652) (lf 118208171532435)) (node (lf 135801968320663) (lf 810742494416699408) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106488855) (lf 9371909846634584522782) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584211053) (lf 96768030367780) (lf 7584211053) (lf 7584211053))) (node (node (lf 10773348923200854310916) (lf 89620801110032) (lf 7969930278730879074340) (lf 10773348923200854310916)) (node (lf 9298023808193998979228) (lf 123155772080156) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1826971) (lf 9298077843139431333934) (lf 1826971) (lf 1826971)) (node (lf 135805995245751) (lf 1044953871208480856) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305649320498383061004) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 1144021518340046878) (lf 8707836094666878156880) (lf 130303739076749)) (node (lf 128107668906183) (lf 13690847308) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047258149) (lf 9371954907919625748556) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361898505) (lf 3440943) (lf 972874286065451022) (lf 44531361898505)) (node (lf 93089501971846011145191444) (lf 123158389325902) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62128917192781) (lf 9371909845535072895004) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016824868412175078228012) (lf 828739305504964620) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1302683) (lf 3490139) (lf 7674593214670058078230) (lf 1302683)) (node (lf 105565532897460) (lf 900818886352863248) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116164807) (lf 9297969755648862617644) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507057856721) (lf 1062940781927301158) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88859811120685952352403462) (lf 131954482479120) (lf 1107982276497424422) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 138549069316126) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 1008905279020580916) (lf 6241755165) (lf 6241755165)) (node (lf 974905) (lf 1108016360619688046) (lf 974905) (lf 974905))))) (node (node (node (node (lf 1204363) (lf 2056435) (lf 7674593206973476683784) (lf 1204363)) (node (lf 11879620745) (lf 14228414548) (lf 1098987172541661254) (lf 11879620745)) (node (lf 1459212463857270788) (lf 11677581358) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 6376054815) (lf 9298059838636526469184) (lf 6376054815) (lf 6376054815))) (node (node (lf 13624270987) (lf 3358987) (lf 7969930265536739541004) (lf 13624270987)) (node (lf 96218744414351) (lf 1008913530592428078) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436448843) (lf 138552827412566) (lf 5436448843) (lf 5436448843)) (node (lf 7986798631) (lf 9372026976508780085344) (lf 7986798631) (lf 7986798631))) (node (node (lf 46732801122323) (lf 3375425) (lf 8781587005880947834894) (lf 46732801122323)) (node (lf 9002857885867424645268) (lf 10469212176) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 9297969747952281223198) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368015970476) (lf 1130512367651176462) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10551960965571011592206) (lf 3285391) (lf 8560226081394077073430) (lf 10551960965571011592206)) (node (lf 1466539) (lf 112155421147152) (lf 1466539) (lf 1466539)) (node (lf 12691792317210438565960) (lf 9298113870836938735660) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 7852679221) (lf 138005219508342) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 9463472261) (lf 1148555360443678942) (lf 8560181037701221892104) (lf 9463472261)) (node (lf 3154485291) (lf 810737553593761820) (lf 1108015262517346412) (lf 3154485291)) (node (lf 127008023044231) (lf 139650057355316) (lf 127008023044231) (lf 127008023044231)) (node (lf 15101321425) (lf 9371909865326282195008) (lf 15101321425) (lf 15101321425))) (node (node (lf 112711552835717) (lf 3375389) (lf 6051207674188580175886) (lf 112711552835717)) (node (lf 12953460909) (lf 918841539252813888) (lf 12953460909) (lf 12953460909)) (node (lf 1062963875027697804) (lf 7822203199355556839452) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13282160193960349040712) (lf 828747552714588168) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 954862087049461892) (lf 3293511) (lf 6789140490831622602772) (lf 954862087049461892)) (node (lf 101717107957927) (lf 774704900767711248) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007239381) (lf 9298077834343338311710) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507192058031) (lf 96767426347030) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 123158188507292) (lf 3506557) (lf 1071953479344177188) (lf 123158188507292)) (node (lf 8389107757) (lf 1144052852273938448) (lf 8389107757) (lf 8389107757)) (node (lf 1007711) (lf 9371765740242601426990) (lf 1007711) (lf 1007711)) (node (lf 1103514964915290292) (lf 1071965573368102982) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 4764917767) (lf 1024113) (lf 8781713103371979554824) (lf 4764917767)) (node (lf 90673421238057828838834188) (lf 1144021518205829148) (lf 8707800060372300988486) (lf 90673421238057828838834188)) (node (lf 5973352521) (lf 123158187999296) (lf 5973352521) (lf 5973352521)) (node (lf 1892547) (lf 9298239987019668127816) (lf 1892547) (lf 1892547))) (node (node (lf 81605370723237347941498886) (lf 3162407) (lf 9076536752677232869390) (lf 81605370723237347941498886)) (node (lf 16308920467) (lf 1080973874818842696) (lf 16308920467) (lf 16308920467)) (node (lf 100949364644900102929432590) (lf 9371846795140289593372) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 698136016963354636) (lf 15772246187) (lf 15772246187))) (node (node (lf 819742003734659206) (lf 3375445) (lf 9003056024455457079316) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 94563234840592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151174) (lf 9298239963929923944478) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7584211025) (lf 1130517866685792292) (lf 7584211025) (lf 7584211025))) (node (node (lf 15369347237) (lf 105564055535632) (lf 9002947946860493013028) (lf 15369347237)) (node (lf 4362592287) (lf 94568603549726) (lf 4362592287) (lf 4362592287)) (node (lf 2056395) (lf 1144009971320078382) (lf 2056395) (lf 2056395)) (node (lf 135805189939383) (lf 1130533264412213352) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 9740205138888510980100) (lf 3285391) (lf 792724803277864972) (lf 9740205138888510980100)) (node (lf 8707709976289488486540) (lf 900827139401121836) (lf 8781695128555888640080) (lf 8707709976289488486540)) (node (lf 119311039013001) (lf 131955086458956) (lf 119311039013001) (lf 119311039013001)) (node (lf 827429) (lf 1080981565829988430) (lf 827429) (lf 827429))) (node (node (lf 1225023080250851340) (lf 3375413) (lf 1098975075632054286) (lf 1225023080250851340)) (node (lf 101716973740181) (lf 139651063988302) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192721) (lf 9372080982320913285148) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127639757) (lf 1130517865075179532) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10478020865789331144716) (lf 3408225) (lf 9076545764274534137878) (lf 10478020865789331144716)) (node (lf 1007677) (lf 1135006070465789968) (lf 1007677) (lf 1007677)) (node (lf 122609976533143) (lf 864785691690139692) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085498367919587536) (lf 101166882185272) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12282290311) (lf 139651063988240) (lf 7969885243834116915238) (lf 12282290311)) (node (lf 17114325167) (lf 100067101294636) (lf 17114325167) (lf 17114325167)) (node (lf 16980386013) (lf 9298167918430513791028) (lf 16980386013) (lf 16980386013)) (node (lf 958569) (lf 5534662808028219293704) (lf 958569) (lf 958569)))))))
set_option maxRecDepth 524288 in
private def p38639 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9c1ec8055009e268c449894b0f96137a194c0510b8216f402a8569009e03e443b84df129e222c4b385611322253444489a905e2124c250848f07ca0f6c1f3807b014a014c34b93270652230433c83870702014c02a88030ec21e3435148c1901a1da243bc2f10942123c1f283db07ce0f6403d80a50f971c9434b881d0e6b211431486f58c622fca34bccdf1a810bc62b48493094216f42da83e307ce0e1c1c2838106f203e403d805100a601540278007000218e44be897f11262224483894b118226e426f87cb12ca4b6c0c188650dea209c33d8537084224ac498887710fe267445c873502521a5c178833a92cb1f2c2de804f01f201542da85690c7225f4449894b09be1c9402885c112ca1584250848f014a21944c4499b8a4215324c4c3e507b2262440e932493130f941ed83e700f64c6c447d30717f11f2e2de804f01f201542da85690c7225f4449894b09be1c940288965120e12841bc80a500a621ac3e592db091e0f8c1ed83e71aaa320c4478ea325fe1c3c6d7488fa6021c5c3858dac8f971c94028805300aa0f941ed83e71aaa4c2a2b4c493094216f42da838706f203e403d8055009e15a442f898925b61bd440787cb1002209a3e5c3e307ce0e141c0837900a2014c02a804f000226dc4df8893111e241c4a588c70676137c0c187cb0a6a1cd420f92d71339262603d80f90b7a12844cd856910be123c052805100a601540278079131134de25f84c30c1633742868cf89313163c1f283db07ce262498e4cdfa5f617f425e850b1c42337c0d88d36a5f735749838e4492d725ac25f93011cb6143474e4d31938a252a684c99f11711bce000867908424cbc3794569809e0154029805101f2029403d83e7091e12844cd8569121a16f44c4c80f1a6125b63c787b892d725ac74e870f1b4d25ae38587171b492436641896b1d422434980496b8bfa12f4285850f1cc12436750870b1d3d15a640785688f8b17f425e46f78cf24cc437b45699336124c25085c10b7a16d41c080f900f61f144b6838507020de4028805300aa00043fa833b120e2434449888f117e25ac0c185690a6a107c97d859e8f8b01440298055009e19e43e2833b1216222c4a7875709bd1f163e287cb131125b64cd84a10b8216f424783e507c60f6c1f3838307020de407c807b014a01440298055009e1fd419d8907121a224c44788eb11fe25ac482856910f64c9c4b6859f0a6614d417d930504b2350468493189a8339dc6a081b319d134269848d08920b0e0c1bc800500024cda448c89112094cde450892d0166108433f8258a65716f49955319a6024bfa698c3e52622171c31486311a76356498c8d30a66b17fc999c3cf2643206c418530f936a24b24cdc80f01f2013c1bc8055261e4b6c4358001094201ec2cc841f125621dc4ce87f51266220c46d893110fe22e424985bd07c60f9c1c0805100a60024003833b2642266a987c001094201ec2cc841f126221fc45c8007024e203c4cdc04f00aa03e44358001094201ec2cc841f125621dc4ce87f5125e21f44cd88a3092616f41f183e707020144029833b120e242c449888b129e137c43088010e6a4c3c32586f28deb000433c86f526631084997c99b135a24ba996c9c512c94c969928844a657241c4a589651aaa1c9426f53298a1a12fa993c3e526224c96316863117e14c8e964897ea64304a4483890b1126222c47f894f09be200439a82f90c96075a98fc88d12a123b64dd88eca63b4c6c9838d611a6e350428686cd09194c6e7108cd71c5a392430593198a1a12f298bc88b12cd1a8e3518988a62b1604224531392d626144865311903a0f641c08843108a1f0c392833b09be242c4d8894ea61f23fc47588bf094216d41c2838307020de4002800103060bec059930504b135562e085bd07ca0f8c1ed83d90702207442088450f8618b43188569067634ac6aa8d0f06c60f24986c2b908214c2e5fc930998ca4c1e0d88bdca60b0024000867f08420764981c93312f6236a980c60909854bfe7258deb1b5e4bf615c83c525b14bee49689b512d94be648189b11185262600480010842193c4c4892a908320744204d099ac61c5c68452f7925a26d44ca52f582ee05ec07452db81524a7c07f85b10b6a22cc96d84d8a5e7090415452f18d4e1b3a977c2410e2a077c13d52ed8d061eec32e86cea5d719443f152e98cba198c3a352e78ca2194c3a352e584f20eac0e882c905f14b8e95089bea5c31ab43f152df839a073c1d552dd8b6a22cc26e92db9122255296cc24104fd4b5e4d9892aa5ab12642f152d387220aa2968c3db25614b3e06792cd911a22bc07f52cb92424b264dd88c09163223c45852c78796090415981db258a12dc13d52c583b60f2c13c490193762402961c415082e178a960c9e713ca00a295fc4b10bc54af62c8851f0a714aee1df85f9253d4ae6374825ca56f09041e583aaa56b05b42fc8182a54b16c49524b4f9736036c5a752b383b60a026dac3dd07b636d2958c2cb06714abe46a874f9366237a3a6c74d0cb61d3a076c0ed002e03ba47ec89111f923e64d288f891e7271447952ad937626e2955c06301d14aa648f92a7938a232a469c98511a5270e4e289c2a54b16d426e52a3879609ea4c4c9b313114a8644788c6a53f05b40548185253b03fc94dc8c1137622b294cc4970975) (ReplayFast.packedGroup 6 0x13c0268329000a1f2c0528769015621cc6928d0b1a02349c28582b3024a222687a849901d121ce60c8c551802315c28582b310e51f2e054876997ce06cc5e54005800a0ca41ed8c58800b0ca41f283db17ce0ca41f183db000a3062379c17d038515a68b882a510890de64a5812d938a25f2002c1770ad20ca400283db07ce0f6419080f9014a01540278c65103a18c462f81c3180228441bc83d104820acc62d83ab258a181c0ca812d05c21e5c4214569865200141f283e307b60f9c07c807b014a02a40568be718ca30640bb805100aa013c0268007000215a45098c5f0386315c508837918b6107c498887f1172049c37990c30ed242ca379c1a701c60cec89d45698c6205dc1ec805100a60154027804d000e00045098c5f0386315c508837918b6107c498887f1172049c2b481af0de642c43b4c10f026600a4123849901451bce40e8299108915a60d380e3052e44e419dc133025a00a2194c3e507c603e403d804f009a0ca419d8387814a06d439a8bdf17c202ac1e282b525b21f2c5f58499095e03a487a433b81521cd2194c33b06521bcc0be81ba870b198c3dd432986760f8c60f833b009e0154029805101f2001419480a50ad202ac15c8c07191231dc1e292d90e1e1da219dc04f00aa014c02880f9000a0cea1bcc387070a18542f384d912962534449888912fa25cc31c852f0b890cee19480a5067605f40558379037522de301854886f30f8c1f383d906f230ac5fd8c250c620f1430a82bf116d0de61f383d9070e0de446086310572243463e8c0d078a090496c92ef258a1b8c38b8703187232942fc894f1296224c4db87a3104d253e5118a25103a136426d861b0e4a326c42487d30fb219b2486c81d07b2185442293110e820d8c20883c9078a24166088865181d23066538c1319060f1415a92d90e1e1c5c655886519590cee1f283e307ce223c37a861509b2253c445890b11820cec5f048c18c2a0f9c1f2888f07c60f640d8863117862f141e282b5116f4c44451c36308210ca61f280a906521a8a43ec6b30d2f104c224432987ca0f8c37a832917c2185426c894f1116242c1f383e5111e0cee30a82b907ca2f041e383d9070210441b193270f9a0cea194c3e707ca223c40e83e307b206c43188bc5108a0ca43a08bd8865318541f283e307b24c441b18865065100161f283db00f6029424784a1000a1a5c43e8e23024a386a43ec0a50f9706d45f5812517d11cd60da81b717811a5e002869719111bd65eb81b117e51a5e03d84a1000a0f8c1ed80a50e6a1f2c2478e231c3635fc37a8e3310ca1a5c71a487788261adc22447cb8f96307a439d0f5034e46123e5c48f180e31dc63483c5057e1bd496c876999161c5c4328c8c8e6b00141ed8c5901520014379c3e50d472fb42b4c1b117a10ca619482b917c206c45e2432988220f1c1e48bda85e3072c35b8206800b12842de848f07ce0de407c807b014a01440298055009e0bc400292db06521a8c314881d07c60f6c1ec805100a60154027884526221c941b184df1296224c4d185690e6a1d0462b85fd024a130c3798e1c8e6b370c0928dc08ad315a4602812518051a8e1f386a306511bde8c381a721ed1bd638793288d470f6c62f83e507b21a8c1b186f526211a8e6068569878a158615f84108653329c63a8c83024b17f428584bc81670f14208400586520bc42b484a10b7a0f941f183db07ce0f6407c807b00a2014c02a804f000a00042b08d41103a31f4314884526221c9426f894b1126268c37b86a3024a02cc451887d125e108433a86790ed1049637481248def1d046e181b51a191a8e67281b31a79158619482f1094216f42da848f07ca0f6c1f383d9070e0de407c807b014a015402780050002337c40e85610166228c43e892f084219e433d8827136e224c4a584df0e4a1cd22b0c0a500f60f9c1ed83e5091e0bc466f881d065215a42de83d901f201440298055009e158431485fd108a4c4426187250dc6137c69881248ac3029403d83e707b60f9424782f119be207419485690b7a0f6407c805100a6015402786f5108a4c4439284df1296224c09286e30dd234da092c9b711d616d41c3838306f2049412c82ef104d0ca617884a106f203e403d80a500aa013c19492db092616f424783e307b60f9c1ec805100a601540278561103a4cac44989a30d461bdc3e58629108a21dc2ff887310620f241e98d7c90ef39e43a08dd690e731fc3a0870d1acd1f2e7398e751c5237546c983c905720904386827e8def207437b83d900a2014c02a804f18fa18a442293110e4a230237bc0010ded1a8e1ec83e7091e158440e86a312d618a42fe8845098612f43b6850b1cbe1c5c6c546a3809e0154029805107b20f9c24785612656224c4d1881d0b7a1a8c31485fd108a4c4426187250de71b8c46046a3a656224c4d1881d0b7a123c1f283e307b21a8c42293110e4a0d9c46086e3260212fc6f38dff258e369a351c5c70c62130c6ad87171a09158664185611d4236a434bc717260115862fe84c3097a142c73187171b190ca603d84a10926029407c848f0b7a0bc42b083290de60f6c1f3805100a60154027890d2656224c475890510f62734439412592be23ac25085c10b6a0e0c1bc8007000a000498282590166228c43e88b7125e0494210841f0cf614e22b0c3e507b6)) (q (ReplayFast.packedGroup 6 0x21fc874822b12a124c68c191750396081c35a86ab042246748cd87fb232122e64da88d690ff01341788053009e01344c4829321d2438c40890ea8def0bc48708293834e03b2059c78f0fcd002607c804f052e446410a82112236204488240058642001400480f900a2014c02a804f009a02cc37b896b1312049414990c1219a432c108881121890a4e0288053052e45ec0039178824b191c2388124800f01440298007227220448b9880506ee0c3c8be40078cea01ec0288053000e000429a8811084645cc498887f117204a4171837681670c84002800901f2014c02a804f00f2013437a80b32222439c20986b70ad2112410a8573091902ce02683210dea0014004805300aa013c05990e5133a191c092847d0526445485a810f02ca268c4b34293800a0c84004804d0dea02cc027805500a6439414989678422440a149c055009e013419086f501660014004805321ca267423e91150c8e07040e18293052a3c7c78e89a302ca04541d583d100a6015402790e500f60aec104899112ce435a4d1c055009e15d43fd9116933b014c02a804f21ca444c10a8211222a204488140b3809a104c05984438ae611c422140b3809a262419086f5000a002403d8053009e02cc8748951901643aa059c04d1312104c19086f5052a0a6435b80b308920ca415d82b3041208442bf8581132226744a891070ff644aa4ced0dd1e4e44bc884930510920d946328c590e5231824c8c49d015602b428b81b31785262623988478d5215a2059c413009a1bd414a82990d6e15a4224847305760acc108857f0b0202cc0568c01181e211c42d8c12910715cc2388446801303e403d805100a60154026896f230a460c8b8838708e211cc8c39189001244ec441880506ee0c3c8c6488380a246244089180824f04441d540098cea002400380010a6a20442119181126224cc105887f1106459445c88db024e02a40eb496f81f2014c02a804f009a1bd487990e108261adc2b484490b02440487a847108e643dc3fc90f88deb069c37a48dd8ae21f9a443c88711b9028e0bd80a292d7431c14b9174816708240598951220e42e44b390da816702cc8848967217525463fc894f9022443a486c99f12dd230604f80e8911b104c22146f7a1920a5c8bb4569882611121c3d1830826243219ac4131181049615d851881670a5c104821521b90016059817d0ad2029403d80f9000a1bdc05581bb057205b4142805100a60154027804d070e067446788d1111622344858951024a301412092c518660b2c1b38334824b0ae41f88125180631a41e2824125b2188c26f870f0e2e1c944b582a9055a31d40fe894e92d731cc4268c7092cf0bb49824965a5ea3c62465c3910559228e30c86231b311f2e00f8168894321846d7429f87e21042096c12d119502ce37b8569000a0c8407c80a500a2014c02a804f009a0ae414f849d0942228c0ba83c7036e0fc44b2824104f24b643e5824107e2145c059876d04160aa2451c2b907e22f045e1816f033a0f1412088cf258a222c5e3890b0596228c19a47cb9f1246143e583aa92cb2f7c6068c0702de067430c896a853f1bdc15c8569000a03e403d80a512ce0a7c5e68c0318ce0f1c0db92d912ca31ba4b5c4d911134c7c46840b387e202ca37bc569000a0c8407c807b014a01440298055009a02a405682b912ce0a7c50b8bcd18ce05d41e3860b032a0ca4486429f809a013c028832105720a7c87a91850deb03a400f815e853f0134027805300a20c8415c8889036e0f1c0ba83f10dea05bc0ce88cf1116242c37b80e9053e007c0af91708def014402a804f009a430c8798167067b11c423986f6853f0c84028805300aa0134074829f003e057c8c18f4108e211cc19e46f58dea2fac42c850d17e922265e781bb024b0494285888892cf0134027805500a6014419082b907e2259c0ba83c712d6262440e90c321e643840b387cb0c5a16041d582a11091262640e83f100a2014c02a804d01d2007c011815f230645c435b82a5089218b4422496b878e05d4026804f00aa014c028832105720fc44478c75190605bc0ce860b119e06544458329121646148c191711e82430c2388473053e0cf68c3918907561fe419e496787e22f3c0dd8bcd17ba18a4285881d108a43d415291ee929f0fc419080e9003e008c15286a30c5a11240b49182867b0b2419e46f7a1ee43e42c087f922011a8e40e88448ad303e403d80a5036a1a8c15c8569129e02ac37b8c0318ce31bc1e292d912cb1c3c42c8c70929f06c437b8bcc929b1b543a345698d460ae40da80f900f602942b480ab0dee300c6338c6f078a4b64387871718e2219463946f7857201440298055009e01344a690c321ea43cc870841308e211cc35b86f721f21fe498a9100929b014402a804f034e46148c1847108e61bdc40591888d4703e403d80a9015a15a40d882b9179e2f34501819700a2014c02786a3129a46148b890c30a1a0a945ec8729231525360298055009e01340d390f321c21adc22485810f9244022b4c2b9032e05dc1f8805100a60154027804d111e2074318894d0ad206ba4a6c631103a06c450181a721e6438435b84490b02210a4a5c81d040e1ac435a8848921b460c8b888c18d6e1112449c1cb040d21ce1e184108f9704540af4329821e057a002c3e507c60f6c07c807b00a2) (q (ReplayFast.packedGroup 6 0x1c7e39186530e3d21161ca838d1089492e28585fd098947fe4de88ef934a23ba8fec7a30f4e38ea8fbd1f7191613a463f51f789f613cc63b51f3932626cc8f6c8df126e07cc06b90c8a33f08fc147519d86ae0d2c119519b812e030a8cbc78f0f750d161a283410755428e37584fb015a428a8cac3f706b1464e3358028a323043c0b0518b89e6462a892c80d2249462e06b872d223d399e27984ff09f6399a8c4c0ad19c545fe48e8998a2fb0c0c09c517b8d261a548fe5179821e04fa8bbc135063145ce36a8720a2e3025c073514f812e031a3f4c78f0f7d1f963f2865d0fd1081e35a8206937f0fc44df513b81d6090c04b828092370e2c494891a921726c448551398f9a1f1c629513384f60a0c12180c4a257025c062511382f605d406250f38a461e6a876c09701d10bfe17f8138a1d707341218028a1d339e404250e780aa3caa872c32d03e9436e142874aa19b006c33650c98d4210da85cc377229d42d616a83aaa167072c358866ca1631d3c44a4b7fa1622dfc3d08b7ca1631e8c3d38bb291af020446b8f79936a225a7b7c74f13253db66eb89569e5710dc751c0811cf324dc4d988948aff00642bf4e3384820a9a4b0c9b112c13886336881f0f2a178a70dc1c711be24dc0fa87cd08712ede74a8bb709e239fa4d7c36918a1222e44589ae9baf26cc49b4dc38b9e178425e41d7838a075a6e0c0650119363659a8b29029a2c826bfc6a50d9d350640f8d409afb19d423084209acf1d2c12083aa9aab09941d54d418f22178a69ec2ed0cee00e40ec4d378f6a20ba693c10f02750336318840110890326064800f0199349627c80fe9a1b180c25e4d01903a18b43ee884299bf05bc1f480db0345280e3d887ab0cd920c640e83f50c52210c35683c90bfe20c436a8142939b18a44dc49bf84820ad415649b9903a0fd442249b78ac6267698b88ce92d7328c652884d194d259e6518ca510ce317a43dc6091061050e40d882f10621e3c343866c827b04f4008814290f3002c43d887892a31b6c24d444980e6104c2c086b30891220e2c0899c8af30ffc424435f8cee075a004c41311050016028805300aa0014004918322ea08548cd8211101a4642092c3fb1081002600280f900a2014c004918522ee08548cf8211101a464a03dc5430b5100260298009000a0144026804f218226248bd917100f6049407781ab06be103c40591790c8e11c462a886f18dd04960298009000a0144026898922f645c4405812486bf014c028804d131245ec8b9835f1022201c3fd917922fa45fc2b886b301650d7e0298051009a104c1af91730d6611242b8896b22f1110e3ba874c80131adc0028051009a002410a82110ad211c42219197101e468a221c80d101646521c3c571088d0026002805100a601540268387131211c48c4880b230d001607c805300aa013c0268009000a444490c91fd034e15e2002c00900a60154027800521ca069c8f6804d088603bc0d3895123fe203c8fc834b0fea480a4a8c64705720702498c633037d110e004805300aa013c002893121c900160048055009e110c879804d000a085488a8967068e0d5c4a89116800b07e40048055009e110c879800500f6082410882b90566435c8818c4117fe0dac056930488870134221499d86ae02ca2bcc29701dd110e14981f90de9002607c8053009e0134004844323de439c2bc81a702c215fe00f80e88af33dbc7b685790afe069c14988c10bc60ae437bc1c10c0206e2221c00900a6013c026844321c2267437b90eb136e43a432384710b5926de3fc8811100a43bc87190ed13531acc4d1c78f06961f9a4cec5730b0243a487787fd0ff2438c11590ea88870024029804d034e0a4c4c492f5088603a4460801f02c215fc2c08579133a178c32281c1057247c48f987f923ed267640e8f651eea3df414e8f79106e1d6c15d8caa92df0b741d546f7882611cc3548446867b0b541ad42958c8a145c30581be801303e4027804d052a0cf4004834706ae267410a896f0ae61bdc88291230ff6446a37bc1a70dee039a4b7c33d042a00241ab8347052a03e44b7499d83f200224b7c96f249649343fc925492df25bc93a87fd250525be40887fb24f5002614a833d009a0bc435b84130012253e2b984488def007c0b0433d81f2013c14a90f5052607e414a80f9009e013437b42958d6e104c02684490b0215cc2bf833d12de013c0268989052a0bc41a3894f133a44943fd9106933b1ff43fc9108929f44cc4a7912a852b001414c8295109207e415c82bb189e310442d8c5290932074424496f852e0a4a19ec04f12de1adc209804d0ad20cf4224490f933e243a4b7c29303f225ba221c413088504960929178932314842f14931809a1bd237bc6f521e9001e7968f2b0bc50016190805100a6015402680050dee24c407c80a500a2014c027804d05e245dc8b890c101d6027c00391790c8e11c428c8513058a1dec261860b0385001e029804d05e2014407c9177131245ec8b8896b22e6103c003493392f624ca4b5c05300a2013407c9177131220448bd46f7800a0c840298055009e013443f86f721e643944b3c1cb040e1ad43558211222e44544a8c7fb22051bde0268321000a21fc07c8053009e0bc437b90e690ff069c0af801f01cd1bde0268321000a104c221804d0dea013c02986f705e2) (ReplayFast.packedGroup 6 0xcc0288083113625ec473936f275f193432593ad865607d29d5c37503714ea62ba834b02c54e9618785430f7d03be8e991b7228219343258215045646b48e3803301dd47b69ab934b21c903be02a808325fe226c44a828512f626cc47391ed03ea436419593a501dd4e9e7af80cd0fc943960e390e4a5f700cc97d53a5834e45aa9d1d36d21b14e5e0838150a2834504028804f000a45ac86c936d20f145063e791ad2282478401991b725f64e5a9d0c30707554e5e34f81c7272e07d29cfc18903714c16354841326094e7697d81f4a737190c2a085aea60b11dc9825399834e03a29cac65f0cc200a29c3c33326364d949a5d34b127d4e06019937b80aa020a9b6c1a721d945068db822b238e45049bd91d2a28346dc8a08215235a014c9b6803300a6020a9b6c897113a226c4da891d12f6262c4a088e726da43229aec92d136a225c0415141a3b61f3c8d6935d23a600cc1c391d700a64dec8a091c6a6f70e1c9b945778aee178a8a0d14101054d768ed87cf235a014c8db935d26eb00cc041535d91364d744bd8321270d1b4614280ea870f104c3538477070d06b60d680e8810b476404286d09aab01549ab40858c9a192c6aa91e126ea46b40298085113625ec473939903e943a63c983aa9aab192c6aa90e923ae19349ba91ad00a6021444b889b136a25ec49688e703ea0c849c6937b238e16049b3916aa6eb4e049ba8d5486ab0d3c1aa83aa9aab474c02a8d550d561a9c8d691e10066020444d897b11ce4e6a6aad1d31aaa478402a80330102226c4bd88e7272a46b49cdd365273346dc9cbc32d0456471a9cad1e104321fdc8e34d559aaa474a9c9c76b2711355602a80330102227444d891d12f6250447387cf235a4d8c3c7867b23bd20a638c871d105235529c8cf7900fd4e3e04b80eaa6ef01140c4809904c6030a368d1d90da24ddc8e3938d845646da872c69f21c94dde87491d726ee1ff48f053838daa1c72043c0850002021a9bbd0e923ae4e0c8d68053010a225c4da892d101e4ddc8e3538b8066108a9c4c6d50e954e1e4739364a70b1dac352874aa6db1a840e381f3050a4e1a70dc32102c91b468ec86d123a64db48e38219235a00cc35081c700aa4e140f982850102439c44b889d112a26d448e89b31316250470d91e1270f1a9c9b186630f12193c39791dd0ed61d2a9c2c05526c14db602a80330102227444d8895123a25ec4d9894111ce1f3c8d686a11c364784353936d26c51b468ec91db0da243a48eb9383235a014c9ba91c7010a450644b89b5125a4e14019842308424ce429a93770a5a12ac8ef914123c241e41878333008a45e48b5538580a6071c44b889b136a25ec49688e703ea1a7c8f093778066108c99c853526ee477c1879140a7074dd49c0c219238d4dfe96488cca6fb09241d5537b8d521f9c3c7937a9ef33de4496537ba3be4de60199338a6ef00cc21193390a5a477c34187e8a6eb43a49b9c80f23ad43a6354841308ee1112368d1db23b2474c874805523b200cc040889b12f6239c368832126ca46b49b8c7cf23b14dbe3e791aca6cb071c35081f48da301540198081113a24744a086d122d64c6c9b891e08da34dbc8e393710da24d929b8c7cf235a4d748db536fa6de1fdc8f0536f8d4e15d43f3936d8f1e4dae40191dea6d314b421147cf842a46da368d1e10d42071c7af8897113a226c4da891d12f6262c4a088e7087207d40f985510f9e0a140b1864f0da21b4c8ee86a50ea210043188842a6cf071c19581f526c34d8446f50e9a3ae203c8e390e926cb08648d650e9a3ae474c9b290e8a6bb1a9c35081c7112e227444d935d136a24744bd87731316250447391dd26c61b4c3c4864ea6cb1a9c02a8085113a226c48e897b1282239c9b1878f1002477a9b1c1c70d4207d421c83210aa21f9a9aec6a1038e225c44e889b136a24744bd898b1282239c21c81f30aa20a149ae87e6a1d3474c8eb805523c243a49ab536193662254042535f927e4d2c0f9535d8cc61e243a5864f0da647729adc74b0cc61f9a9acc189008a349a9abc69d0aaa10e29a2c229236d47b60e391eca6872254041517ba3b645ec80b8469006601349a28075235a020c34a889d123a26649a1535584e2098c1d553538d5a1ffc05991dea68b474c349917b23b6405c2348033009a4c649a25351a61e24e29a7c00d003247ce2a1830f027d45ee03491d300c6436403391ad22f6476c02691f2a69b1f943f386ad13994d2e4bd88e6a693174c25d53478fe647828f9c1c708a247cc9a2c45126871d8435f534184e6031c24e803308414cfe3318750a67b375c4c9533b838e1a5432753398cf614cc211418b83161ef299bc7e30e8619b22c5c2e30f7d16262c485d10b150cd603a8334a66314d4211532f80a205440018082a6570ccc96d5329881e06e2993c031005a41e2992c439029e35dc49e531d8aae31b298dc69d0aba10e298cc997262b020c988c97b11354c263598069088d4c1e01f914e9a7b071469e52db838e4b6a453c9ad114d4c162b98446a60300340b052ff838e07cc97dd0b101054b6e34a805d03e94b5e2098440a58f071c083832b03ea05444728d77933e22f218fc06f08890c6e18f838f06351f062b88440876b0ed41d783b11aed059e2e685c707f6210a0b1c1670032058a3dec10f02711c8e3e086550f79)))) (q (q (ReplayFast.packedGroup 6 0x1da20c1c16d030506760b7819c834705bc0d14827902a209a0ecc1c503b106160b68184830f05b40c3417f82da05fa0c0c16d030125d61b292d0834b05bc0d241a182de06820cfc16f033d07de0e381f683e3071c0f841f3838e07ca41cc817107125ce15992ee9253119499248c992522322459c9291165254e4c28982928f26144a9491d930a251a442c91d110922a648e88a8913b247444e488192f6220249fc97b127d25164d28944915f26944574971936225c2481c9b11205244e4dd891290eb26ec43a49439376250a3c6c9c50f1924564e28914821b27140864095938a0252483c9c5120d256e4d6895a914326d4450400b9366002a3c6c9a70f1925c64d5878c8c9f263c3274919931a193a2e2c9790b89245e4ba85c4922b25c42e2491392e617121c5c919071522d648a838a913f245c1c5487592260e2a086c8b50219025644f8094801721d400548819102002a442c88500154d1e3508061099610da9a2c6af25ad4cf602d93bea61301849b251d788264c226aac45b1aa90c7e209831ea1e7207c87950c980c24322422c6291089254620a895090f7206c43d4cdf8c46337a004c073001104660bc81188f37207c3cd424b839a092a41fc81d107d210e40e88428937105424d419582ea06520f4c1c903d11b8641086e0905f206c417482d903620b2415c81b1055111e209844685c3073c170452b882e14aa0d7c177035d20ce40d8832888b1acc2224d0187f63402066c81d01990bc603a82f091d31a849b288e9123a25048648597087515160ae81f901d90c46290858283170c440c5418d831a151469349a9831a349a141c581135109f613e8391050525de2e2838b23ae25da4ccc46513314cee3598568a64f01a42b4532580762662982c18923c304e400f80c2a3bf1abc2b451dd88f2104c2b89308918f231c1c591d7930a24628e9c2e3027d471e0d380e6a36f247447451ad808237028bdc33f075545ae031808c810b02148e35017801e03aa7b7cf6f0d7d02169a280849ebf1ab436a866c9c074cf435f49a1865e15747014085a02e021423480028f831acc3e049998cea4cc24c5c075046d24b60e5823691374b2c202400380064c148eb47278d6a0d240594003810a1c9c0018571268d1c9e8db9017238e1c9c029936a8f13071c14481f28e4f02149a3872722d64d7c8e34727925a000c0428897113a226c4da891d12f6262c4cc88e7134246b40e38695265607cc96d91e106421acc05987e723be1e2433986bf26a64774393933a93433d7c8e349378eb61afa496d375202d07d60e381f49177071c34a93ac800702144d080030aea4d1a001d16b202e474c02a91c7010a1a4c4d08551087224fc4bd88e71ebe46b40e381f3050a0214349901700aa10e449b89b3112a24e44da892d010e020c0158003264e4c948bd819701a622ea9b8c3cf07553d7e10891b693433d7c4d091e0a6d708448d64f5fa38e3d7c9afc34b26a6471c9d4834b274d43660e393bf05124d7a7afd1b723a6471c10891ad22d63d7c9c090169ebf071c80b8055010a1a4c44d897b11ce4b6c0f9832126a61f941428f5f23ba0a2486c80cd01d94d4e9a98084a68303cc040420780e2072c1ab8206a2f746dc80b8085002e19d49a0917aa38f021440691c6a60b202c04252c7805e020a8edc557087147660378696929f104c35b894ea2ff01d443b49a18fe602124cfc89d22fe1afa46fd17f113915f6858807c8aef15f42bb48bd80e64c12042d1d9271a021229ec53d0bc51cde2098736888b104c0398581088d110602e92c6810b4dac8ec86a9010a112c209844100d2111239bc44b088911068e3901723b2110434191df0e6e1fc48f04737810a476423391d726d61aa4209844b0f8111068e3901726d64f14039916b26e246b4195806f21b2014c0e391d90d52104c042844b0d9e08c43a987730ef247748ed869b05121b4c0fa88e911be239448e89b3133e268444a88bd0e6e11042a8815302a20354001807ca78b4dac042844b108e47629e1c403037122964d988a4a76f112c046536ba3b246dc9b5822d202d4dae9b591d2a767069c0b04911938a24441c5536b88a602129adc8bd133e2262042d1d9010a4d6c9c6936aa6e71954367536b80e601a403a9017009a46b48e3916b236e4ecc34d91dd0ee64dcc8e386a908ee1b3c341936aa7670cac0e392fb03e94d6e8ec8085271a4d6a9b7c78f0fc14d6e9d991d3202e471c026936f00e201ac8d690d900661a8497f8083050a0a2444e889b236e477448e897b0ee61a944a088e7087243949b2855123c20c849ad536f8066471c026916b276e4dba9e0c6810daa1dac38e53bf8d32135421b53bd8cc61d2a9ddc67b0a6e108a9dcc3cf06294ede04190b1276b0cac9b24085810a405c8ec93b3845a46da9d8c4130d5211ec222454f8a8616ba2a5c54b0b92153a9d1c041011947b603091eca73b0f1413c5141a69610e283cc6530e9522ee8b890d88f9f0e4415347cb807e0232077c9b3117502168ec8085271a03ba326c7cb01cd03be8e380ef006645049ce9079000a1f3c04191ad113625ec47393af21ca45ac32691e0a73b4ec48b5939d009e4e8a9ced14101de4ec48b5864d23c200cc041889b12f6239c872936e8c9b00cc354864d0c96160433d91df0f1e1f9c1908357235a014c9ce53b1a282) (q (ReplayFast.packedGroup 6 0x69c03590eca7970a1486c53c98d36014c07b93c785124f1604093b5a16207ca9d8c46725214ebe239831ea74f26249434f2b8d32015401684c901f23caa9b5c6330385405e80b808c9c07380c21b534b88424c9697b86bea60b00ec17681d8a53f017419581f4a3cf171c2c351e59172265435f51db807a19fc99882ed23af24d444381d8a35746ac91f4e1b9326375c70d85510871474e0c481baa3a3139459851cf87a209ea8e6c0630f9511562ab84550871472e021808ca39319fc0eb93030845471603493b0a36307648f451af86be47a28d5c229045a49648d4c80d2525342645c81d891b3342446c5191803e04fa8bec29d271d45b601e842303b214b48e944c580a64b1a25fc4bf0b96131270dc74f22da4c2400f8e1a9ebb00ec7ae516d8d4201843a786d18da207ca8b4c2a522cf1ac44495163a64a42fa2a0c693132a264c9878dd71afa13a421b453d8a8214f286fc52d21ab0b8c09e507180be476a068c0d10436034410b9070a0f71b6483d5071a1be43524acc3ef0821140e01b84a70a05255e477889e8a07140c4ac8957261e375c83851458eba46fa8a1c2d50629450616e90f2a27f092433650df8426034286bc7fb238543568dd880d236541f636e907b8132092a83ac59519392ede31984ff176d418e2528d7c9ebb14d420f4f5b87f60eaa686c17d139f18cc0dd49a98bfe20aa4aec6af0d2d22a602e88ba81a322a40688483045a08bc8dc818b901e46ca068c0d1031646ea43ec5fb0a91062e06890d31152034443e91a7010a112c34a818b236921f623c80dd901646e2068c8a90112112c042822901a2037486e91b1239625748ea847910fa478a4aec4cb2759037611480dd115202144ae8229101a46a24aec22908961a54406895d031647124aec08908f2472443ec87d23a1034611480d121ba037640690d481a322a4225808501a245b48b1869501ba45a40c5c9a9268d0376114808910fa459a068c22911520224045844b010a03740c589cf23aa46c4265805b268e071c4ae929f1272250419091b702ca07cc082810f228a00ec43c80d11661273e04289cf2356132c02d8693086e26a66eb89931351273e042895d101a471426593470cea4a7c49c8dd706424c3c4c981651eda007c0878763227e473401d82730842127406349a98ece3db20c5c0dd045222a4044808b08f226a48d491cb1eb63d748e48059139e043c8c8816507f247444028351239e062c9bb83aa939f472c34a91c9227e4e9c49486b3125620143a791cf03ea1e3c19087e6935326a440791e2938b17f425d49a990221fec22491e481bb08a4454844b010a26a44e2880d238a46a406e9074938b47548d8907d01bb016404780f509964d1c94f893b0642229c0b1819701b926a611480851152022c0448479082627144d4907d20f6204483a49a981ea129c08789d1165e00a424c8d0d135212f24e2c8a908f227148a1913f102245124e2c8a908f2271422493a6938b22a423c8089010a271407a907d102241ea4e2c085139e27148d7907b23c6016434a803b011e42fc495874f001607d40828e1a938b11248be48a9a0c64c14454906300ce27140428213275e46d285fc03723cd418e83190d721a5418e85f88a920c6021486b822f21be132c8b291a7275a46ca86fd36b2369435e11690bfa69642fc86950d1a28207d285fd34b21ba418c4548085217e434486f90d70d2a017411490d511764f149d650dfa3ae437c3fd822921a94d2e9c088a920c602149da934b22ca015c8dd91b5234e1a4c4d3929f268e26148df83211bae470c4c986ad0166470433993bf8ece1afa9dad3811152418c0428229276a015c9df84cb23aa46ac8e2869511764f163a78993165a13cc7b653bf915231a29dac08522d24ebe2658c68a66f46e42ac91c2a5ff4bfc04245058a0a037a454c8a927024cda4aec6950d424752454c08527024bfa282c505115225729d6c32b253d4e9e8e891c8a71b0b5c08c53878ba219229b7c6a726dd45be2ec84bc925f256c4975167a2da459c3fd916ea70301a444651d1a2fa47443fc91caa6d701a44dd53658c6206ba9b1c6290c914d7e24c80a2a6a7129c21050718842192c21b506380ca418c4dd8085045a41c48da84cb21a541c6831821b045a3704032801102ca0c849a989bb007e02148da929f20e243429a9c06520c626ec99bc085045a4cda9a5c4cb23694cde22691b4a0ef002c49550639b8200fc015801100ca02140b28321266e41dc86e90d720c6479c495874f26124344982c21321a541de99b808500ca370401f801102ca0c84982907709964a7c838cb9b01ea41cc1099070a0ef41dc07a8b2ca66f01944465325a5ee3db2982c88d25ff113423091d4a5df3db433a803b132a4c3c21152e78b2a31b2968c693086d4ae634a81f29edb19d435f45079eda141a94fd0c926964c228f3c4a71af9436686c90c8a2fb1ff440891e69aff4b9c6bf50d9928246dc0f94d378642058a4e2c6b7088d26ee3548446936b01849b148298d0e20a24d9c6ad266d26c602992fe935b0ef494f48e980c223a24d5c0452609269e34c90d8934b116c98e487f80d621fa37ac06b0de9252e0e5894a931f0efc95c498d80ba4eba4c2c061270d260e03093b485ff044417f497b822245f21afc1c506bd25e640d8d36906320c44e647698e6a) (ReplayFast.packedGroup 6 0xa6c0408899121e225c45c930f01b24d0490682ff05c60c048d2810f1a4e45b429691e908460c4c33d929686030cac1b642ffa19246ac8309137009e00cc14d8081112a1d3c44b930f01b24d04906813d0f7a14b48d2898d08450a6e91f830125220a6c207880f24b10a6e89b91ab20c203cc85780d9247e4ddc0c480451fea3fc40dc91a924b20bfc14d87bd03524e8214dd1372356418406c80f3215e06240dc91a924b203dc943897b0c7e041491f8775219200cc02781af0536020c163822b112e09341369293117246ba8d4c301101e4a424bdc301252246ac8309137247e03cc85780d926ee062402290c90066013c7fa8ff10106225c9879339252e070c206840912f60eaa180d1372356418407990af01b248fc9bb8189008a03dc94390c900663fd47f886470376070c1f9840d075604444bd813b02724a5c29682e3060219ec21191d723d143268d5906108d24a4c233929108c64a1c082877108964f3a262c91108df23ac12e42958cba4ef2143c02f08ce4cc206cd1612356036492c9341226e0a1c943923f052a11bc11b4295a3564184017804f01ee01f444b88b904421312143d1612356418406c9259005e44dc143923f052a225c45c91ab20c200bc23784c5a3d20bb49f9446f844246a214ad1ab20c2013c9d84287820a053e3ba923e82130b1c110824d03ae47a206cd1ab20c245849a0920d27f24a4c34a923f01b24a4423784c52622265c08491ab20c2458401793f9252648fc9a0920d01b24a4423784c5112e22e489b804f112a1d3c95c8285020a1dd420782c7043a09348d740d9a7f24a4c91f91ab20c200bc9a0920d226e013c08280d901e603dc8579287081e191c3ba81c30a2e19d4234849d01821084163892b050a1d3c95c410b884203be9a890c881b3163c9fc9293247e4d049068695235641841b1802f038e44dc02793fb01022254988874f01de265c95c81f5050a0a1c06c9273029e042694393bf0cee08748f440d9805e013c04088951bae225c873843909a6036443c81070216042419c93130ac5053e0828775235641840278ff51fe21abc238800925ae1d2c8d285510db6041c0a7856f032e103c14a53fba3564184017804f020a112c236845d250e49cc357800925ae46942a8810700fa2254077814f032e103c32381c0a7f308ac91f516d8cfe45b29fbc3ab27eb1e4c17053f38cfe07629a0d341247d4fc664584e519454fbe04d8950a7db1a4c22e8031133f19dc4cf53df8dba092a9a0d341042a4a4a9a0c211252b203492c4937a622265c08291ab20c2117434986bf10221d4c948874b0a8621de33186530f7d15f6016804f2681041694a857d25261d6c0829311132e4f7a082c877020a42bc8d59061126e4c660028086926f21dc8d59061020a42bc016857d25264a5404080f3226e48fc3ad893713264f7a49bc937234a4a542be92930d221d3c37a829306420a5c0fa920c926f21dc8d59061020a42bc016805101060414857857d2526225c9878937217e4a1a49bc93723d215f494993192522204492c93e7843a48fa98cd311132e4f7c3a99318a7bf21dc94a857d25261a447b65319912e4c3c323857d252619d443b91ab20c20414857802d27bd24de8d5906110ee041485792950afa4a4c3488677263224da9efd3df0a2d4c66028802d26314db6016869101f21d744cfc99f010121de2be9293235611a4830456f8ade15ac2f141058afa4a4c8d5906108d20412094c12903b104168d5906110ee15f4949810523d219dc9f292950d2246ac830936d01054f7e24e8420a6db4c444cb893690ef0134028804f234a4db489b4105a7ca46ac8308105226e013c0418105226e4fb491f4105808e07249f293df24e6104c2be92932356418404b806f00520414876819710ee020c44a874f01de4f9c2a88157029e469243bd1ab20c2014402991a5241a055c43b53e780de03ac34b82850d6e4f9a95fc4b5257d4fb68d59061009e15f49499295112a1d3c104920d27d70a2495c53e9861604e29f3d2b924194f4633a93d0a7cb46ac0199060a7bf46ac830803327bd380e348875d0992380a9efd2950afa4a4c348867527be4f8e98793e1932a24da9efc57d252619d48d5906100aa029494a86911fde3fcc04188951bae10dc21c84cf09a213249e8457d8afa48fa9eec06b27314f563238512a29f19fc21081d7093a09348a753d1884610842f7851f095a251448b5343808a030a8e3c2ef27a915f694a91ab20c223648e390af005a0854906869b26864f4489b80f3051215f40f953db80e6211a9e8d1ab20c24f4493993d708c64a1a9e8c44b2356418422c845b250e4a443be93cea6874a5410a920d0d3608ac92c91ab20c2471c857802d11b24f1c89b93d126854f6633f8420a7a31d3c0f9929f27a14f5e35493aea78f1a6c01680f3278d4f5633e81d8a7a719fc9a953d1850a0a4c8d2538f892e1b8246cd1ab20c2014c10a920c8253236409451c98a6a47228e3d295042a483434d91ab20c2014c11091e9045649648e3877d27a207cc94f82850512469489b806b271d4f468d590610062239c98893b18106112c9d893cf8c8e14628e3d1ab20c24a1c2319295042a483434d91ab20c2014c11091e9006208ac92c9287279244dc04b93cf010622543a7929f234a01ac8e353cfa356418414289b0a79b))) (q (ReplayFast.packedGroup 6 0xabe316884285570abc1cc82aaa77b1b8c99053b18a3e24529d3c74126ed4e86314937787fe1a8a9b8c94511a14d4616581a4a68317fc990533987924c8298cc90305f14c4e31689b891fb0a3c47e84dca52f1a1c1b6c36d0e394a563ca852aa5270d1c0388328922f1e5c48b529181b60692943c28f24e7234c47d525987120be291fc8f3051d483611f825ca3d31bc42fa8826a3630f5499051af892212b28d5c6872705246605282a9055e08f4983825f03a208d2102c205232922064408918a3531f543ed91a58e121bf433651698d761e0289bc5ff07a618a41fd932110861a8c380913692c70f4c8b448919122258a8bac5ff105d06961f2861f029a1f340d2833922db242c46751698bfe42ba8b0c0ed21fd44de3568142a1bf23244b150d18a421612864c49109b942be3869320a0c30c3c391501d91121372808c6ad0fc1403e35992d69feb0e6413d45bd8b7a12b27f9d34d0d5a4ef27f7c53b0bc539e6165891085d70bac12f49558246061a47ec8fd12a934f64a288c49a4f1acc9934d258936178a49bc1f9054d2366039888c8b1702b406981a31a4a0c9e45788d084a7094c193806100be403a193c253203a0174808425380a2014c02a9174849f014c22d86a10327020c73c843882a72cc459280db1641053e01e91c726064ce2082c045028205d40c985e28163041405881530b160c2c939814f0d42483410a923e829f053c8d2923f020a02c42c5830b24e6054c10a822b126e483492c88950e9e260a0a7c14f04a64f9408280b10b160c2c93988d902a6033c3928fef1fe601ac49b8897112a22e43a781d703b20edc91f8215045645f49069259215e4c240f982e5049e0c9c44f4937a1924f9449b464d8e96194c3674253820a02c42c5830b24e646ac830845302a647a411292592356418408280b10b160c2c939820f241a1a849f288d904a626c444a82850e9e375c326498d8d4207ca4bdc7bf0f720b549b8464d93064c2421c864d2349162e0a986cd0d96112c08286a5016246ac8308033247e0a74115822124b247a433f874b0cc624dc44b930f1172108c8e381d90a5a162c94b493791b2094a326c3210aa2193246cc15311b248fa0a9d29302a64a5248bc11105c1054e0a993e723d1243e9ef83aa917701b48b4464d834e01ac3264253a356020c8304153a52602c406781050e4a46ac8308fef1fe600c40a9927300aa1174129806d241a020c39bc6770062225c44a88b90e9e0d7c0ec92b9076e08fc45d4253a3564184949815324e611740188737215e245c906890f04a5245e8d5906108ba48fc01880b1020a1ac4152821124b215148d590610cee00c444b88b903b2471c69e82e3252e24dc8b04737a356074405887370209054e0e880b1020a46ac0378153215e1cde04b917d046a0a940754153820a1abc058806f0e6e46ac830803102a6243e46d93110a89054e08280b1247e1abc0378737235641840188253241a054c44c8545a632020a0a9c0b1020a01bc8b48321053a1abc34b8551235641842a280ed1aee46940cb805102a5094e94991ab20c200c41af824f04a6093433b81d9020a02c491f829d03a2033c3928fef1fe607ac34a823711761d3c4c986bf0ea6103c16348bb8d2a014c95c81f505960f8c44fc28f11f2227a450c4010c62210a085c4f309f6042a3dec62910850c2e03791de85ff00cc9ae9338853700bc9638f79133104262a8832121a103669878053038e00cc33a88790846108424a85ef09ba4c7c48b40b1816243248d59061226e013c019829b010222543a79341241a04240fa923f06420bfc949867501b2103c1bb40d9816243248d59061226e013c019829b0102225c45c80d905c60c2c8d842ffa47e08ac058410981624d04906869527f24a4a058d0c92356418489b804f00660a6c04088950e9e225c45c9341241a04140588109064207d40f8864b0d2a1ef2084d0c92356418489b804f00660a6c0408897261e03649a0920d1142042432586a10d2a108c2109273252614b40399359215e129c9d341099142036408780b124b243248d59061226e013c019829b010222543a7889711724d04906810503e648fc14282ff24e601cc0b2857325222044949814f02110bfe86491ab20c244dc02780330536020444a874f268248340f98285247e22ec45082ff1bae04149a392871086110a17fc2ff01b2043c86491ab20c244dc02780330536020444a8dd70e9e4d0490681050c6218bc0b2807324e61a849a381f3250e48fc1428442914302c492c90c92356418489b804f00660a6c04088950e9e225c45c9341241a041445091a4917702c492c90c92356418489b804f00660a6c04088950e9e225c45c9341241a041445d832107ee07d43258695247e042494948bb917646940d482fe91770a6c9a0920d06562ca2450c32b117626340f887bda5260a1491f81098ee604221b6c6630f7d0bfe06c810f219246ac8309137009e00cc14d8081112a375c9a0920d02be058c039855124e61a8421c414f8cfe19d48f49293044248fa058c40324b20bfc86491ab20c244dc02780330536020444b88a101b204140be8189036e42bc04780b1093a129c943814f0a2d0bfe86491ab20c244dc02780330536020444b88b9261e036417f804923d219fc180c42321be076217fd0c92356418489b804f0066) (q (ReplayFast.packedGroup 6 0x3bbc25583a5072605dc33786890d0e09e47ab8f99063a3aec0258469152a14b42118935113a221c8e38f7f197e0204029805106d932fe0ba817701f250e47c34b7da1aa076254ac17502ee08ec9d5813c863b3e647ab839302ea173c1d085dd00823cbc2a6831d0a6e0bd46628d7301522df2281c50328763e2a522c17902f619a48c9450382a23e3c25583a502f20e4c0bd8503005207240e586590cce09e47b186951f0e3bbc2f085cf097a11848b187530e39140e7c381511f1e3bbc2098f830ece42fc98789950d2611847b641519dde12ac2f081790b9e05ec0a88a950052104c7c18a451f0e12f4253844d15ae32fc7c584831d7603e402a8d690ed6140c7cb4d699dde129c3328681074a0e4c1cd871d15de09e4112886d08222afa65fc58f1f0e175c2e786490c6e2baa522ceef02f605e40a88a95005200dc2098f830cca1aac2558681074a0e4c3bb942d1f16113c65f82791eae1c7433f849d084224d444e8a4526f63aea522c17902ea05ec2408a4514fe02a49604cbf88263e0c7c5844f006e19a436784811d760154112820f1efe3d8c04191ed112a3e743a78dd713692a560a886ab09561a041d283930b9e07243338279197e3e2c54a877708fa1c6c572d437105d2a561c983a5039209e433381cb09561a0477785e10bae0e6c2e78f87097a129c38e876b1f2e0aa43518a9515e61ccc5724cbf9dde07247ab803507260e9413c866702a21aac25586811ad21b3438e849d1b86112c0e48f5708e63e0c33f8cbf125610826b4c6811ad21ddc3674d6983920e4c1d282790cce1a047778d691b861c726b4cf870b1e05d42eb839b0b9e1dac32486a30c6e29445428b11015e212c574870b161932fe0e58f6300c21a840bc81770e9e375c83884391e7e15440b48b6b86424c22355c17902f64e52281c4c90ebe140a143c65b0e41054601584ab0d020e941c981511f160a1c3b586d50d563aec021804104f23d5c797871d0cfe14d424e8425126a221c11793051efd1aae14386a509561a0400980150daa19b43b581511f1600ac77784670d5626247c18545136301542338897112a4c3c6eb937926ae3e643c78f9c8d5701e47c58eef1f0e370c5b5941e850f05447c5802b1dde1aac75d8467050e3e1c2538b6b1e5e26c47ae4b6b88ce00ac0248f5727a626c649a889d0a890db679f92931ec50a1e0a88f8b0d563aec233802b09561a0477783a507261ddc143804904f23d5c33f8545112e4c3c45c93790842108c0ec8f99093a14b4171836c850f12ac3bb81511f161aac75d84671f2e00ac3408eef074a0e6c797804b0a8a225c98782871eba192c24e820f03ba3d8c154871d1362509432d82891f064ebc78c46ab82a23e2c77783a50726173c2ee8043008209e479785490a6a086c7cb83a502ea0e6c7b182a9284e3c641448d69197e02a45b541519dde0e941cd81510d4a1aac3548f971ec60aa47c194251d76010c020943b1b0d5096030817b02ee114c9e3942482a300ac2558eef074a0e4c0a8804100923aec13c8f5728923e5ca26944fa85a3e1aa26c0f908c63cac9e98f83126a22f444e8f3f00a20202a25c44b08ee11f47c18f2b1f0d512634085e10b9e1dac36a89bb0e3a11f425e415189561a040a8876b0daa26ec23e84831b86507e02581dd0e390546797802b09563bbc7cb941f00863aeca168f8701f2118c7958f8308ee05441078f62a85b1a043bb847d0d9d507e25586810096120c367804b09563bbc3bb8d879f0e370c2538f571e5e0e941c9839b074205ec0bb821b045e0aa47bf831501ce0bb478c80f516f126ee34083878ed61b3a0a8c053117a26ec1c38f3f0aa23e74083807d06664d6c0a8494f82f205dc0b044ab9dde3e4ca0f85e10b9e177433c84ab098650b412a8f5700923cbc4a78f8b0a9214d463c494f80863aec015894f089611a42298d871f1d253e2108935113a05d45e780a900fe015402980511f063d8c4a78f3ea85b173c2f084c31dde3e4c1c983a504fe50b26c3c8471f0532d65ad8cb50156361aa23d43b1fb5511697a8f28a88750ec7e7544188e2477a03ec05100f950fe97a8eaca87b1134761539982f6016c02f8ead27323ac2a1dc17502ee50e632381baa86f1a0c3674087926a22740435435895611a42105433889611b41858fb8a863119c7da542f82f605dc15280f0a72f01449cb542d89563012a15c8df1ed950a62f085cf0985509e0bd817701e150960788f18a83f0e4c1d2827f0bc2173c7c98eef284a130c7ab82550956507aa12ceef1f260e4c1d2827f0bc205e40ba85cf02f6072401484c309562a0c52480a913d5508e3668488a84342c4040541f82f205ec5408a830051507625284ab1df9276e05589da92f318141e78978a83702bc0c254198df61c1c336540b89ca17a405781851a7a502aa0bc1fd0d71248e4858922a82b2084a09c6db0bc550460ab815b005116262c4858d0a4216baa07c313277d503620a84baa81717a48d754098e0a1be433654078f5a1ecc33654058cba19443df54038d521a5a4c3c5ed280122ce459898684c302f40ca425b84c20df412d53f985764fe2a00c3bd015206129ffc519097d4ff6824845324b94e0e3b69382a7f711342319032a7f307e415553f38dae126a9f3c3d5105d4f969f785e2a36318348d853cf876248329dfc68b03d1) (ReplayFast.packedGroup 6 0x41da53cc99f0b9e17844cc84c31e0e0a5c7e783a5072605d42ee943b0082010c7ed85491e6e0a0429a8cdb1c9a02bc6c4499fa5ea266478380ef1fba0e940bc839302f63ca47bb845108d23ef4769841323be00a44cf828114f13dde4cc8f0702f205ec96080f3011a3b4a53ccf2903963ddc1d2817507363fa4158828913ba28f40548a78969f3f6c4f4c297288526660778fdd052e3f3c0ba81770cea27a47de91df1fd22d3c015803f008a3b4c79b846921aa10844cc849d1fb603244c486470a360b0c0df50d58d2219d49f14b4f81de3f744f48fbd23be3fa434884130cea05e40ba817b0d56030c46b8029063e09347bb81c91e523d8402c8289007a43524f4c0ef1fba19d40ba817b1f2611444f4849d169e030c126826d1ec24b6e01e8b5fa7b224d444381d6969f114414b8fcf02ea05dc01f80451da63cdc02a829b28723f6a4f4c451052e3f3c0ba817b018a00fc0228ed31e6e015414d93d51fb526261d2839302ea05ec06280c9008e09ea077c2971f9e03bc4c489e91f7a3b4c5a7845300664bd479484d51fd21dc428a849d1f2608841158f611f4e4f6498192da969f0a5c7e789e91da626247de805502ee3c1c25582151eee1a8497a8f2916be03cc5a793b4a5b719fc0ba817b03ae4c1412693431e6d2d7e22989e91da503be14b8fcf13123ef44f48ed31f2608541108f771ec200c414b8fcf0efa145424e845301de4f624f4c3a5072605d40bd8227045a012c13d803f0185235e0bc817b039601d4014446b807e031214bc4e10b9e178425d89e91e5211ac7b082971e0e1cdc889824d007e3b4c07b8463009e19fc01e88d703ad27a64f48b5ea1ab43540eb4b5fa5ea01b47bb8f9302ee2d7c753c29d01d92d7e7de86a100c24bd40318ed308b205dc7f484c9279603b24f4c2971e0e13847c9873702f605dc03782b301cd1cde2f081750b9e12ec064446b852e3c1c02384e10b9e178425d9112852f02942358f2913d21cdc14b8f7693d327a42318ed28e6f1cdc4f48ed301f211ac79484e1014a2d7c7ee8ea7044212aa753c05303d601bc035822528552d7e4f48ed301f200b40298cc501011cde4f48ed3005a03e42358ea702d63d845af8fdd08da19dc96d8f7700a64db439b8080a5b711ac79480a5052f05ec0bb806d09560a5c07350b1852e51925afcf6113d23b4c01680f908c64f4c7c98935042a22747bb8053010127a62358bb91e51267e0bc817b272911ae27085e10b9e0294260817902f603d42358ed3133e13342658fe91f7a104c35780690ad2129c04589e90051267e07a84e10bc2173c05284c1094e2e7a235c0f509c217842e780a509820e941c9817508d6267c025827f00ea2d7c7de499f88d600b423182090afa3d8444b930f27a511ae231857d216203d40278f7708d63d34016857d112e4c3c7c9899f25b63f749e982211ec1267e016832b1f4e08ac7ee821d1ec21d9c4cf446b9eee00b4027846b0afa225c44a930f26a61d3c0fa8321268d4d4e325935288d71164236846b1f7a3f7445e8fdaa68f22546eb817902ee4d1c7de807302bd4ed69da857c80ff112c03f499f88da1a544cf4b5f89962d7aa33c625034550ce22c9432a8cb05ec0bb806d01e12ee603192f4972351945c888571771519642a886f172d518e15480eca8c3175ca2fc39b0d4551767c384c91f05516e7c7845d1f05516678e84cd09963efaa2bc92108095156202945391de24925afcb4716be02bc5cf5451a8a2514c07980f51d8d514e75580f71df951467568edf01f23c8278ec5e10bae173c2ee8f21000e132478e544d82ea51260bb81b8a86305d40bb81baa8573ddc7a68fbd1f4e3f3c350845926cd0e1e34086a5070d509e35486cea7d335cc7674f01901a3afa770c17502ee343c77094391e013b862ab824e9a1f05e40ba802f1dce4fa47704cbf850a03b218ec04b074a175c1cd85dd02ee3bbc18e8f1901e603d475d8f8700ca019c034943b1e7e0a9c7c18f8b0b0a155c4d2c9a51a1e035c6a149a581a6308a18ec06300de01ac75d80f91f0e3cfc7c181750bae17740bb81bb197e3e2c2c28557134a2f54285831ca81f2d3c5b44fb5a81e11442328fb4a81f503c7dc54258156507e06a8edea81f113c7eb53ed81562bba8f2c67723c94ebe36a9384a757132c78b4b5b97322d0c0578b5aa3270e941cd9192a72b07240218028a6f7083c13c535787260e6c20885cf0bae1924949c17502ee06f28c9c2a9284d0e161c2871aa1ab4abc0f94f5d88a650c2572c3930b9e2b92773c031005a3b9a751c049281d370e02a8ea31aa9140e1cd85029b0f11a42308ec69ae711447614d698fe63b6a662c897261e42fa5bec6630e412a5602a93ec8a8b50ac040450390861d1a1b6c02d0a890d5e02a843886270c4c0a043478daa42ca0a8c4110371012e025815110163e3a18ec0ab18f5012e0a88f8f1f16012c230943b1f0d05a60bc81770ae60582025c5031f163bbc2f085cf009650ec7c384bd094e022c633404b82a23e3c2818675063a00ac7c58eef1d7605a41a3880d00963dfa1a3ccbf0101012e44b88b9261e00ac3f98f9d068e012c0248f2f27763e643c7830d0f7d012e01581751eae2df40254347a61e00ac9b4416982f205dc02a805300a23e0c7b18f3f0ae605a41ab83471f3a1fec7bf431d8a0600ac7c581511f1e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d3c4cb92b9023a3e0c873872d1ed90476025804d0d2a0c7404088950e9e07d41908dd7073601ac2eb8fbf1e9e261421c8ff70aa21a8c3f240d98afa2ddc0018545010e1b54025806b00da15f4026831d023a036477d8f691e8a00b404088950e9e4ae4995828501de3f1a06cc31d009601342be800300da01ac04386d50a8a331408e800d0d2603647728eeb26ce3b8477a40d98d26033c0bb802d0102439c44b88950e9e375c06c8f3b197e4ae206cc6930872186c27080870daa1c940b5931b0ab63d8c95c9309050a052c0778ea901b104767dc8f031ee63d2401686a1130a02047f28895023a03ba662c545010e1b54025800300d601b42be8cc519b6343c7dc8f731e9226140778fe49a1f15f40018cc50096013418e93610afa000c2a28cc519b6021c36a804b00d601b40778d0f1ed23d149958fc69a1f012c001806b00da013418e8d0f005a020444a8dd71a6f3cfc98d8f9c99b7012c036804d050a34dc7dc8f6919b64ae269bc04b009a0c7469b8f031ee600b435093c49a6f012c0268d5519b7012c026831d11ce4c44040802d1ddd3316a198fcb08ba3ec22a2c0870daa012c001806b00da15f4026831d0eda151469b8cc519b60a14229831d009601342be800300da01ac3a98cc51b123c0c7758d0f0d264ae43c7874f1e1e264c33986be9b13012c001806d009a0c740168081112a1d3c7c78d55a5723d8a69bc04b000601b400d801d00f2021c336868904691516043876d0ea61ab42a28fb91df63da47a28fb11f8e00b4236942126551516687802d0a8a114c7b98f49130a3f922a2c68f08ba1512687cf031dca3bac788845d1309336e043876d0096000c035806d0afa0134006831d198a336c0168f031dca3bac22e869326ce343c77a4cdb863a012c026857d000601b403580870eda33147c7865d010e1d4c36a804b009a0c742eb839b08ba1a4c0409311132e1d4435f88430ce61e3c7cc4cc59f723bec7b48f451f6200b42368081112a1d3c9958fc70ffe1e3c7e140038afa000c7c14b4f8286175c1cd88428007000c2be8f8f169e20341058f7e969f00cc22e86930096013418e8081112a375c21c85510e9e01e403b81771ec634dc9844a958cea1082101c1430e31000e2be804b074a0e6c7c1800303f60a9a001c04b00f208d4101831d1dce15f45bb8f8f0d26439c5a78079010e1b543a587530eda2a549d5800296ef114c2348fb8969f516c7c18f191f1e3e5c34884d521cd2d0e2348f8e94f31a6c0f982891e3115f61cd804b00de0e9403a82a7009a021c2be8a791f2e3d8c78c8f8f1dde11a49e34a798daa1abc3b6874a8afb012c0378f191f1e3bbc7c3846d198a15f24f4d0b11d59278e3b78976925305d40bd8928933f1d7472849778d620a649c4435786ae3f2a494c273018512ae06a8f1c88eb12dc8894357889a3ee2189c7790d021c7214bc3930b9e1c7c38e8687105d05860bc817b0cca199c01440ef8d5a1d2a043c0ef052e3f3c0b08ed308ea3ef42408fdd0d2611fc7ed844b02f205dc043892b1bae41c43fc8f4d1fe220440328fa70696057a043c0ef052e3f3c0b08ed308fe3f6c0438f610cfe00f4225817902ea108c998852d1e6e0c06020813a82c305d40bb81611fb606ec14b86471f9d05860b08fbd00aa021c7b0803d01de112c04180ef00f205842c7848b1f7a021c7b0867f007a112c1c985cf112e22549878dd726f2108c6aa8fed0a5a3fc4341835683cb01ac97a4161810e3d8401e80ef0896058404181e51e6e021c7b080ef0cfe00f42258175112e066e98788b9060106660cc819b12ed079614b8fcf01de11cc7ee84711fb6112c14d8161809a013ca22408781de112c14b8fcf03ca010c0248ed31e6e05847de847108e63f6c7ee89290956021a0b0c1e500923cdc0218ed3005603bc22582971f9e0e4c2e7805506263f6c23e8fdd0cea278c9dd84231fda14b434589e9112a375c0b0931b1fe20d5e3c7899e82c3079407782971f9e0c4c7ed847d1fba112c0218ed30d2627a444a8dd706ae1544006817902ee05824f4c0ef095607940218ed300aa00ac03f49e381de12ac0f280431da60154015844b272105860b08f4c895707940218ed3001a011c78380f328890c4e0f2800d008e12ac0778043084e163c110848a83cb0c4c0f28fdc933f4c843dc48dd818a0c72189c0ef052e3f3c1898ed308fe3f6c11188111f4d0c4e33a81c901de112c14b8fcf02f205d40bd803311ba3ef4209847100523f6c026829b1e6e020c44b930f08464de429683131fd9237607780790d76109c4f4848a823b0a1408e41298cfa0bd4094411d8e9e07ca077cf93023a03bc14b8fcf0bae177446e8ed300d20194a1d8fbd1e9a3f6c2c2931c91bb23744ccc17702ea4ca246ec9e91fb623747d3881104423f7246ec11d01de3d8433f8033009a00340bc817513d23f6c0418897261e22e4211933103b214b479b82e302810476077800d003a0a5c7e7839b07420474769846908a6119c7ee8fbd1fb61aa446b80731f261df411594371f4e0d647f687f10d9e3fc432a88dc83cb08847c9411d81de01a47de844f169d03be14b8fcf01de3f7408e8465288d04764cc8f0701de3f744cf92f51e52023c33a80370b9e178426183a5072605d453c8ed301e62d6c5a189e3050201240f28f3716ee048c08e8423009e) (ReplayFast.packedGroup 6 0x3ed421a447582a2021c2ad8475045e4d5a28dc05d00be3da20a8c51b02a201a423c896482a3146c2a0815112c9267e23084511f610546a1d81510a820e6c03383a500c60a9c0bb8f831f0e3c6422b84cb1b9e34bc0698b9a82a305447c749658f96012a2a0c51b0a82156e006803f009515064b2808702ea05ec2ad854092cb15044a7c44b0869237603084a2886b3d5c01e8434910f01844d34545a7760bd48eb45418112012a28dc0031d75133e35080610e9e436c0f941d7807a19fc0eb42f39f063e5c0318f1909aa0a2460f42038e1e03120a8c0031d760e6c1c9817502ee08bc0a841ff89aa3ec20ccc06f25e9052e0ba817b0ab5047603690ec8123007486640038006021c0a58f8308a606647c3811d0066080c7cb8091009607fc1794091806602440a58f8308a610d6043817502f60314061849d049a09dc7ab867f16bd080e043803303323e1c048814b1f06114c02a817502f61a64a2e8f2b21ce10dc77780f71272030c78c930f117209dc8a78f5683ff1a9c4dd411d83323e1c048814b1f06114c0018033023a1a9c17986aa823b07fc001803302963e0c22983a5073605dc267811d04063c6403694630036007404386810726173c36a876b0cda050c3c787190e363e6424e824d04ee19ec5af8f568407006c00e803303323e1c043814b1f06114c02a80030d020e4c2e780f70996020487388970c961a6498784211f2e127436a876b0405047600184cf03fe00cc0cc8f87010e02440a58f8308a601541d2839b148a058428d8081112a1d3c6eb89b51ec6047478c933d09963e5c21a876b0e96154449b87e68a3715147c344cf806606647c3814b1f06114c7ce869d05e6133c7cb945d0a82439a267c14b1f060154043845303323e1c001803305e6133c7ce869d03fe1b543b5851b21ce132c3a582a51e31146e0bb80f71e320a948b844cf9f3a1a740bc81771ec6261479f894f0aa210e40af8941064246dc98442f39f3a0bcc07b8f1900da01ac7b189851e7d0bce7ce869d00aa020487388950996375c78c806b1a6d07fe00181ff006606647c3808702963e0c22980550d0217841d283930b9e012c18e8eef097a007400d80812896129c44b88951f2e4c3c3a786d50d4a4f04210866d04f219ec112820f1f323dfc7b1878f21ca3e720ffc199029601e42434199810e02440a58f8308a6000c0cc847d08ea3e2c0198f8300aa175c2ee804b063a02046e1889513623e743a78dd70d4e26d47b181ff00e216143f34199810e000c019814b1f06114c02a83a5073605dc0cc849d096e0c740408897112a4c3c6eb838727b23e5c7ab933d041e518c78c4199810e02440a58f8308a6000c3bb868102ea05ec0cc8f8b11ba00cc6e192f11f3906663bb84ce8297052c0cc84671f1506660a58003010e1aa4231944e8297052c1cd84130122235c1d2806f054e3d8c02980030d52021c0198083112a1d3c53c93931f2d052e209809111ae3d8c02980030d52021c0bc817502f6012c0148161006607247ab867f0332020c44b930f11724f640eb849d02950666340844b08c63e1c3bb84b715ca1c62048c003010e0244229846308ce3e0c7c38f8b0d5250b2048c00d0096011479780471eae00ac00182f31f06024410c8f7f23b613447c58051117a3cfa048c2f31f060034025802b0006021c0488f631f0e06647cb93c9110e3c620ccc6a9001a066402542f3801a012c0228f2f008e3d5c015808700061a0402a84d11efe08641798f631f2e464c4d38f1889a305ac98a88da899f191c28d41998d021b543b5819885e71b543b586a503330bcc0cc44a38d424362179c6d5002600541c985cf169e1d1a14dc45308c63ec20ccc719017e1c6a0b5c67f2609047e5938123163d024635486810eee11cc367400396863e3c019811f0122000c03c8f8702d6011c11a416b88ea021a08fc091099e104c00188d7008e047c03a8079074a05d41cd817725ea0ab4178823b06e606e208fc41311ae011c0228075285e3cbc7c3808702ea12dca2080c9049a047c027829b1f15047e78b91c91e49024600184cf006613440068545008e01140b5817502ee3a947ab86751e5e07144438f19009e020414d88971f164c3c45c8d7d084607640b4849f094614c417982e90246047c79f8bc110f202440cc488782ee43b22a2c17701ee43b478c454181ee2592268c03300061344043817502f6030c2a093030a8913468898002899f000c04384cf0daa13422bec49d1529156e13b80c289a3021c7c180550d2613440198081112e4c4498788b9132e15042a286750d7e1d4c14b4545893a12dc6be8f868a83021c126827706be3d5a268c0550066021c0ba817b09a2031423a80c3093a3e1c12682771afa3d5c49a888706bd13463498ea5014a05ac0ba80470cea3d5c26880c9049a0d7c46a88db1bae24cc21b84390842124430d84e927a1134633a8693010e127425b84211f0e24ac2a08dd71eda13cc21b44cf800601e40438f831f2e0154268802b099d13467cb817502f6031423a80c328ba3e1c244870f133d133e3498ea5014a021c0b58175008e19d47ab8e031f0e12dc064824d06be235446d8dd7126610dc21c84d1099e4f420a5c24d0195047603692f481b3003497a40038096000c0368f63000603642be8b771f1e00cc34a804b009a0c7404088952622)) (q (ReplayFast.packedGroup 6 0x3fa0f8c71710f5079631981c083af02ac0c2419b87fe1d0442041998c46210c41f83d90e4a40740d1416988024d920a7c38907b6053c202415187b608fc202838b029f0c8c145414b808e09dc0f4410583560ffc07640f182224fd201ac2f503b10026001800902ea05dc015c2c5037100260a78ecf0006002433b8eb5043a3c02004c105029e3b3c0158d731d86002432f80f1006a3b1c0cc8ed70d5a35a2078c04d0d1e238449c8995086e10e435f80f11dae13543968ead03e601b475b402b820a053c7678d73001200ac00181051d86052c347803511c224e421b843901e24bd476b84d51d5903c635886ad1d6e3b6c3e69308806b002432d8651029e3b3c043930f1172075c01a871c80573b1c0828ec3029e3b3c22b80030296002435580f10055052e030805b13d23ada078c17b02ee13242658ed701e23ab2015c02b020a3b0c004865b0ca21a3c0a78ecf010e10dc49c930f117200d42be871c81e30a7407841058012052c3578ed70736175c35988491db61adc75b83a5074201bc0398ead05623ac41b08289066604120a5c0090d663b6c0a78ecf029605a43fc8eca82970024357839b0bae1acc4248edb0d6e0e847588361287e3adc1998ed7074a0e6c0678289056204166df8dbd0e5236da004c14f1d9e054476b81050896361c9f48465063e3b2c75680091d62066c75a81c5007a07940f88205088e15c40a58eda840b015c0a78ecf0d22021c0ba817b001a01d49a78eb71d5e0a2408381f311c222e443c8035011e3aac25b80ca83e3066c082814f27d2262c75f8105029e4fa476784651d96112c22385710ff63b6a0f2c14f1d9e3b640f288071d7d079676c819b1d6a00f4082844b029e3b3c6c393e9063e3ab42328ecb00123ac402b867502a23b5c348800302f205d41088eb7051207cc47088b903b20b8c17a8eaf027200342b4419b80060874082814f27d23b3c6c384651d960024758844b063e3ab40a88ed700060e941cd83a11d7e082475b82b106b20a24195875b1b79052e0a787f31d9d04160a88ed703ca3b1c082814b1db106663ae86910d7e264c3a7800d009a380c76188d700de3adc3c48eac8297053c767875d0d2219cc35f8995261e021c0cd91631d6a3aac0cc814a820b053c7678ed70d223b1c3ae81f10cea458c7b68eab132a4c3c45c82051d6a00f49b48104840b05d40bd8ea3008e3abc065803b093a35f2082c14f1d9e19d41d485e102f205d42eb85dd007a108c0ec82e3020a0bcc75741f1829e3b3c001808704de00d48f28eb483cb053c76781511dae1a44001808703ca09bc01a8eb5117219dc9f041e582a23b5c0f8893f132e07920f8c1f1010e054476b8205029e3b3c14c930f03ae1c7433186910bae0e6c0bb86a3101a1fcc75f8edb27521f843f18eb10aa215c41a4851b08723b0a0ccc02b00920662179c12317b107c60a781f11d9d0a664ca81e5829e3b3c34881e4840b053c7678691010e19bc34486871d6a3b640cd899503cb1d6c7b6419b807a15147578175033506669dd8eae82a3054404386d503c905460cc8151029e3b3c33a8205091a15c4763844b0006021c4bb93890d2e3adc142804d0d2a1d9c14bcf6f03e508160cc8151029e3b3c23881f190163b2a0ccc1510896021c36a814f1d9e000c761897727123adc14e8199099e3ab426588d512563b1c01a829703af127425b8a95006e3aaa01ac14f1d9e000c043824d04e609bc7558eb5006a0d7a0ccc003050a0a6446e8eb682a3053c76781511ae6104c3e084651d9505460a78ecf02a205dc04386d50d0e1e3c04891df25ea3b0c75693990332279c53380d515b106660bb866d216629944f28eb701aa034c25141518ffe3b620a7c1991d86053c00180870ef21a949c481d71d6e0184142898d11c2088475a86d50d02054422586ce83cb175c281414f9dae07c40f286a703323b0c0eb8eb700c2021c00187790d0205ec0bb86cf089608ac75f814f1d8e132425193ad050a3ac403580f0829f000c04386810ef21a9c1158ebf04423ad4367844b0332175c1d085dd02f605dca1680e901da3b2c035814f040a16140598ed883cb07c476b81d71d6e0664761808700061de42eb839b074217740bd81771db621240f280e900d63ac41b0858d0666157470887291c2507960eb819903ca3b6c75b8ec30bae0e6c1d085dd1d620d842c683330aba382a0f8ced703323b0c0eb8eb70d42018404380030ef21a041d285d707363ab41588289134e13544c6844b11ce24fc21d86cf0d4e3b6c42487c71bbd075e10a80028333000c10a8003010e066423986810d521de436741999d6e1aa404380030ef21a04763843503323ab402c84cd05e63b5c14286d50442509c75a84771d96075c0f88002886b06647638eb7010e000c3bc83a507363ab421a8ed705620a243af8dda886b3ab402c86a9010e000c3bc86810daa4e2411082851d6a509c23b8ecb086a07c60f981f10d3e3b6c2248eb1065608ac75f44359d8e000c04381d791c2117c0a8c03d261e22e49ec81d7093a093418940038006054475d42f3899a4e4c76b415185e6012c2ad80870296253c0a842f3811205460a8843500960c7417980691f6a2cb2179c4350096021c1c3839b00ce0e9403182a700d20bcc7b144358ab611d421a808c8a8319fc96d44358ab6021c0a5815100d2) (q (ReplayFast.packedGroup 6 0x46c49dd531b8d4a4c6a9e2d0c11dde4eea9e0c4e901ae03fa9ddd1d303854ed63e693b38a3e0c9e30f8326a75b0904159827aa7570f9408053998a62244a9cac06300ce0a9a9c8d3912727206c45080cd0c621ab4838539190a639128e9c3cb057e0dd420881db06ea0afc1e5839707320fcc8e953798e1a4db67fa8410a6d30c3c0ca536787e20ad420853658cbe19943a35361802a009c09d5357994e4d4e4298ca2a69f0f2c3d9871310594d1e6ae88531ab14b363868780a58b02ac0c052b58782075a871c3c12569430696292cc865f438c19790c0a58b4b1420392c5268e0fcc1cc83970796076c8e9534788124b129a1c62d26ed383e3e38e0ea683114481d533d86ea1042962d1e9258a317a6e1c0651b854b161ba92c4a66327044134203840609e2962d1e918be4b141e58410a653035c675531da002419407c90f49ff740047fd80f5204d4c6e3538848a62b4b2413b4f4590be3d12051c3ab0bbe028a982c0d719114b9e13b929b01f54b6e42f8ca2a5a71dcc06652cda3d2317a962d1e9057e0b0472092c190be329295cc7250d454ade0328164a55f00fc13c51d3862a474c9625259a10e40a407990f6a2cf019c8b3523f80820c6a085c67f007a042a780c3ff1e0126ee38489baa3d3218c65251e581ae3a121aec15d06b945c606091709ad3181c6b44ff190c63fc24a5c6310802252a8edc7dd1091475e3959286a393075ca008d92a35f0f3c7f44d4d9a0a140c6a65195814a05fa8c9c6fb271d45de3e18725107145c60ed82c104f9458e3a285789e031d143a18f00a29f1bac73a513f8dc609727edcde71b4e08fc47985bf1ab603343928fdaa2771c3c13e50e789e63a1279dcd111e763562872c4f321b1436e2748e82a1b3362486ac0d51f61433628d90b1a8a64f3a777c70d236116fe95380d31dde16fc0d1507981aa26b283bd37f03ad41c696181429e5f0ffc3a282a90d6a35ca746cda50a063a324a5c94b1e5e35ca7fbc86d1d3d3fc64368e9c9fdb13cc07f4fe98e1621ea7f2c70f04f53f761d981d69fb7379c6d38e8516bf08fc5af4fcf87be36227e3c8af124a10127e1c5c90bb2130a7dfc1d106350b5e0e782d69f7b0e5c18a4fb9904209141d54eef82de4a9c4798eef12213aae3128eaa9e8b3d146f24eeb81823baa7daccb301a633027d8d2cd11a13c5e45888f0898f10a426c42d3847a09ea168c3e9034509860728f16826304c4130409581ae0f8c11f83bf102a05b42fc80a9135a29e445f88c511e6244445788ef05160a3c16882d301f6097412b869b03da1cbc26386ef006202544404fa781a60fa465f4f9d80da03aa7ccd3cf1f2f23bc4624f939996075c7044f83a266003489d4f0f9e1e19b411f8a9e9eff485441292169eef13a407f4f73832203049f24f6f8f720c627b4c0eb02d13d8e47988be9ec31b8c25d4f5f928a343a7a7c60309753d361e691769a5f17d43788d2e9e931b5413d4f4581a6356279fc6032585252e103894b00da05a279dc72d1a893cde32890789e5f22ec4a58071035d3cae06b8e829e5308fc77d8e829e33326c0a68bf29e2f038c0144f1185b21e6a787ca85150e19b2585cb09161619b2783c6e91b250b5e16b80289e030f2c95b92df05b219b277dccdf07d24a1a77ad23f117d3bbe145833103393bae30581949dcf4b2453c4d378fb634da772c1fb01ca0aaa0dfc0cd037d3b8624b849904953b6e2e785e10e6e130276cd2df227e0eaa76bc3df01aa0402769ce0d01aa348275fce0d01ae36ea75ac3dd1d693ade0ed82349d6b0f6c6dd4eb185b20eaa757c41309093aae06981a29d5305340ce4cf399e6075c7374ea58caa19443f34d878796361a728ce511bb2035468841e783ce09f2728c0d301ae3512726d2a90809384e00f81649c174abc0ec4e038f2a19b225bc4b70a2d370e03181689b7b123424280690d2d36de04e824a9b13035431181a29b0f09ec17ec2fd075535ce3188401109135a609a81949aab1d143364d378faa19b2697c0ad1a1f13a48d74a458de2291266dc0ad01fd3316122938e997f187c0d14b9b87a2030413f4b778e864e3a14cc2c103b60a6418a4b5f81ae0a3a5a7c14d1687187c0d04ae58bb212ea53cc5f92801299612092a2948b02b412e49e989c201e4081491d923a23c24f2c28f11e6247a4ddc3cb056e079c4dbc24104f51cee39d873f0cd9162e1f4858a821713f4085443b87e210ea4dac3bd281526c622b8e028cfb11848b144a3856e128a01ac67d0069267e270945886af267c1ab407d805e01f222ac05f08a9269e03593b2931b014c9f548198b3a4b9a086c17102191e3640c878c92e320644b8409582e6025243cc2b310f1262e1de86aa84ef0f0413b4977807a4f624b2c0611319253e2339378926f0efc8f447c188261f020a5c689029503c618180f091bb0f249a048d78c1a4f9a44dc3f513723d7c421487987fe1d140fe92f28ebb496412b46ab8bee506a33bc5f71136506a339c063046904ce09981948afb07e48ca455b8c520fec42145458bfa143c324451b87621012281c5f32801075e2fb81d6899f128c336881f05b24ada251c1fd0e7e4bca23ac74101990c9e4db81a08203068c193810088770af421ad2d308210d7e1fb893685e712442f785c485330e7c1c781db04f509de2fc818484230fd462a420589f6) (ReplayFast.packedGroup 6 0xf3c40d800b051a0b541fc8a9b07552a767fd931d01e603dc8424a9b8c1a0f3c8d888d720f64da2146ca9d051a08fc6598e911b42361430683cf00160d8c8d888d70dc60c3c0ca80a5219a391466e8fe9153639126e4c857194d0a36748828c953b3a440e08da11b0a0f3c54e8dc91d3f18340ba91b127261b540664dc99d22372442b8de89d230dd40054e318c1221ec37f93929c1b02a48c44da180160dc46c28da103623834718800b1fee369c72183b106c63ad42028e17123e369c1d88fda9c63218c6c28e311b413a366e1808c8263182c1e681309c6306c462f4e299d42215c7214e0d994a36146d081b11bab317c4288ca69b43002c1ba81c09b0b002c1ba81c29ad71e3c97587b895d7149c2f14a878f6a3d3218bc0ad040903860ba92c30c162baa005c00b079a05d4070881d150e18348d883170802033496f86d52725336e9b88d0e950f47a4543498f862a1a2c18c40e1994e263c42b80e119b633764298e4099b703847fb800b1b92361411f83cd1fd22a6e7148a531c612a1e0708c5e931f329c4c78ca494a70fac06b87330c4213a424888fc931f03844288c5e914b0efc12e91ff104d0c5e0e080e1801606c45f9800b036239447fb80e1062e3092439ce15150a383218bc3171819170611f8a84883713a466d425b81a6096a18bc23f19462a14644425ba3ae3aaa070c00b079a4e6407041ef91a60e2a0a3c9cb10710436119823b00ce224a070c00b01c2309207dc725250d03860d88ff7181a329c5f9823f01a632243998efa81273664652400b80162f5a018c41107e606ea005c00b03de0f3c07d8979105a20bc3718609131d002e7fb8d6b10e6379405483bd153607bc1e780fb05c625e4416882f1bc21b8c2f286090a06375445f88c509f622bc4778945135a12b4081825d04b6343c2e08093009e00c420d838903a20c6c18b811b05aa36ec0ec88d5114a002c0708147021921ce0f783cf01f625e44168fe90dc621cc4c7ccdd077a02a411f8a8712d73e5c12e487381f607bc1e7882f0bca20b43718fe912f23fdc6b58dd501522a1c46289451a1e37620f7cbd710e6070a0f6c1ef03da2202439cc25078605b407d8ff7131e369c8c983bd047e294c164896b10e6369c11f83e31222205c7ed8ea092d70ef445f88eb02fe25ac12b4a53877a0c5c18c81d10236294a4c7cc25078603ec1e08cdd015208fc53c88c511de095c0e8831705aa263a6cec23f04ad294e9e2817e931f05b440a83c119ba02a411f8a79117e2314477825703a20c5c164891112f70f8c626496b82363efa451c62f035d0a367fb8d8510ae36a207dc1c31fee0f0c146881b0f5a1ecc07d83f5037650c406688a10c624b7c35688a314a632f444d940710f61ce40648ce30a2e428c67c48a381f60a340dd80cd11421ab439283c307ea206ca1892df0c621ecc3d687b51fee25ac4c78c0d047e228c4798c8901ae03bc14786dd07c625ec626498f8376033445086ad10360f0c1fa943125be1ce4512940692d71ecc3d687b507863fdc54f8d6b1bc2226ca0380a90be6140c6ec887b0e7223146ea8de5128a1bac68740fb81f62f5a1aec2d506b903ee14680fb07e61ed41e18ff7184a4c146068323047e324c6538ca30a060fac3958ef4851b2f5c612896b19ba02a41468e9d23ca439c6988e8509e61cb495289ac90e70b5470b428d83763094439896b19ba02a41de823f02ee0f0c1f9881d14f222fc46280cd114223cc47787250f1e1ab44c7825703a23cac973828f051a01e41f181eb046e385434182d516161b741d5496b87864e64439c96b058a21ca6ccc84b194d3536317815d035d21ce0dd83f310e533767fb8c0c99670f8c1f58e18950b1cb477d48a391d622fc1de80a9150e0974371887a8eb30fa495388f303460a3c30892b8893f13a44d640fb893e2a143da83c31fee4e4407d93471146034c11f83bd015232cc74f8e910be6140c4d688bf118a23cc477828f0eb20972659ceab119a4b244298e8c914733f4192c85319f103ee7f480fb06470b1420840fba72208fc1918cfd19663ed46718eab015a234445788f901fe03ec14584f500f207ac16282390d9a3372191c3ef01924e4411f816d077a02a44518325150e22fc479828b0b7e35746908817064624422dfd2a70b7e3aac70c4a87877a140c679432582da4e440698d5d1a42353440b87c9117e24441628323064a41fc847820720dd2a1624f87b5078633046f080a90a0623144578a851bca39447f68dd8950b3fa47288dd91eee3752451c4092101127e3d987ad0f6a206c1e18ff7197a2a1c5428d051ad6367406983e90be6127c6d288531b520fd445181a3119a234446792c911f24c5c8e485d70c5a36846cc85630e5a3bec6bd823d12f547261fa86a311361c9443d828f06fa47222b1c7cd0a3e16440a68562893f3fdc65e83c3093e4e6616293ba893f3fdc1e18fe91b2602ac3da8d9d0be635ac68283e901a605b46d488170c4a3aac46688d1259222bc96280ff093e4e62873c8ab21ce03fa9e2cf9704ad4cc64649330a7770fd4208539187d20fac6ae51939b4e02a467d50c18e72464a7fbd0c1277618340ba91d310360f2c9e387011fee070420092df27253fde9c893c510ae3fda9e4c63125854e468e993c51c82430456493bb0c1a05d41e581c1278e1c049c853c7a182)))) (q (q (ReplayFast.packedGroup 6 0xd7c65e8cc119fa337467580d70e66188441c89c9263e33e40f88ce299f3124427484dc997b02544f4809319f2329c0b983c526a61c3499c882d0c0a1e7465e4cf9812a332e1e281f0997b0ee46268c7d19260b2c0eb8cb38246439a555c1dd017e09f24f4c09513570afc1e288f091ef1c2c4154095812a303247acf5f118922d698c88b48d57008400980c2883714341c4c6cd0f0d02560e1809517ad0b963c787e2850723b489f4095837602541e489ab1fd20324172829f057a11d405483bd07e2002c1c48df51c0223c435585f71bda22fc46287c907ce270c4578945211e1f943178df70c42343c20d88390dc6033c26a882d035e0a0c841438987923fa415e80a9077a002c4e588c5071223bc1c188f704ba048c37188f519250e261e4829f06c63fa415e80a9077a002c46288c3128a240c4f483891556048c63e8c93191217dc3028d0f0dc64ce2555c2fb20ce1e7409e8a4f8c0a20ba4f4c8c511de22fc77883bd02da23dc0f689109357025417289ab019202a415c8ffa9397075c63e49ab879205dc1f8881b25be38c49ab4971879220ba4abc3fb23b50b9617281ba91e30fbc3d2c3730821096e1f4825a8f3f1e7c3d2864e9163048c372c7a705f516e6354866c8647003407542e585ca070a173c3f91a99095e17682e712ae095a0b8c3b702e10b96606809507920c8c0bb881b07e64b7c71880c9197a033445086ad0c62002c172873920e217942dc8cc71b6637d46fb849f81ae127a2dccbd7076e0f240bb881b07e64b7c06688a10d5a18c439c90710c0a4e641b185e50e4a500445f88c311e6240c2dc8de106e6048c3d392ca8b73206c1e480cd11421ab40bb83f325be18c439c9071001618149cc823f081e23dc18bc12319250b96005809507920c8c0bb881b07e64b7c7188cbd062e331c6fe8db305ca37d41de84c5a41a3e5c3554317984a0edc1f9809506460f240bb881b25be38c465e823f098a33e467185b904ba23c44589329062d131611f83b707e60f240bb881b25be38c465e8ca318fa1bac4b586aa8647303404a83c907e6002c9ab8fe91c1a03241918cc7198233f416283b7047e205c1f584111dda0dcc6658cdd0596423c26286e3267220b4302878f280a1f8a191c09507924d5c7f480c906461b94612800b1872383411f8ef1077a05b41b9835f189a31f416588c70d5523de1de817f20ce231409e88ef0c0a4ef412e48f58c0a4ce2372c40f0645170e30287be864702541e4935707e60c8a2dcc6e30dd621ec671435f996636ec1f38de885df0b2c62642e58dc61bac43d8df483db0ba412b41d587da189415c83f103f20dcc0ea88d3139610441c7839106b645dc15441d586e60ae41f686251cb20684067814506be0e7c2be4095812a06ea022c04523c1025604a81c283a70f6c28d409d8546027204ac095194905c645f88c5122223bc0f64095812a2f5c606817103aa4b6c1628c2514f2231447788af01520efc00581d30d9230e411f8a79118a23bc1df80a904ba1b8c12b800b012622843ea87bb1efe0bbc176908d135645320eac3f303a907b61c482e504ad074e11f825703a609720eac2b908220e3c1c8857d034e0d7a04ad2b9012a2f5a0e9c6e303a21e1c4f4823a82e70d9c626417180160dcc95c8aab25720d8c1b98c0d1b3202546608a4f19961e8c67580d707c60b2c11f83bf102a033445087250f860a3c47a88f712024ab443a890b05f2170c2dc817102e60cdc0e981d512e2209c37281ec812b30346268a21184a025464452cb85f60e241c082cb1b763afc14743858d0e0e1295ccd9908ea4b6a952c23f0eb14a1e7d88d8892eb1a0c2a64923924625d28ffc1d104f9248e491840483070ee42f98123030547960e886e304f52d3e1f28b4ea3af19443dd51c981aa37da8b6c14d0c3e0ce48b681a09aeb002c61c429f857a0a7a555cdff1556331c6f68db31aea02546fb51938d061eea8c4c277014a12fa873d2f905f542ce2fc83c1266209da707c021002603126eacdd51c1e38626eac7c90f9a3a626aac7431aa9002e87381751baa0f3c40d800b216607041fe92df23123a7c6e45189a166317a873c1c321670dd485950dba1da01bc0318488a19b003409d50b380160fc46ea83cf2619428e88c909f01e6411a83fc2a7055a4d948594ffb8a2e4214733ce6721b639ca7fbc017001a031a7f8c3f126193f6e011801501853efe31283ed034139661f69466826f04dc45b4e4f9cb23a0c27e8e4e9cb313cc72c4fb59926166c6374e41a596146a714c6f11ce537566528e290382002c7208dd49d6b091c05b935e9c870f6c2024e2980160ae471481c100163ed4720ceb51c82390a7daca9b1c530dd47144f7797e631346448ca30c46035427993aa9e9b07ac39280cf05553cae331865b0fcd3ad623a8ff09c533ad471489669cb313b472c4ef5a6ee210431686b50fcd3ad67148eb5038211d40054eb59c522a6a758d21523660954840411d855a04741544ea180c643b2748c6890e3539160fe82aa9c83217c6ea84751c810566410937c82ab05640aa80289c53002c6d0c3c3053d364e1f28d889b0b207c7584cdd99961f2467e49918c06264265ece0d197a02ac6c9409d813a4f7a54dcdd51c51002e6d0881b079e3a446c281750382002c200828da5be3a7a005ce91038236846c281751fee) (q (ReplayFast.packedGroup 6 0x7a2726c5191c9e43d26ddc351075535ee71080ec9a4338840e048739a4235ec6dd823f10e636ea6f2d12f0ec244d26d2c75b0eae44b26acd1090eb6442a487c01f05b6243a480cda51bca3ca46ac471f92021c7c7398e670a2e3a746d286f1244d38c63038548913f0b2c11f889e851b10040ba881d07aa0a32710c0950362388404a81b101262074200817525be3a7c4b349018e3e240428b8e67244d38a60f88da89b670d2c1bb435186a236ca710c3d512cd248e1ed89229c3300fc8954323801e0c8a70ac00f001a03a2706c01f0032039a701d2c31c06178a3f4c7e9108538262e3862d016620ba048c0910046039a6fcce510a2e399c8824df782ee207496f8e309beb46e440591ba9b6704546d4c79705c12556165862187ca45b212bc62101ae37da0c3c3b90be625520b8c16d02e2095c0c34da787a23baa099c60707a202ec0994d5d81a6040269dc3eb1d5534164448cf899bb1e846fc4919875e0bea049c093194d24066d9914f1b4d024e049885b194521d6172878f23ad1f5e29285e28f271acc71045bf8fae1632237c0431b81024e9ab809318bd0d7e3288cdc8127002c61c8095078e0b1447881b101263fa446b91b10d0e1b8c386835f053e0d8c40d817507e24b7c37c879d0c1a2fcc0b78e0d189a0b2c6538a25181a205c3e483b708de23b4480887505f608f408d83ab032a1e4c336873b0d8607f448c446f8c4a271c4668909107239647a6833686bf002c61c8d050b7e11bc165881702de0d7c6fa8c25181a3804466446f86be36a46f4846f1ced16fe1af8d7b1b763824237c23f076e02b42df846e9a0b35746888d3b1a0a08fc5298d449c1b0f941f68e189c0308fc1db88749bfb1c3c5cd4df78e6633e2413c3bb104d37d61af8eab1849331e32e933e961f0afc343817507e2090496f8b0f07561e4c078866d032a07f40a592f3054e1a946634de79e2e09726f0c00f232136ce6d986e71e0d36ce7148da49aeb1e4c6aa4d4d841609e205fc1dd017d33ce83b8d88997b0d947264b0f961e170c659c3d30755293e94d93c093d3077c13e49cb892e03ba491c36512451b9630184c286730ee46598182862f4dfc7d342f78042006c07342ef813e126a164c401103a05dc96f89e9264107c600f801901d5025604a81c282e750540774095837602540b982f707ea0f1440e824102ee0eac96f82b5001635342e182411e5e033445087430f2e19b4170897303be007c00880c504f105ce0dd817305ee02545eb800b18720f141fa82bf08220d8c478894b149e18140f8800b077233cc18b88c312060b2419c8dbb1bc20b2c37242c987720f141fa82bf08220d8c4788a4f0c0a22840f8870d059220b4121879d0f1e0bbc3df81d10d9209f423582348673293c30283c5057e0c5c0f88cf307ea10441b188f113960ce46514a4f878a0fd440e817725be4ce44f4c70127250ce616583e3077222843e188bf118a230c48388af12060ce417d81450f3a1e9c0b4882f019e181473780ab0409272e1dc8f931c12385446280ab09f622bc75f80fe82e70bdc04a89e902e62f5a291c5230fcd25ee3d38e8e82e705cc0dd48b587c639e2177c2ef05f10b2631889b90e72228439e83c507ea20740bb92df057e0eac6fe85c30e1235d20b9c00b059205cc6d98cbd1bea293c46288af278237da0b9c2c91396231445781731bce39d405593c11d0905ce1e282bf0592272c46489c11186240c0b983b90c6205dc1fa881d0bf2309445a8e01047a1e8c4dc88270e4a1b8c8ff897a9c030ee43d192e4916b0b244e58c25117e23cc9508631116a08f470689b8916b02941e282bf0c6205dc1fa881d00161e8c96d90b313721cf437188b511410b2600582c9187122d639c8dfc85930afc16488b5194935d631888a10f2e226a45acc25102a0f140b98d75047a1e8c1dc816d25b61c3c13e81d1189a0f8c16588b492f70ee445f88c311e6240c4bd82f91c020a3a6bac27f0e1e4b6a164c0a51aea22fc46188c9254223cc48189c1194a3094164823d019a38363928e0c859317e40b983b902ee0fd41e2881d07560b243d1882723ca0be2706c815077205b44bd828f071638061658ebe9bfb4b7c1d5827b0b861e5c0ef866c9bdb077c38a827c99fb39448b04b019e7e2c0205fc0bf04f133ee3cc852705c10bde17b8ca699970b741ad4cc784f23a8411a4cbd998e02ac6fa4a4f998e09dc6ff42f785ee070a4e4c81f05be0eaa2e1c669004e0b82192c01f0022031217bc1bb012a0f144e483f10482002c0bb82f7109633ec40d83ab0b860c9217bc9c9012a0f140bb83f10482002c049881b0756170c65e800b012a272404983c502ee0fc4120881b0756170c66583b905ee075c67e42f7801602544e4809319960bda2e1c3c50e1a170a17bc8c312060acc1e283f11a9a05cc0bb824110360eac16485c30dc61c0438982f70e1a074413c8dfd1bd90bde1dc82f905ee1e7452783169bfb230c48188c5128a05cc1dc82c9014a37f441785e50c0a343c18b86e51cdd37f63c993f520fe004489545c3a75a20b499081df0f26170a6f6c8531d05272e1dc89ca9aeb09dc6524d4d878a0acc4784cfd90a639ca679c3b9030633ca675c3d303e127264e481c299c707240e5823299bb194c3a84cc1848a1d424e4c9c91ae932f64298dfc939302541e2809313d2) (ReplayFast.packedGroup 6 0x35d600b800d018535a635b866c9ab733f4651cca320a120ce1e788329ab3007c00880c68227044c09d4caf839232ba6a8c60d106534861e68d68950b0b645424d1d8bda26b267ec46908a6499a657c1cd04f5328e228903c96fb17a42f38e24961f1b8c0014b0b879e501c4194b018caa2df2496c1c91259278e0e489e295ef02ac65742878ca20a1a08cc16302312a7e2f585ed0bd2339a542c7af21e514fe29f8fee93c7072c118497ba83a021a0d0c12d0341230605680a919610c162ca859919210bf618282fc916f207416a8f5a914b1bc44524879a10e09548dc48738b2a302a41dc3190f1e1e964c78f6e8e3f0da45944673802e384a2e8c6690cbe1f9a2e1c6690cae1efa262c0af0dd6131221ec1771b7606ba1c2c8d7235646c219fc605140620ba16dc7a7067105ce1658e0081c30eac19f82a6812b05d40704093878e1e9202bcd2102e6388404a8175012620741e383f5082223c496f837500ae2104421862d02c60e1416d88d723621a1c2e190c301da0a8c21e83aa8b873c64626443d8b8635d21c2c1631da63c648c787cd1cfa03546a842db81260fd404a83c71c42015c421817311e21044316837506c625ea02bc173012a0f1c04983f508220dd44788e21103a015c1c282db1046183446b91b119d61c045878e670a2e03b487a438586ea0fd41e38175103a033c72889bf10f2090441d83ab054e1e5c6d4820b0fce149c7b9827885b7024c1fa8095078e38840ba881d05b609041d58da9003e006408880e91dd6399c28b90f485b7388404983f5012a0f1c208836301da0b6c7268cfd12f6134440085a321ed0386306907080af05cc04a83c701260fd42088375103a05d496f88f11c42015c30688d723621e3c34385d1107618b470487270d4e0e1472880e0870b0aac154824701d2003403193bf04690386710816301da21cc78c90c280af1f0c0b9809307ea02541e3841106ea0d8c40e817525be23c4710871f093a278c14283850e4613443398d1d1da60b2c21e862d0fa626e407089b300ae48d47da880b0d9648e202bc551093a4ea42d78571231a112c365921f00ae48e434984391272250498791b712ee25948e0820b23e919ce04a871f0c16024c1fa83c708220d8c7108175103a43fc4bd862d1372027446083ab0bc6149c6d443859c4205cc04a83c711e2024c1fa841106ea278c38f86731a3a3b4c16583850a5a388404983f5012a0f1c3e1860b08220d8c40e817525be10f431687d30a4226e458089b30a8e15342d181890a32393c9ff922b0d021ffc912443d9946217c6ad86211d2d0e160b98095078e23c404983f508220dd438f89e30ce6033c75a881d02ea4b7c3c78901232e0e148c98a850cae148445b818906764ffc044843d09152a1629685430b4615c428c8e4f244e486491291490d2611443b092ee8ce738840b98095078e23c404983f508220dd438f83630ce625ec04a860b012620741e3817507ea388431685211372178c2a388c10b463932460c09d11820eac00c8da892f7328c42f897b1c2d19ce7108173012a0f1c478809307ea10441ba860b02ea20743c789012326337431685211372178c24c86731c9a43e42d1880b21ed19ce45d867301d1278e04983f5012a0f1c2088e2101da3944726887305b633f440090f72752430c78c85a309a10b6e48091970c5a1f64329874b137105ce0058d21012a05cc46b91b10d0e18341ea8e2102ea024c40e83f5057e0ae496f840f150a210442186d50c5a1d2c38e938501da39444f1865f1cee16b403d8195029641ec05e80b7046e0eac03c808900520b6c7bb4a859c42024c04a81750c1a46c446b8687103a0f541fa92df0f1e17443df80ed107639d43168d590d4e3884049809502ea18348d888d70d0e20741ea83f525be1e3c2e88e5101da20ec542880f19463224612918b0e5a50b48934a85812a0f5404983f51c4205d430691b111ae1a1c40e92df0f1e174472880ed107637e488586ff1e76050c7878b0b153e2a1457b4d598896388472880ed0a5a02548d888d70c1a0f5473b8e7900f635640ca880d0296437485d80390cfe108c981816a8ba32074961889a82e735ec4b38173057e388404983f51ca21744420417382e635ee15c89669a3b472468e4cdd8d161eea4bdcdff1d2e4d446ad49018f1e1eec32880b289a313444bd8dfe89a31e8c66e41739c42070420782bf1af605cc26889011c423942480ce210ba31c94960890089a3024c00589b90ba2171c2e9862d09a21b2c8cb8e211ca2025474185a908fa15340c484bd1cce37e4401912089a338847288e7909a21954331871b1b4a328a73cd10b101a44ba268ce211ca239dc2d48e5109a23564401880d2262446c1c284bb1ccd35662968e51089637e424e8d5889a316a4296844b0a2e11c423f849d1ab2200c4069131222a40243dd807b0d16015401990bb09a243726accd59221219d420e8691264905ce04a8093001635ec7108e8f1cea20ec3568e7902e63a147108e511ced05ce0ba856d0b5e181c0b94e798fce4dcc73c4e75812626e43168e749d1f024c6808e749d0b4bb47288e839d06200c40791289d07441c400910c9cf316b47108e771e8a329273bce772212202c8834e77901e449273ac5ad1c42394428c8e4f220a203c88c4e7386e60dd4170409185ee02443364e6f8d12))) (q (ReplayFast.packedGroup 6 0xe8c7ba8053005e2074347865f07521acc3568fbb1fc2093c3f2832103ea238c453806b1e0a037c79381a70afe269a06fc05301e6135406f406b9fc23eec106806b1e4e3cbc443406b808e07240358097005205542bf424f8aa215d47ec8033049d0ea61b683a304a61fdc7f343a384a608341ce83a3044216e436186a70d8a0d6c1d48395073a207420885df1c0e214c70245df90360da470e885f1c3d1756621836918a90ea60e4868507521fdc55a45b983921a14410881f0b7219b22e6c84d15c516e640d8443903a28cc4258a2e88470db41068ed104423af2084c6a100c2207c40e87e102121f8a1d4c821103e104c2dc436d901a094a14bc4130f2509be9ae938a84a73d9c1068ec1005e09bc7d086a108a60db411c8fa504a63eac4438f1b084601ac22986a100a6386a129c675041a3b0422986a10066014c40e82530d7e0a5c4ca8993132e0a149878dd726222a54968808109d2110c7d142538ea6094c3b08fa886db08847c0426f9042207c0e4841304de3e9434285b884df3d9c017820d1d8209bc7d7869f07460e741ad84130d7611a411c836d0d5e3eac1d484239eda1d4c3aa82531f510ea602989930e9e07cc4c6828516d50db6410881f039219b40f1836c84df207c40e85810d661f82017c20d073a0e8c1ac8423044200bc7608f671f4a014c34a826f1f5e11a42e6881f103a3db43a9825325c20ea47d445cd8fa2265a137c20d005e3b047b380531e86108c1108fa52656239c988826f08d21fbc7d68ea3258e3cca1b6c81f10361fbc66e8fac84df108c110802f1f4a3d9c7a1932b11c24c3c1068ec104de09b47d4836d1df10ea63aa8faa86db00b43389434805f1fdc01742539042206c1378e90805f108c11083a3073a0d64106881f103a00bc1298edd0d661f8a129c4131042177c40f83a90baa173440e81c904a63dd479e8f7d00a21acc3c987eb0d1615c47bd86b91ee20db444b425380a6094c3598fe71eaa22a447387d1a6221ae6234937484a7014c2098821103e20740e4866d0d16094c3e887eb0ae21ae23e8c8071ff11ae640f85d5103a176c3f1858684a7094c40f881d1fce3f8c3f58033010615c444b8fd906db4c3c4a74253903e20742348fe70fd6119c2b88fd8805f108c11083a3073a0d64106802f04a63cbc234820d0ff63b12129c253103e20741b687e31db90db63e886b906d91f4640f881d0fc63d5235cd2fb130622a47dd436d903e2074798402f841a094c211822107460e741ac881d0d1e00bc7ba8eb91ed63df422e836d112a375c21c85510fc90db622e9374805f0834129842304421ae43568fe71dba3d547e4845d1152239c988836d0106201c789802f1ff209b47518f388d730834129842304420e8c1ce8359103a1ae43e8832b1d663d2c3f28f4708ba1944347881f1036154421c8939261e201c7a987b90a5a19d49c547d18d1e088410681f511ca239c6bb9311127e3cfc2a887d11f763d1c7628469265d1f4610684390fa21fee10684511da11f4622e8f2e88470e8c1ce8359041a17542ed823908461f4436186c50d4a1aa42c68f9f074e0e7415483a306b23e047c287fb1256268479e492b903a0cb44c28e071c0a24ac3958f50925736e43e38dbe8ff73e143fb84531d811f460e483a3073a0d6410682390d0a108c410881f0cda17542ed84130b1a0e8c1ce83590ff61f44559892b156b3b742298fc892572074495832d06663d0a559ceb908a63daa3fdc41307460e741ac844b0ff63d942ea85db0826163440e8f9f065a24ae55c87c715691fee7b38f431f4226147d747d18baa176c209858d07460e741ac881d15662b6c57187d11f5e3df41958f5488df11bc76684531f6d11be22784671d89108e40f881d0d4e1f8a106c20d0446108c225892b08de1fec6938f4123ba114479d83a3073a0d6440f881b103a3e847b58f471e7e15442208f35100e1f8c7e286510a861ee279fc81d0fc91fee495842304463cfc7a684510ff63e827a6c4511f913d162b988d89e8311442328fb69e7f108c034844b239511be211844b08dd108e211892b844e087c7c844238846088c10f820d12553cc63f18f7c96d721fc78d492b8e9e3d947c088a91e8220743fd8f9f10223e348ee85751f0a2dac3f244238446087c113881b12563e447c088071f361a2c3fd8f9f10223e344b686750a5a108c2a1803b1e613cee34986951ed53cbe7dd84531da13c6628787750ee2032478c90889e53005c24d4f198a1e03243ba86471016421a78bc8c925693c3e7878bbb0de22e8a787c6eb0dd22e92783c6a50d6208d2780c60322de153214bc695052d051e31283eb19be1ccc46981469ddb1c3c3c145c181b61702775c81d1e013b4e1fa88429d7f00cc33c842281bf023c14480de9d5749dc29992849d5331fc60780af17b13a8630185469d3f00648664e9d878a4db274bc39908213a3e01e91c726061092742d3230c7139e62fe93490c9139d61e4882c9ccf18040ca4e5187923fa2727c3ff1081393635492d69c4b1bfc9c74e2181b640722b1c61f0ac5385e16192cc9c2717dc9624e0987ca3aa25bbc24916ed00d601c80349bff0e9400186e3072609fa0a8c8fb02a11d761db875c8cef0ef433b49c982f22722223c573088d37e623090509b770ef40c24d7ba04e114c90c42d181a60b42223c073088d) (q (ReplayFast.packedGroup 6 0x225640d868e8a5f206c00a91130d1d134e3fd865f0cae1b3a179c1090bfe11bc2098015082a008c45382f30d3212f438b80a5018606cc51584d3090e2b6457189e714ce0fb487244d3821228ac45384d310a627fa269c1090bfe105417984bd0046005434c8717018606dc3fd821b082e206c0ba85e30c4e19a4453865f0fc208bc332874700f228ac3b188a708de104c27984d311ce14ba443c01d002a444c02542f38cca197c08488a70e8e17fc23786490c5606b41798adf15b22b8c56b89e714ce1ca4273888685e704242ff8649035a189c332865f114e1d1c3fd86570826121c03c82f3036e235c8d8936f0e3a08bc10d8227049a0344472889515fe215c56148958bfe1924453846f082622542a084e709a6239e9309279251247b490348e59632215c56642f3802a008c0628413090e04242ff86490c561fec332865705e61c741e981b9045a08bc1138e9704f12256297880789e6139c4f5452fa4a2134e31586110e522252179c1090bfe192431588dd037104261798807103a11bc332865709a614bc3f8868f0e320424043452f8cca195c40386290c9217f438c85fb09a60bcc33489ef13e227ac08484e70f723aaa269c015100e238c011846f0ff60bcc26986290c9217f406285fb004e217c57e8a5b15e22c1c27980ab213e14d409d906a89a7238c314881d0cca197c32b801d0d1e0e6c97a86a30e96134c56c8afd0a161c6457386e7010d134e32f86570d9e05dc3328657003a0054011850b0e320314043804b09a629cc57880d51dbe02ac52d44d38dd21b9c15a88e485e7201c471881d08de007400a802315be2be458a881514ae0f044fb82f30a161a3c57780c502ee4bd4055941f14dd0bce4fb88e314ae05b42378adf0c52104c00a8023090e192403c85fb0bfa2c0c57780c5015613a40eb909f21322314464852f115e0bcc26980fc91c705d430083a8900f238c42988071639238e4038b14910f035488f47fb8cca197c32b84131152121428588870c8a238c3fd89ef13aa27dc0ba868f0752206c3a389ff0e3204243948fea8ff7104c45484850916142c44388e311ce19141d487fb036a06cc5218a5710b6297a3fdc8a9110e104c242850b0916238c473868f103619141d4801d004603a440386650cae1c6432f87470ff5239e00e801502ee05d45dc9113009628dc525899901aa39da471c41311521214322848b110e142c3328657003a008c0be846b11c6206c34781770726012c990871d057e06e2471c41311521214285848b004605f42358645110e199432f86570e32238c473868f07520e541d3802f0e8e0a043748fdf1fd63c243ad93ed13ed239e20988a9090a142c443848b004605f423588e30cca195c38c801d07260e9402580870dd2087c14048e5957e219c57748e38cca195c38c8b1515e227ec05588e30d1e021c3b08f0291c73c243b08f04915311bc50b48a78bfe4d8a2efc1770bbd225656a89ff1dae29da443c4130a221212403c85f10962c623fdcb1d14e62c5457e872901aa3792374c6e915de1bc454446e98dce1ba454147f18a16279a127c24f24351fbe1f88e328d3b17fc31386488bbf18ac2f141ad803a008c0d6446f88de112c2dc446f882611bc3c985df0d3a1df43f7846f0826114c90d47d1804e005420b87d1027d1fbe233846e8f27119c67e446f88de1e4c2ce8a248fd718b42f147938d3a177c3c9877d20511f462a3860702711d561e193ba8bbf177c3aa47938826328a34ec46f08961a7428c87548d3b112c2ef851908df1a74227846e8f17119481f446f8d3a177c209846f0f163b0c347478b8d3a177c209846f1eba1a3a34ec41308de1a7434787548ec72be457f885b15851a3e20a84170d1d1d562098755207a1134823475588c6104c229925a8d3b104c7ae8eca8d3317f4a06468f8c8a18fc2f145df88ce104c2ef467188d24d022efc45f089e40ea2dcc01d002a0232298c5311229160606a8e588abb104c28886cd090911b62748af88847190c1d4c81d0c524b0a1d1cae110c22b721b6c50d1d5d0d0e314854484a714dc212424fa46e15748c3408188da19d401984211ef2020210ec34322f5083e328865b0e39020602780f708da0202106c5ff12e107de26584c91e59071e2668f1e80b7016c26592d08327418c97b86930ec63db20aac81f103a1ad41a487e2821327ec37389ea81bf11a42288ec480d7071c3c583330c9e46dc0fb402f80d6072401780df0d16082c104820f1f223e044038f9a80d701ac01782091f09037e410881f082635a2035c02f041a01ac1048ebc80d7109c017820f041a01ac797802f041e01ac410881f103a037c347869d0d323f9c7f087e303f21d4206fc02f041e082c0358fa500aa04243458fe30fe200cc06f4109805e083c105806b1f4a015401981091fc61fc406fcfe701be15440c94109806600bc1078821103e206c66e87b903b614b40418897261e3afc20f8fdf093a1c82035c7ff005e08247cd8055103e206c34586b9112e4c3c3dc852d00d5037e40f881d0d6a1f82035c67508d24e2a017c02f043a01ac06f87ff1f35037e40f881b061a3372035c02f044a08747c8402f87460db4129802f1042207c40e81c900d6037c209866d0d163f8c08485810fc104263f88fe681bf0e8c1b6806b1eea08347dd8f2f02120ea2035c42306da) (ReplayFast.packedGroup 6 0x4d94004835705e628921abc00909c24d941ab8015082a17f434c83a9097a1b8c494800286af00241ab8aef08da27da1abc80715ce13ec4f740278166210a004c357004e4d94515801500460024471841701860e8a20bc5ff14d20e4c9904009801226021abd3650012108c01386650cae1c74515841706ae289220bc8e5001319a401393651456199432b841700122374372871c80131fec2e893651456009c3348009082e0f241fa86650cae104c3188df711421c749b085a91cea154468085750b8606bc28b91a11176456492f920506ea1a84220924e8ba328ac9b280270cd2002420b83c90dc621ec51285d10b1e2864374865f0dd64b244bf8af910d3185431c46e990d62a2232fc65f130e262c4f5465f94ae1bac52444179fb629b41d1c81d0c52190c33286570e36105496184c3010e1ba458a8a8d0dd62bc2004ca4b26ca207451586650cbe002420b860526721b8c1d180028dcb28ac1abc64714150026334802726ca28ac332865f0cae104c38d8fdb0dca21a451285fb0b4e00241d486cf0c8e0d5a372c4150dc929b64348a2494974d9431886290ff706ec334d36511c618421d1c2b90e95009e1d187fb07a24d941fa86650cbe1d2c15a881d02ea09041d580270cd239cc20847fba6ca0e8c211c8e313010e8e332865f0e964d9400a8023074603145258a6d08461fec512442394de4d942118a2a94df0e8c332865f14de1d2a536d3650cca197c3a583a314da29a4537c2b3110d29b69b286650cbe1d2c1d18023002a0314525898094d317fc1d44a4b84820ffc40e86650cae009c33483c5056a221c13f83ab0e3239cc526498191ca28921d1c98119d6199432f874b26ca28ac1d182b5149610542fe83a90006191c7b043a38ff628942fe83a303712606515858f0cca197c52b8a69144a17b44308b1507a61d2c57c86150c7225fc964894319d609044fb8a57002a008c0628aef0156075c68783b30dc626045664a69a6ca28ac57c801d004627dc32183a301d20e8c1d48a6f01aa191c790468f8c860e8a29ec02f04f5105e20a84170a7a14fc34740df81be3cba262c3bd0989298e01783a7072a0ad413d4a4d87921042515ca2b000e292e4358a24946f3ec40d14a1990d62bba3f7c2b50fdd282e3328657082a3f6c25e84bf0c121c6a4c0c2b504fd2396437886b159921a64728a2a8ff71fec566886916291fee43287fa91cb219451742f382120bcc27784ff13dd1fee4388ad08fa30f940a693b28ba317b42f38a4c88df18e44a28980821321bc08443a382ee28da1b6d31f130218e2084c109058a284a084ca4b13a6042431981c3038250c451b860d143104263198657003a00540118109078a0f1c1e181e906da174407583a30d9a06ec450919d02d10e8e08483c90c660e8c319836d1a0216b21d1c46f074517461b9874103f210ea1b6c01d0cbe17443a0889302120f0c32b83c5002a07a4205801d002a08cc118810d8d9a0232084c3f5103a18cc0138669277623c47399431075617443a085d10e4a0dd432b86690c6604343dd8665004e007401180eb04960db40d8810902be282c53488e50b1e298c3e887fa94d317ac2f48af08ba30fd44dc88410c5a1742531c413082e163c182862d0b09282e30a861914d9239631c897d1a62282c5368a6914c6152e06b8cf886db195c33487bb286223940dd8a37114205a42e8857508de152c1d1860f0d9a0db2086d4310cca008c08681bb146e11d4302824b0b86269a096c12d0c7129ce301854c9497287427889d294332184568475586de1d52505c6191432282c50e8a1799be124406d84e5203918463088a24912b0fa46ae461190d628aa2a7d2a705a106b67de8410821b0b1446b91b10e1a0f543068895032a3a8c0d88e510cbe06b414f841107de153c366810c8a9f177c3088a25142e153c2374a1793ce29fc56b8a670b162a4a0d6c8d723621c341ea860d112a065472885df02ea206c20388f10cae19a49d2846f0cca104c01180f10756092c50b86cd090a122c9c181ad042e0aaa51bc81d279127ee38591b093e31df428c49b78be61e9c95e49a787a61c3441649a187a642ba4c6c18321be14e2084c4150e1e04224c2c23f12b3036c77d494f8c0a24ae386933891cf1c344db48e5804e005409c48a98272152a44ac0150046394477780c68ff7105c71847f187aa06523b1c36f12b117361e185cc8d1f18142a6462185960d9c3e686208bbf206c0ba860d2585173616a836f0631157616a836f07de0d62297c7750199134e67c8d31117d0bce4fb84f115f1042630580c10985001e454855d000d002656b8adf0cca195c57087190dce021c1d485cc800f001c23782f30fe227dc08485ff0ff6199432b80090726221c990871d05660afc9d789e128c2216c4ff400985e62254084400785e604241cd87fb09a612040038008873717fc40d8415082e177a004c2f309a6142c5778af90212206c00e8015004603a453780d50d1e05d48898edf0156295a003c10905e6134c28585ff0cca197c32b801d082a105c1cd88350e8e14bc44a85d707264bd444393210dc61c740048763000e03cc7854763906a1ca43958a99056a1d8a1cdc2f309a6142c08487fb0a5e17fc332801d112a0e6c2eb839325ea221c990831311ca210ca3082b301dd23960ba817715fe2bd453b942514bd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19fc01e81d911aa236c3a78933261225dc27d921884ab072c8f784f31435042e90791b323d6042c908415f93c6004c00d93b681cf215c55b40cb8c1a1fc2025c04b07e6281402580cb004a012c1f7801b07e6057c1f8802101ce0fd4330866b0fc6283c0e589d101a6438488083332185032e1f88a088097032c025881d04aa0bd6430884b1621095602580cb10362074086cb1b10aa2c32065c0cb021a012c40e80130042296c0db80c308821b8c12a82f5109627f217ac81d05ea212c55842f58392102c05490b305ea3ba2205c81d1096297212ac81b1459032e025881b0195043602583952679032e40e8a8b10962a3a025c013039a006c0e78021021a0f2450583ab0006012c371887b0195043608681cd0036073c2058254821b281c0868a7e84ab0eac0ba86ab009504361e383c3021a1aac32c866b03921eec12a86e30392200c7584255a11a09548e04a7f839a073c53783aa94ef29dc55787a7160929de3d187a115511c6e230934a821b000c96f8a77021a102c4f1410d8816199c32c871b0026006c0868ce294ef0f0c32c866b081648543dd8803247929be009801b004205d4061804a94db07340e783c5195e2c3c1d547178e2e0f4c6574a6987e60f2496f4a01941a048c5004203878a004c0e681c900420b0c1018cae94cf296452a884d14b9297e38c8cae94b7004c01281b70271295e06a8fec949b05f4525c197037129262fd8a438a42152251dc661003614442b44a33a1ce438a517c79d05f528ae009802112c63fa40634a25947202b45234a1d8a16192250cc5110c91284e0098021018633ac70748e7856e239a505c17510360f5496f4a038c524e9a4ffc3fb0dc3215c54745cb8df2172c35185c70ba64c841c886e08b970e341cc93210b961b82092c669024927de3ec888693df139c86449eb8d52476219ec1f90679279e7878b5d16c61b9c5b249e193c213fc2778b3093c32ce42788c8a868f18cc1a393f118fd0d1e27784f718ed0ab61568347054d276e00b800d018927560a683670f9a0f9495849d38b224ed24d9c4290b2e49b2269c4d303ad137e30d84ed0852137a124c2491c49267e6c484f121a92636341896c93031d8c42149298fb21f4c22b48e5a56e00446e048e38c320b4245dc0a912d6261a44dc6291da5221e316883e90630f3c41748078c5217fc42187630d451fee7108cde84eb17cc091898c84d309a413a83aa8f4b015c4f947638d5a4c8436a81428e7701bc44647218daa1abc22b43118c4e0c420d0c619034218e2374c7e7116e1f82372c6d70136126a003c00716150b5e00382d6867f001c19f4699800e3552130c00704c11a3e0038eea8cdb001c76c4669800e34da332c0072351133e00384ce868f001c1a3465f800e469232bc0070e751906003889a8c77001ca084611800e50222efc0072831174600394068677001c19d45c3800e44da2dcc007136514f600390ea8a0f001c50144ab800e20c20a1c0070285115e003866c8053001c01441ad878606b202dc4570a0e016a221c82110361a0438c4441805e3d6477982551f290bd617a8ee2882b14842d0854687530e7c1c8831487370044980410990aa21bc71640158f1e332a004c1c50cfe00f44404007800e0424512400780120e6c00380150c7a177c0dc40098886001c32186470c7a4b0c00481770829042600a810880130024a2f83a8882718a441f4109821223921d3c3fb0d450e861b7833c86af0fd452642f387e20ad49794023858a23c200ac01500460bcc51241ff857223c20fbc3f51081071e162878480470054308401d874e14f200ac0070c86001c31e863b00462374371820d07920e6c40d81b7000e007400a92c307420d5c00192f51332169c49481ff26c2170c4f78315043e5142011c0070c8e00240da89cd000e0074011863d01d210549618a1d038e07dc7ea84d51e45071e00484131f82071c7d944158046007407481ff15fe212c57e41ff8012104c4cf8f1d03fe3f4a1abc023003a03a400484130b720d5c5338ad90956279a1abc413053650f476340098882289400481b714260d5c2208a250012238c4288a3286af00242208a25000e28bc31e85de801311045128009082a0d5c28785fd0d3212f43878fda86af00242e882c50cbe19041ab8af10882289400388870c860ea44258af48c831104512863b8c8e001a1abc63b0cbe17442208a25000e00243328657002a008c321863d018a19a4390897b25860d5c05789da86af0d5c2528f088c77197c2e88441144a001c0048015004618ec321863d018a27543208669858619a2320ca5b0cca195c3908a3b12f61bc40568f09258518ee2208a25000e002400a80230c8218ec3ba80c513aa19a451d80ad1e31174600a80230ba22afc52180c513c202ac2208a25158613a41ab4669803a012c9618395074e00bc13c465f88822894003863d0c86002400e80150046206c4b192c301960e4c025876f264117462208a25002a008c06288570ba20d5c3348441144a197c0dc466995ea297c05589fe8cbf1a3c00345d193a6218c2e88af109d22bf22e8c441144a0e6c0dc4357800e191c0038efd1dfe190c31e92c2821304241ab444190aa1102236c3970f49110600481091465108e92684512481105e912845124310e8e1e1876286af21bc42a8ad485e7042442a8a328013) (ReplayFast.packedGroup 6 0x243e0bc890e92470ffc77a491982ee4e4a47bc3af1245239e1df8a4485fb00bc17e409387de024a164c3d3059109263168579049224a2438c62d1252210a3f0c62d0f4b0f241fa8775930226e238bc2411bf906061e98180839f07340e7881d07ea0eaa379c81b1965162e1ff83aa86b329b4025431387be32f45a742f786ca0b2c48c41818e1a32ba0a0c3d311cd042e1b2867681cf039c06b80d514c1039e54b80d314d5031e0a0881b018e0f4c07392df25260afc53640e781ce031c1e981410392042c50f840708124de452d871700ae286c05281811452216450a8a7483030fc455288591541042e07380c707a605040e681c902161c3414091b11425039e06383d30fe2050407383f50381039e06383d30fe205040c040c78282004c01080e70186063c50582f7018e1fc40e040c78026008407380c314160bdc063818f02823fa4085c10b00ad0bde204804a81cf0bdc073814106260d643d243138b160c4c379877507fa282c47b831307fa282c2c5847510e229523bac31305ee039c0a0877506b30d647f447758cce19843a580cd02151bce0a082f70de5162e0a082f70b16070a31fc0d71a39162e0a082f715920c4c07383d5051a3fa408543f98b2e421a189c14103820bde0a08a1f14b610240c0ca0b0375040e4358855162d039e40d86670cb2039c08181810792287c20492df0b9e4ce438e877b057a0bdca28418183020c4a1acc3d503850c4e0a081c08303040c0738667039607241898a0b01960fe40c0823711ae0c3c1bb43138282070a085c10b15a621645654181862646c2081c0e7028201e41148359023618fc51181410bd213e43ba8103115a22bc964892503021f840e1858b14711f860a08a0b07b210240e083f908021f845088a0f0a351f863f08a7c8eeb05043ba80ad141610240e08a7d08021f8642e8a8e8c7f050457480e70c7e21ac576463f82822ba416281c3157a0704505840110ba2bca1acc0e7045201e40a0835901961dd431f8103125a2ba43f08a1a925b13e427d8b090fc30b140e1463f8eea050445692c90fc218fc5568a7b130e28fa3f0cae9148e2a042f68dba8c7f22b49648141081628e40e18a510b170f2450f8ff1146a28f4240c6190b15102e1dc81d686b3073c0e493b8828305041ea840b1fd217fc4b191b111ae28ac0ca835902ea206c0e58013004a07241da862901ce1de43bd88a714de47cc11b440b88160d660a081b7142105061ac8a110282284c52d8a0d0902198432c8013003629a428586cf011a24b2240c1cd10360f240e78a1314b610241d585e1028217fc25e8a688283284c0a082c514b505064b18a13140e12043ba83590cb2004c012866b14822a9c31f87bf02822b1409187a720d918fe512839306b229045098481157a258c53e898b118a22bc3ba85ff1036199c330866b00422b0424d8a5d1476144431f8f191576178c422852115a61f8456387c713fd2976274908527820aec5484a2586b229045098481157a258c53e898b118a25142fb87750bfe4c843718a24940f258c1ac8a130bfe073c0e483cf12f24c847f486e30eea281c18a8a0d14fa290455e85f7131623144a28a259a1e2b02506c40f14b5281e009802502751dd65038a2489031c2c28784be86b329fc1e78a0d080606e4205896314fe0e341e783590806284c2ff862b06ee120415d877510ae00940098139150641a452e80a9151d1dd63158661003619ac01086a3108603ac3ba87e7035e15d44534a838cc219ac3558a310d46210c3ba84410fcd1206205896301cd0d6653f840b12c6100c07382bb0372120431583cf071a17fc33086590396004c33581cf03920d6c1ac815d0fc21a8c3b787730eea20ac11b88a70f7e169c7464a7f9036100ca2492df278610041da4a6f8cce004c00d80250cd6008404685a50b4e14ac6924a0d86d62832534c6670cb2237415f871c8edb1db43bd82aa94b707340e483c904f2012a50fc177103629a250dc4f909fe2bb250ac8e301a63ec2507c369141d10562fd841494130a043bd8278940f02a40558a80862f0c5c53c405b8996016a502c51f04e90cf61b8833c87b70f6c7208a7893ff10a484e47f182ee1fc24e9c14d13a5278e45f898a91ef217452e47e381ce2742370c60911ed110631385a10c91057e14491ee821721c442e8b1681cf042c0af87e30882278c02580e703720c3c46b830790c628b2073c9ff060e29bc3f886e101ce0ec40d983070fe2046c1b181d312424b2442b8a5d140302a40bf49ff90de002a4f1c9e30fc60f3c2208013004227fc3068195018e0f3c4368fe9145127fe537804b03721fc41da49e3945a218c220497790c621b458948e9890e08bc242487b8cc219640e580130036072404686cf046921a61e68e668fe3207420092de8fc7057c085804b06ed057e0af8441809628420afc10b06e2057c22084808d57280450f448190ae28c400d802111420d2c7b4444182160dc40af83f90396073415483b50e82102e4368a28876b215c518425589e221a20afc04b03720d8c0af8a0b076a09541ef8405123e4a9c6c4886315f50956505886314e1057e1b183d907f60fdc4ff851b123e4a9c5028a311a762822085c04b1422057c4f18ce30396072450a86cd090611ec24089d11452042c0e4836906d6095420591b9010a46d427988e88817)) (q (ReplayFast.packedGroup 6 0x2fc2528c2bd078a1c3c37282410f0e089413d4a4786e623c41c7857c948b03542694a418be21ea441346bb8b1e0f14161870f27761e1c1b186bb1026209487d4a3f85864eea51ec48f098128ee160838891cf08fc4734a39a53a09da51acfb11cb128c624286b31b7916f606980ff115622b495389430b7a0b4238bc2b70e2d28b6060913a9457029469049e587ba08fc4f2851a945318546434a2589e213e473246e99b0a1ba2390c7250e41288e64d8861193d287e3bd91b093df183449548898c461cb406d8cdf111227ba50ec61709ca286e2488cdf01b61ccc80e46b584820ffc3a082b703364bcc08e87970d6a073c50649f98d6627e2509c62d0a42181440d882b26421ec41c68393099e504c3514a1187920cfa363c6c70f0d283e3828e7493fb1814063882a93f31a5c224806f02d127d6302882f10560e3c38886ff060e0494879833a93e7149478849ed85960d9c16d45cb8e72172a494cd730a4218c40b489290b0d277e31781c9035d277622b84cf110e0ffc357874a93b302dc05e802893af39440e049d1a362235c37c80c712ef1cf44fb49298b1a168c185435d88021f741ae412b8a4e055c095938c923b18142a048a98c62170a43dc2b5074521c61e486ff0121201e11b840f04691fc698d86ce8fc7189c50747bba5ae403c3dd47e181ae23f23ddc73d08251e962a1853f072a032a3bac60102ea189c46b91b10d0e1be422b84130e7a06040868d41072a126c6f080ca8ec70ffc1da47498f4e09d2390c6e30efd1c661ea83b48d57394434ccfe907aa06e2335c5fd14390c9e3e683e5029a0c9a334c3fb0769199e1e190b48ccb199406b80d31a8d19966ed80d51a25198654d886f1536218442a8e4a84cf099c17e465f90c22e5232cc49103462344457931f01fa114c26c465786d20d9c6174641854a025c7ce463b8e1e4bf2308c23f14a5177e2fb89ac8ba308fc697891d11cd170e1fa83c90c12004a2dcc5b91cba219473145b990b2213472d454d98622f340918c6a8027004c3ba454180261e92283c0130fc1133e00988708493004c124412580260492255c0130e41115e0098928881b004c3b143b58026201a003c013000d0d660098e02867f004c19f40958026025214bc013052d0cee009869884c3004c1304307802619a217ac0130cc9080e00984ce839f004c32f41cd8026195a0e5c0130c810726009863a8303004c30841438026177a086c0130ba1041e009833a8207004c2e140e7802616e2063c0130a0d031600984aa8123004c0a1404b8026115a014c013005100e6874882e804b0a340e040218e66261200dc039020d004e009810313f1004e00d87e3039a072400980c703020f4c13c810d036e284a009c01b0fc6004c4ec81b70405004e00d87e3049a198432c81cb0026009433581c90096039c0488231046a1b3c22580c50f760082062c1cb0392006c0488231060e073a048c01b0fc6012c0738307012203140e7c3750819039e00d86670cb20f440608a5e818b196433587bb0036012c43d844b01221f8c1268013004a008601080c5060e04e424e85fd081a101c1ac85db0a9a0ed2048c01b0cc219640e581c904661b3c24180910097012c3f840918cc2196400d81cb039208cc367844b0fc6199c0e6809101ce383c38c91ce81cf196433587bb00361f8c1268013004a127406088a90769024633086590036072c0e482330d9e112c3f1824d0cce073433592a30e321274183840d036a368404880e70a82434a086c9f513bd040e00d87e3078a32bc3718003039e040c17a810c8207006c0638181020627ca073c0e713da275c06d89dc881b277c06387f0876b196433587bb0026009409c81c90d5629dc2a091468097006c0e681c9273a012a189c3cf0f7d0ac61d7831281d302bc7cc898a803703a400d83b481d310343a482bd1421006e2068749039a072c3a083ff0562006c010847501d11d2620682b912ed103620682bf0e9225de4e887f192ee2b2c42f8ace8e930b04206c9d10fe227e450d840d036e0b1402b8a2916362164589440d93a227e42068a1b143e10243f886670cc2004c01080c3144a299c3a489fd25be288c5458b1b162602a43958f0c9453219451449fd93a2196433380130042030c3f886610cd605dc0488a2313f928a64278b16944b0b144fc4a239436212c5184a1f9546212c5524a1b93f210340e785d71372199c33082c50e9527f65518a8b14b229c405480d31dbd27e64e889d993b228b24ddc5fb137527664318a108fe327444fc87f110c6277a3f8c9dd13b208fc4e889f90812103442589fd039e1fc42eb89d70d461c944ac89ec94330f2c45b4a0f8a4216842c349f590da27d24e8c0c713a10d4e0ef93ac869b1e1436a8786861b08e4021823282970d4c1a683aa82530c340a54107820e04a24a8c09b09622542506c2b725b1282e2858f4e940f18144e949ff87aa35424e9c6830d0220aa4ddc5a7143109be019826e85ff119c17f4165802200340b249198fe2246231fc4f10c7d09a60178268936f0f944e94981824626da129c03b04a519c62308670888317ec22043118b420c42372c3c526cd0e861f783a0872b12cc372401d872a0072496c7031989249e0178f5882e30ef40b844cf9376133a0a8c92702a1025640d809481c30fdc070437b82ea3dca0a7c37b029d) (q (ReplayFast.packedGroup 6 0x1e6e292879a90cb007c2938d24801f003c09f80ca817702d405d48298e261efa40cc70d1419202e2cc8c988f4b13e463b42b784820adc13c477b89e213e4711477790d62d2238ec86110d62eea34cc86110d6357a2dec85510c22efa25dc85510c2358a203c53d075504460888bbf10ca2ef2088c84f10b22eea059c11102520f8452d803b07920b0c1f98411134e1c34675801308ea228406686ad13461ce40598169060e1a2c7c1421d857e0dd4018412990d63272088c633002606ea04cca370b6216f203dc21d12de0734154401380f6296c009803b1ca206dc59a8a25193501ee52d803b0026235c306933900f60f24088829f02520af4728892b1ab206dc0ba881b11e20c0c04c840707c2326a203c03b14b60f2414f860d26721be446b8699033612ec353809082231a6401d807b014a06dc0888b348607101c1ba93f68223326c5f88a15184503c6183819a80f7296c065803b0026235c0db807b0792044415e83f10c1a24ac75193390d3205d440d88f101e20eac1238c9b14b600ec1e482bd053e0c0c1f084bb857a066c3a087270f0a1db4955880687c3215465041598032003409f411194b600ec00980cb022206dc46b860d0d324ce403d815886071b343bb88192445056659a89a501da43dc87a8777101643e2088c03b058a004e59a8a5b00761a640db8111079223c402b8013019602940ac8303133e0f944358e10822300ec15c8a5b0026032c59a81b700ae029434c83e102b221ac50a8de28027004c01d81b70ef5004e01d882907e206240db8a5b0c1a0f2400989712672174c34387a51d46044437f82b909761eac508833b097a07dc09289230a321a9c15482350112091c08344bb94b6183401d897106ae0c3c3d2811100f64ce43438b3500ae0fc434c81750792206c25d94050f7e21c401c8e4f05460c0c0ac80d521ed0c0e4358e7e82b321ac6a9411194b6183401d897107e24ce4343817507921c743a1815903ee0c0c08893f5108b0d047f847a58c1a0fc40ba83c91036090437286f3007204443d24829807606dc59a884507ea20a402b4845807606dc422877b90521dea422c8f50d3203b459a89a5031200ec0db8a5b0c1a0f24009897100ae174c03d8a55097a146452e884521ed297620786c51ced295699c88712712210247ac69901da2cd44d2803b036e0f8452d860d0a2e25c402b807b223221164359074905321ac42a8e9a8f4b05d473986f28ef73a644298e9484cb18340ba83c910364ce446b86870e020994414803906061efa34cc1b1007512ee1828c9a87c32edc5368e94821707343c1403b94b629f401d869914b629bc53e803b0216317442b8ca0821717fc287862b0c92258c38589fb10563fa41c8838d108a210c860873d13f21e3c063804b0b56274c25d84bf0912126404580c2807700ec3d281b8807729bc315803b14fa1e9462e8b3514b6258c52e85ff021619241f089bb14aa1dec3719321075a0f3c605885719ee37ec16d8e8a8ef7215c67b8e811fba17dc47a43e198f616ac53d897914ee302c33b83e11941042e59a8a5b12c629742ff84e10a223c643bd810b14a91dee59a8a5d0192296c1e78979264216ac3bd8777210e202c844410b98162f542ef80cf19420f84643810b0c224fe46114a5590ae39c201dcb3514b629bc53e89630f4a29740648a0314aa06e452d8a6f12c617fc45080cd13f21cf439c8f19081a229c1e78a77150620ac4fe878f027a16ac025844b13a61e1c244822920d2424c84b9095212200ec0c94a838e721c143b7830706ee420252ace271b06334c6e38e2f093f17dc24f47a594b629bc53e8963166a2a0c0d987a514aa215c7388e811aae368c05684e921b11e9659a8a5b14de29f450181b3134a03b41ea86690c522a0c8d886f911ae05d440d8a8914ee0ddc878876f0ef620fc45380950f4a5012544cb3514b629bc53e8963140606cc8d886e311ae1ed463d8c0b1922321c5f88c23015a17bc27485bc9507296c5378a7d07aa258c59a8e271b0602b471781b31a56035431184e90eb228dc1ec83b51c7d29f653e8c9c85b70dac28182db25920e04a2b4a818152439253fc5a7114d29f64368c5c94f7215c67b4a7786d630da085cbd5186e312c0858c0a94eb035431185810e523412139c273019529be5378c9a8fc3185424887e094e302ac527ca4f1fb929be4378c5c83db23b41d783dd047e07b470040bb817600a2536c4f31cf9045e3ca81170a5529ae3898701009529a606a8a3494cf0ee40c24a5f8c32297a530d3151199297e30a8d4294bb297405680ab197529766c880a919c1296e52d8c9e946b26b496e8a56835b0dd40ed81ac8eb313a406a8a3486fb22ac456875925920df40eb4a5b90c61aea4b7c81f12dd296612082b3173529561f083df1aad288e18388a08d77288c59a8c5d0d76295452c81b7140606d45ea8ca117e2321c2c088cd259209dc53c80a50c76302a52ac6bb18ba288c59a8c7b14aa06dc5ea83c1140632840da8bf107da296a52acc7b18ba288c59a8c9d0dce06dc5ea80ab0bea321c6878f1712911aee62e8a2314b21aec4258ca08d77308c59a8a55036a2fc406983e9036e2f54287889b0686321c07687c31b12233446792c9111629e435d8c0a94ab2cd461181b717aa31ec52a83c107d2296e6798c8694b3217c64e4a55836a) (ReplayFast.packedGroup 6 0x3ee455584071d1a1b240ef88069343022c2444075814629f403a931313421b3470b88929343028c31989a100ea4c4c28987830e1a224a53ec0a300ea4c4c414c85510d632aa29ec323225512ee4358d6083bb18548644075814601d407683f3064607c41e282bf0362104489581dd00c6088c29e827883bb01d419180a301da0afc0d8912b0c660f1410e83f311e21bd4208862f02ee07c40ee88a1198e39cc7dc87510d5e16342908829112507761e282bf11e21ab45678a7d0fa6064439c80bb8d92012a03ac9a101460f1447880750d4a4ebc4d08725014618cc05d84bb0ea209140ee45db803a0f146c3841083bb028c1e2827b0c660894208803107e6077225dc3f50e721b2426740bb803a2adc1e2874d0e960fd42ed824508222b246c380ba80eb268405183c511e201d20eec9ef097501d64d080a3078a18cc03a803103ba176c54b86d50e121c34550c4071127218442a8cac880f0fd426741dd814618cc1e28075043a26840188ab70176064466381bb078a18bc1f98011035e39cc0ad8893005e0774203419187ea1ce40dd8aa1099d02ee55b83c50e9a145c31683f510862a741928a5c80eb268455b8725014618cc0d880750bb627bc25d83c5103a18b41fa93bb10861cf439c82230fa6073c3c3827d0a26064404488650175176e1e2874d07ea104455f8223158d01d605189a1036218cc56489ef00ea176a567d2e10d5a4cfa2edc725097712ec30c85db158a1c4c47188d1263e33e4566c855191d01d6051863313422b2440e862d07ea210c39e87390fa6115c0e781df0f0e224c11a827d0a2601d41bd856d09152b2e4308c8095932adc1e2874d0a2e207431683f5153a104455f837b06ea33ec7dc4ac7848a3d22550c94b15412a8e01f8aa2958b32044258c82958721544054ac190c230a255fc74d01de0aba55ed321105a1814a024abb93da325255cc86b10c232a2541c3f1056a09041e282e125d20bcc08e8d4c83f70ad412083c5150502e63f781fb01712ade001831d13131b8c4c44ab58f4e353a394c729183d1fae40e87ea94f74e2453d4ab3813e4fca558cfc31d412abe0ee92ae80d31484557806901192abe020854894f729ec3a5406980ca01a48684aad94ce30f2554c2070b092a9e27884f91be52a2611c8a890461224e11a8f0711252a5e1118a9704f92a8e11191329543077c11a4a83a5fa2a0c13d49ff81a627fa099caa101a604ca550cd4b01ae345a54cc793200e113c8014011803e00440f889de94ab090c24d45b98c6616e472f884f1cc1284e40f892d0039174e2e385d3098517762ee81a893ff03546ee412782f2049a4eec063202d268615f80a2922f1e141a687508e27034c06b8bec8cbf186409688e28bb730ac4278c2886ff09fc34482788353176c67d83aa826703546ef41098a4a33ec7dc804a814718cc0d480a317223404084870d1dde284c54c886f16822e045c789ed16e90426437865e8147028c675836c814706a4051886f06da1c344d389a1269e25e48d887ad0bca04cc08484f910aa335c71e8e370b32185431c897d12fe4b241bf436d90de06fe4308c62832b0db467c41338b96115c025873d110d028e0d48713035218cc330862d274e21bc4ee89ff0266028c06b8917032a1c940df491787760ee466a41958c2a218471584d319a9028e31980a3038104ce4308e3481470f440ba86330cc218b440e80cd14aa1484303813306f6178c0ca89170145295631986611a020ddc32b81a910de1dec3918a5524a614bc90b49ff90c237324eec8611be1152e30a854a8e273bbc9b541a9835221bc4358b928333124406d8198835306a4675857990de2aa20d4c633035221bc5528aa90c0a0b240e041a98c6621bc38981c315522a945be81a902ea0a348d8857910d62a82389c86f154a2aa431981c310520f4c680862d103a05d4146860d236227fc2f1871313ba115c24d83950b1a005c194819495432a846968aa715452aa643588611c8d2a9e30c812c954b21544358e489547372c4718d2c9543166471c4a8d95422a346944aa181aa035c685468f8c5a4e9a2bcc62d0e021c4c34784570af12a6e2e48ae49533269c2e5897702192a5e01f9132952b0914860429987960a62549cba709ca2eba548c457110d14c63db8ea0800f1824003437f8bda05b430a81d70922384c1bf8530951f0cec1244a8d81a63712545c537229520a61e985c90a4a20bc414932095131a1436749578ae2255a541c047225523d60bc8aea817323d405c802889ef047c59944ef89ee13bc2728ba289ef2eac27b8b9e94fb03bc9c48a7b848a09fa2c5c81d0482162a38fc71f165529763e9881d14ba0b847dc845694bb194432a865305c2359a4abcd73061605a248bc4010c5a069c04f82ef1252126c4ab89171f7127fe380887713fd0bbe36d82ee8caf297432b40a382d2028c45046578cae310253bc0ef0d45297632b8a5c94df076c16092a294db377406a8d1494bb0dac6164a55a3fa37c43d08dee944b47445974a0d8b92479a4d2cb4d10c62d4a4cfc599166524b638a8703009523d647a80288567090415982788a7314943c7858c89ff1e8429c41a989fe13c427c8e6882af19c49fe40b589e213e473640a387a205d40ab815b0352069c0e483510a7a02d40514923a82a24b247ac53d26bd21c619a830b25e5)))) (q (q (ReplayFast.packedGroup 6 0x341a47ac8611a45231e4308c8c9177186450b48b390c23042438c861199921664308cfe905f05b44639400905b301c50d8bde82e70fac40b817290330f2440d862f07e605dc29089790c0a4c8441785e30df2126c04f80a105ce4fda403c60d0a0d1f762f685e5153e141c674478181ce35c23bdc59918111d1e0568af683cf1c240f3459d8b3a2fa238dc8611d111b9e914815f82be43d2307c60f09351b0661a8cdf17c51aee37386eb1821160e55485828d3f1b043c24667815602b465c463b991e30ac66f8bf88c1f1b7c1d5454b8b3a1664635433186620e2a035cc350a962c9a02ec05d00d5072616081c883bb13940ee45738ae6255a2dcc8230d75168e1f786668af315e44b343f787a62062059c01d01650cf61fb833c8b130ad46d042538cf6094a0a8c3b102a1149e33a871a80d71a7c03542038576080a277c3bd117512d62f68638832711340c9409587aa0252073c5cb079e11ac08685c9105a1c140c084571e2102d605a8a92814721bc073877b014511ae1e7810d105d039e4378c1910de039c0df8be718ae11ac6328a1d18b111ae5f3893111ae46c4343846b18c2128e4448c5888d718b42e5845703323162221c3dd17ba320c33b8c128837215463240e790de039a204c639116609a21bdcbfb13162f12170c28d03850ace2ba816884d302b49e041e9848a133a0d4c3cf0f6620b2073c1bf01ce05f462c8c1918ae065c146930b003a2cac3088c0081cf2f2c62c80e7183105065e5886b1a0222840668c6118821f643e98739030227f462d89ed185e0f3c086882c81cf0074595863f1801038e50f81c2804b00940e140df86d2305a051cb8b09ca2e32023c1e90092011c06540318466472c11c401d814633ac018801d01be1a3c2de40df814633ac06f40a38062038c34780a3003a18cc17080a30062007415a83c507e21044071868f01ce06c40fd870d0b79039e3f7820b028216f2071c01d01ce340407140e7814600c40d4863328620f1400e80e70afe09a42c580e281cf028c018801d0c5e06c407182b5078a0fc4208884301ce162a0d4c0a3006218cca18801d056a0f141f88241137e1fbc35881a90bb63614535871c83531fbc4df86b1056a0f141f88411048206a410582b3158e1d1c40e862d1086162c1bd80e685e706a43f5426582ba1f744944111800626246ff40318222028c0188265129e148400e86330b7a0b0c40e862d137201d40dd870903be0dec13e4111803a18cc051803104ca253c08885bc85c306ec4f785bc84cb007413282af90aa2cf2139c6a90b05099605180310c5a26e403a87090c66474c36481df022206ec4f787230d1906464308b5282230b0c31689b900ea1c240ef827d0d92474c68083c5277606c40c88aa30392201a084cba9170a2d1c4f68b7a81c7215415740df803a1c7205fcceb081246c41328272806318cc05f81bb0c66028c05f80df057e0f1401891d3003a05dc31783f300220424290811119d6038a084c633027a13dc0888ceb0a2e13bc8a440dfa3a60f1415f88f10c5a0fd442186a3037650c40088a5c817f18cc05191d3078a0afc478801d036202fc06f8ceb022102fe0ba83c5103a18b41fa88430d461f640848527017d0abe4358bbc81c70f1415f88f1103618142f19339105e1b5c52a830281bf0abc07180df10b22eac50e8ba2855f2d4442c8b5482ab2b1c3a540e396de21645b940df977a2ebc5aa8889174d02fe1bd8a7a803b037c051801d0dca0fc415a8241078a18cc25180e30e2e18ec05f80b9142606ec52882610c5e12c425a88f481c7028c00e863301be1a3c07181bb13de224a071c0a3078a00743728375056a23c412083f10c6650c40d480df094618bc0d8815501c6069c0fd870d0dfa073c24d881f0756178c073860f141a16342d1887082ab1b9434787ef0416050444940df85c2037a05cc3c5056a090405f897307e226fc3f780b90d62082c4e48ac70095037e31985170146007415a8ab70dca0f1420d80df055e038c0d8815508d6088c15942af87e209041e2857f04d20eac0178a630886436c15942698dca0dd41e282b511e20fc46d482af1505055605183c5003a090415a86330a2e23c4372841b156e0fc40d881fb05e6039c1d582690886055411a42f3914220a206fc0a3078a00741f882b50482037c9ca8aaf0119037e00e80a30c66145c20d82b507e221c41e288f10dea1b941ba8ab704820bcc2bf85890b160eac37980df14c516266d48a830c5a1622179c0a3078a007412082b50c66145c47886e508361bd41f88871156e18bc0d8858903f6039c2c583ab0de6037e22180df0b71039e1ba82b504820f143cb8da9064a0acc1bf820b01ce0bca20dc3c5056a2adc478824107e21b941ba81a9137e1fbc358821704162a745638747103a18b4084837b064901d639c8406803b01d405182bf003a0b840e4c70f083504264218a5d0d45007603a8a7d003a028c31981bb057e33ac6fe8a2d048a077c550401d81460f1415f88f100ea18cc0bb862f07e606c4208821d039229f4387801d0f021e0c36486c3044a042495f827c94fb01d4170cceb157107261e281b1043a0fcc008862f02ee0afc47888070e9a2b3c663870f05c200745558fb907561d4412186af03921622403c2bf078a0fcc008862f02ee23c442187d30fb2252c6d48a5d125a) (q (ReplayFast.packedGroup 6 0x32ac507c85718c1216e10283d30ec6128c62b885b1905283693a84672091272639d890e8e572cac42b8b3c8e531cac3948c2a937f139c27d8b3092e72f2c62d8123185d243e35783350555128e25188708e5b311c1b48c588e571cb43958c8e81bf037c60c487190da214c63242c98bfe0b240dc44a3840a17fc16483d30ec621c443684a290e321b460c44a389462f9a2cccd0f19110816102837f80ae2cda102c865040a1664432837f040a217c6078b39036e1f84462894510e102be05788bb815a02ac5e140af963e02bc591437f840a0dfc2cc48b7836a2faa2ccc85f18fd0dfe0db88b70b3222dc59c820517b24ad445f92a706fe212c6554599836a2fd21bfc37f0b32309a45bc85f040922060da8bf8909b06d459046bb836a2fe41bfc1b70dca0ad40888241078a273444d858b0e861d143cb804b06fe0c947394205840a32b46548c81167606d45fb8a75191908166548c81167606dc5ed85f7040a304435d9401077a244445f8383036a4a9c4268bf6840b320459d81b717b613ec1fa8881185208141bec1b517ed081606980ab06fa0812440c3c516762734392889b103a320437282b5048206d40888345191a2fdc4408c5090cb2194431885f18c1222646289451a1e3162440c4911b26188c06a901c90e334bc6454865995221b4631409981a60262426cd891919166666f8c8a81e303c46328cab10ce32b2078c0f1109a216c63140f198c22144654400fa3621c14777860d0b960f540ba881d07f610c4078800e8497228412587e68863172c23582b78ca210c205fc599056e02fc1ab41a98faa0c1c0c081a888631cf4092442f885e10c4440485d91e6467a42cd2a9109f0ec41ee84048e9718cc012424b819a1ce423a88a1080205dc40e878f0f2e269c1d5824b1b6e1d2a19fc3c5147d003e092873d121e0cfc0c0896f20fa003c125407b80f6213c42c439187221042078c5cb01e21c149904819813a092c3a5c67302d11ac6077874b0d620e82405c7970b151dee1b791428d6b1ad42c5459985aa0dc454342b791ae1ecc8d88175078622dc1d186d9056e1dbc092410d934e24ac2e5810d0b8e1cf44dc41418d5a1ba2051c6130c2a3a02035c0a312e601ac34781090147028c1a3806b0d1e028c05ac8550169028e3bd880b15721664051828d014621bc0a0459990161dec317801d157206c4414891d11124b244bf886b19162f6464a86150b3212d2405c06b0d1e202c40c886f18c92066405885d00d61a3c20d480b803a01ac347877b0362219440c8855191e304c5ee861513164b244bf880b0969219634788929033206c31781770c0a206499c86f910c91dee3bd806b10e2223e42a8bf890e31a3c3eec86b17e91dee03586330fba18b41ff88712686210c3bd8ab8911321ac3f0487180d61a3c3eec8290c66070442a8b3d003a304c05684f90c3217a43198893037646c4371887110161f7431c4871912646c437c88d70d0e01ac4bc8047020d1f86607898b17b11f764bf89430f03343c647477b8e861d1404a81ba8977215425d477786ea3fc2123c2bb0e7e39120eed31f03b9041e15e83f1018e07f439f86c3046a0aac1548063260e091c08380ca8943215425041dd81aa07720fec1fd14211a7e39f869e856f18348d8820f08d5028e4378aa480f7215467f402f84820adc6ff837f005e01ea035c06b014606564358c2681471ddc0ca80a30a0e1834316891d07ea210c3ec8d0100d6039c60b8c21178a27b460a477780d62b02272c8611a290656035819190aa30aa035c0a300d616d42f285b10bd217ac31a888f106a18b44dc85070fba1c940d88d3f0ff639aa084c855190501ae051801d111e18b41fa884313721f64392806b02120644283891d0c1a0654283860d179e18fc63b41959a0235e465b8d8f10d627b43c08d948323064411f819512b218fc27281b110c234fa272c86119cd06564308e6a832321846cb41098c5a0fd442187d9137234045c1886b10c22e8c5d2873901ce247404a8b79174227b45a2406b8146223c00e8109032a141c30680c9032201ac272866790d62f62297c86b19d91396262863f191501ae283860d0c5a24744dc872507ea210c3ec8d0101ce01ac5e88bd30b321022035c98b0c7e22fc6988c47190a27b403541918c5a26e41fa88431a020074444862d123a00743bd85070c1a173c1e484f90e4a1f641fa86330e7201d40738a0f09ca064433344e5903a06ec00893f5075636dc0b48575213e14bc84341958146223c084801d1166120411f84f90c5a26e43928d01032a13940d888f507c61f84277c8611a91139627c887107c61f844308cee832b08fc31f84ef0de232320c8c61501ae0652084c62d13721c941fa88430fb2340400e81910a0e247430688bb02121ddc2628b38821318b448e899f0a0e183407381090c2a139431c897f2592262c58f48bb9a0200745ac8b61167e21ac4f68b6301ce2d5a0c8c9bf141a22ec0c881b1139226d43788b3a941b21845d649c990c22d2a4dfc86116c9223e42a8c8310aa028c4df82af09022724447440989f2185420449c9937e18fc64749bf803a304a4c4c86b19c925ce4358c7e911321ac60743319112323a148c331052124464c580af12d50bae1df86f1102a262c05788bf118a42cc48888ef05d5259e4308bf692af1394742493190c2) (ReplayFast.packedGroup 6 0x2cbc64085ff0b9604140dc80cd123231dc39283cf01ae27941b58c32820b3204146800f04b62fac6228013040a4a9c48f8369109d037e06f810510c63062082c0df020a300459585d118b105462e88bd0820b218c06fc0df1802306459581051796262c46288af04d23162082cb2b015a318c314828d001e0f5412d8be718820ed400983e901a6187c51b84f5136e08444dd8c5a81bf04146148bfb164a17fc2e583b1015a037c1bd8bc5118a17dc4a281b9019a246460f873d079e343c60a86e313fa0b6c61040df851a003c12d8be1182e004c1ef8b4f254e247c06f851a820b041406687250e7a1ce40d9815104df02bc5918c07149e2f0a0a8c15104a22cec5ed849f191909462ff846a82a30f74128815104d2035c42e88aa82a32f440a88c3484a32c7c593815186d619da082c10518222f7c0dc800f04b62ffc00982b1136e2ff44bc8c08820b06e41ee8151020a138428882510076096c59d8c8d015a034c943425b93a21dd2128c20511a24a9c457931f123e213c128800f167609a464642518c3e1cb42ea849101b6131a082c1510c020ec41ee86290c92041468084410b4a1dd459d8c7318a202b406984f506d23f1c07f415187620f745fb8b21001e46c40568be50dc60da4a2a93ce820b004c10292a7123e213c46688ed11a6187c1ee8105167602b406993cf094a28da082c16f001e0f548d88163076a1b8c08293cf0e5a02b406d8d8d16523c540a84205969e3e9c594800f167507ee4288c1282e7212c632404790ae304a01cc099055a00e402380e1194a05cc23a8d9882e702641568039008e038465282c3022236641e286b481c3090416183c5103627bc495870d07ee269c14f85cf03f60c940708302808f0ab463e8c25008e32940b98b371b32002c61c87a3077618c40d889b919122f5c392849101ae13a495a80ab09a622fc46290b30c3634c445786ed1936136c07e8d0108a6015462689ed04dd05ce63e8047194a3094156809900722fcc59b8173194e34ec468931f04ae32220b9cb37001630e46128bf301a605bc2fa881505860f1451f8363191212443118cdf09d2233446888cf0ff64ab4489931f11161c9426c931303ee326c3e185530f46209c40986e322d1043603a9312820f12a44134047984a0ab404c803905860f144f7894f17ae269c649879d008e0fcc2088b3706c6002c61c83390596008c626404797e60b0c0238c39021a0e8c65383371899011e4a78c9313de2f5c0c1825b117d00e61bf8c7d007230346528b370f4624dc4de89451a5e322201ccc0d076e0264156817318fa0f2414f8363007211d40d88ca7166e2f5c05788170bee262c46288c311de25144818023189a0b2c1f3882f1912343c37182511cea1e743ae403997e605bc0b982ad01320f2440d8c0d076e0b8c1f88c7d166e50c40dd80ad0c1a46c446b86e30e0a1be402384a3189a0f9410282cb020e329c64987bf102e17bc01c823d123625242cc417386fe05cc5f98c0d184a08fc1568c7d076e131465286f1036224445eb44c5981a309411f817317e60ab459b84a3189a0b2c1f18c7d015a0edc0d8836717ae03242fb882f1de2103c77b44a3855a0f6404c4173984a303463e8173194a0dfc60687a3126e26f447788e7166d05ce1568c7d013205cc1bf43378f92051c6444173984a0fa40b783b707b231341b386210596326c2518ca70f9218940b989c7119a242441c8e5905120cda251cc2507d2201c59b8c8919e62f5a1ecc3c900450dfe61c800b166d0ab61bf8c5f01320ab40e0437f98be47a462f8c7d166e002c61c83af184a0f741b5840512424b242058bd7123e4a9c1bf8bf3051a37221bfcc5f07ba362464442ad88ea3722102c68f040a326a12dd2a719be3222102c621136e30e44bc8c92813302641bf414f860e212204cc2050132096c15681b7029e31fc5ec8c27018a32ac2fb88dd0dc606d45fa8b391a7602ac466894314390cc669d88b6829f0314198825b055a03140da814e87a7188459a42ad841a237434383c90bfe206c1f882b504821b9408886f3007206d4156857f1ce5096e12d8c0f18fe23743718b39015a06dc5ec87e10bee287a12dc0c504b60cc64298c8284b703140da825b18262f7c5918a75180d096e06281b504b603140db89bf10a62f7459e8c8f0bee41e20a7c14f04b7214c5fc414f90a60cc46154099840a053c04c8c6104b6303c63f85ff07a6309c1ee83d917b203a433b86e306d64c841e78c3a87b30f4c6138c0f18fe0f548d886690dc6313c1b4884f124223b49e780ad16710f4e60783b118fe1d8c9d083cf07aa322c3a1874518762f643f08ea90bee23144a28b391a1e0b6c37189fd1929096e508809987a621b462b8c19180213143758bcb07aa096c14683b517ce0f6459584fb015a026212dcc57183213145e5823f18ca06cc5f3825b16550f4e4368c5718021bac59580ad07a62f2c2fb888913150f4e4368b2b18ae0f540d9876317ce319453a8c588593051449292cf02d1053e42d82050946309c63082c9142e2ce41e985ff0c52040c46b828d189e4c843438bf50e02034c1b48c7f191647dc66f819911a24a9c22b88f9123e32740a781a4859331841648a168947128c4368c5690b7081442d8a1b18c1287e4628945143b343c6454a1b87a61d8c50bc8571955284e06a8c8a9423))) (q (ReplayFast.packedGroup 6 0x187c7d38a45183d041e1e085f5164a2cf45938b31139a1e8c248862319be1c9446687fb25924ab40838184839b2f145ee8bd104d22734248862304a10546646862302a106b69bf82d082a32cec5ed8c2905a22334964840b1c2630f408d81ac80f3008401c809900f2280c0a88ac5180a01e40db8bcf077a2cbc054816d1406320c40b82bd07e2237410681b50dc61c1437c8beb07da31dc2c088cd11a64b24476850302fe31e44bc87ab03fa30cc0e682a9047a0e2c174825e82a3008401c809900f2280c0a88c1303ae212c60841d7836e2f0c2fb8b231406304c05788dd036a1b8c5ef8c0719b616020a8c0210072026403c81b7015e05440eb825b04df06d412ec84b17ed096e03c81b7015e075c0cc83ed03de0ef46798211909632320f7c84b17b5075e0db88dd036a1b8c0eb8b21178217dc4c588c5128a343c5f641d787920a7c1ba83ed11ba1b8c1e4829f0bfe075c2fb83bd131622fc46288c9254e270c48389451cb23efc067814503de33cc12d82111869096e46e86f90a221db463481fd08323212108c2110c4e11043248c850b4a10646344211990e27541b98c4683df0fb4312816f102e2cc424885c5095a147427184cd165a20e43e187c7166a189c2d2858683af06dc58f875917a105460108039013201e40db80af14062cf45ee83bd03ae23144a28211036e280c5ee85f7167a2374371878080f301e46028c1d047e2cbc0db8bcf02a2320c0f788cd066107be1de80a9259223b453c825d19021b8c46e4151847e27343928c7712b222da03cc079036e03240a881ef036a2f7a0f7c1510806096c0f788dd0dc6100c11f82750ed1096e3b4825b077a08fc48886f106f907be0da8be082a3065c31281510c4a07bc137881b0792237410686e30df20a2c1bd88bf254e0ac2145c3ed0c4a065c057823f058a000c15680d305a2419446688d11c1a21fc6db92c911f20c0c837898b051642041958bc8855b08fc58f8275877a2442137c625032e054431283d903df06640f7825b909630a20f7c2d1119a4b24476898b11ce2f6a0ccc84b167505465fd8c0704ea20b203cc07904de06dc12d8199015e0fd40a881ef04ee22fc46292a711de0ac466f82ad180d0ac660f8c171b262c92156ccdf11ce2cc20a8cbc3178a2c7c0a88bda80f301e41374199982630ac5ee8cad077a1bc40cc427589d22c8a074c0e9167509a61348b1e84df100c0da81b70ed22f7c5f0825b077a08fc5fb86f1122101e603c802283df30440f789e284b7031446e8c1318562f7437183bd033308fc4884079836e02bc1f78403075a0f241e181990bee061445f88c9254e27040f780791a0216e430f825b17f609bc49b425b85a2096c591426f8f46305212dc16f032e0fa411f82eb0d8107be59d8cad1852304406992a4833302bc5e18bc5178e2f6c11f87a30bea22920afc1ef19bd01e60b78c13185630fc11f83e905d5008601c8099004201e40af8a0318ca258c12d415f9406258c082407980720264010896300f232044318c5680f300e404c802100f2258c631815f17ce316459584e91832035c0d98bcb015628e20afc96318c605cc5958c1901a60fa40b7819712c6318c2fa8815103a18a462c80ed092213a43118d890ff6066446688d10e4a4b24489931f28c21a8c95a851d09b20e341cc8bcb084e18042f1815f0a2231542148659007602944fb87d31cce28240e78647009209fc2c28dc10efa2a620afc72518320b043c1878502be0e549bd41018f5209d203cc039013201e401040e989d2323203cc96301d201e44b18863020109a62748bd082032cec5fb81b317b629c4646407992c601e4074c863185101e60cb82c112c603a428880ed10c613841ef8b3b191a31cc06984910c463f3c0808a3711a2191c03c80a5263e496422d84d884a31c943fd40e992c60b0443181971676034c0768c8d09d243d2023c3070ab5008601c8099004203a40238a0318ca094412dc84b18c5095e288838884a3011c12880c918022f2c4c588c5128a17dc2ff8b2b015a0aec0dc83fd18b213a46879085135a1b8c78c80cf11964c82128c04718022cac0568a0318ca06cc5f3875918b108466568bdd191e262c69e8d2e83f738548b54047808e280c082c85710c632b2023ca03008e215c0fd8a03167a02b410880c917ba292c5fc82bb020a177c84280cf0a223c641238c8f1dca422c2b484d52105084650181b323622fe437c83df1406084428d836906d6314c61f833d0fbe0942108ca03123e4a9c7e78c8e83f7280c0fd8046840b1eb40c041fb8076215c5018b3d015a07ec06482bb020a4214288864707f231d20fdc0ad140606cc5fc83df0c3e041451b80d5191d04162748c8e81d3280c641885718ad037e4e492d6804300e404c802118ae037c42b8c828043037c0108c1910ae30aa010c0df004231945958c010c223162010c0df004207ec4288b3d0ba2323a010c02104de008405780df047e081408280df0bfe215c5ee844301d20dac3719333187d081611f83dd16762c7c59e85ff0bee03a433b88170dc605c499083cf164d00860d980df0042304c5ef8b231a76234498f8257180d008606f823f004208145fc8a5317d90816056823f020a46c437193cf11d64a9c69d863a820b32b45298c8c8043037c59e8b2100422cc206fc0df18ae30744318c57180a) (q (ReplayFast.packedGroup 6 0x12c4259877e82cf356c3c9844f0f15028e30b80a2825b090453786fd040504a6180831a81c7078491f40b585c601ec0968475016a25e444940b585c601ec096847510de106c15e83a302520b8c03d812d08ea059c89c85510fca224c18286330b5202d493d9237057a038a0b3c2e300f604b423a91af1125042e286869f02860df40854137944a1e942788a24825b0b8c03d813106b904a6171807b025211d41f0812d025201ac72882e300f611d44494129826e01ac0944137826e2ae2018c335006104de09688a9105104c61e18776825b0b8c03d8633007601ac05f81c28257148409b40bf87fa04ac09882611d6a277a03dc07b02ce00940ca80bf111e20a444989791ca20f0c05a80230aa20c1430983f9025a154418285b30bd20c9c62240bf876a02fa0a9c86118a102fe31981bb157225e40a98361017d054e4f087dd0aa20c1431985a902c60f646c6814d0cbe179c62440fd81fa054a05fc36f017d0fe65a788e316510f6607690cb10d60f621b0c3f5103a0f0c30481df26720d840fe81f687ef316c4db8c40876f2f9c5a78c4086bb21bc4358c6080f702cc1ae807b032a059c0128a5b1ca231ec5f88c0b09022cd21aec12900f701ec1fb40fb8e0e1e1a03dc19502ce03ec0b3802500d63944319835d076e16f40358e5107f210342f6863500f50fe60358e51003a18dc2508acd0c7e01ee50a8a2b00f50ede31689b907f201d21aec06b1ca200741da85bd00d63944561840d0bd6179c1db8d9f06ba3a4a206c61905a24a9c4be8e5104aa215438d40fb905201ac31685c3003a0fa430c871d120a4c4c16880d3047e03ea1aec3eb0e660d721fbc195004a0fdc012806b1ca2259a1fcc6030f6e266c09a81ba876b0f0c1da43f78d3201ac304850709750bc6178858287e7036c0698bac87cf1d44352878687b3199406d8baa876f17ac2f38e7a82cf059c60a4195804a07920b3c025032a2f844308855185230ac4bc816701ce308460b89b718450ed61ba9398875b2a345b34025804a0eb40ca43b1a646261a1d6c3ad004a30541258ac0875b00940c843958cba475a1bcc861187900960128b27076200944378395075a02cc30980cd0e4a30bc5e385ed0b2a218461e88a9186a30cc248837887630094593886f004a0eb45fe8bc70c7e30d21d6c1b1185d0e56012833190aa30fa186c233061a39ba10ecdb705f906fe2ec8a72804b0cc4012821d037d0de61ca837904a90e5627880d709b906fe0df806b078610040bb80cd11421ab437486dd1032008c07741bf8c62170c0df838b90c22cea0dfc1b10c62170c43081be86ff0f8c1ae437d8a1a1b1a1bdc8611b350d8635886dd0b45087631983c3036208720dfcc1117b618fc6464025866221bc0df8633004a15e20dfc24b037d0d7611f861501ae13c48cf88fd11f616d44a98254867b1f345c4433186620cdc0d8833990aa2f7219bc86f08350cc64378acd055e215431f863318ca474c60943258d4a1d42183c61314510c0e1b8835c85ef0ec46ce42eb807e466a174c95713150b4e12a837909bd0ade3879170856311d433042ad8fb61f5414ac143097d0a4614a829085431dbc066429588be119450642919bf2411a0f4c39903d10a2e356804a83bf173c2eb81df28c104e6006813884fb09f413f868b07321fa2125c167079e0334073873d049509d638585cb1fd227f41c6873d10821a9c3bf4269921e15a212fc5f3030e260428f80a512be28f448a41118b960adc088425d8616211c3c2425b8a421faa124c7f5238507b60f689f50dfe1c443d5833b024907364c08891039907b65bb89f513fa1ec43a2812482ff4b246dd817f0b6e07b2003c0070dfe1c4454784570f5a27ca003c60910662ddc00387b30e8a0922128d273233d07f637f8711060d07be1d582a106c1077e206884283af158c4ce8e088223172c4fe80c70e0a04440c041a990b2337a073c97701cd059e2e5843102ce1f6c0d441cd877222c20c3c18721be26020cec19d25f2061a0cec1230f4e0bda0c2c45713e504461839140820f147c2c8874881fb1c4c60f80d517c103a65e0814d179102ae28f84fe8133186c9d84079906a21c450740398d46210c14a86ad01de1f9c2b69414805f0f3c1da4021813200e4010807912c603f45018ac5036a03f4161811112c600bc12e86ba805f258c1e282c3036a280c1f881b70dca00bc0cc81ef109602ac4b183c5058606d450183f1036e1b9401783ed0c4a090464680e901aa33cc32c83b918e630f4288869f1b0a073c2ed402f84822cf46478cad17ba188c06a83c109a633cc39283e5023a00bc62940fd92c603f456280fd078a30740da8beb05862cbc06989cd0e4a31dc66f88d1004631140db8bcf12c6320446692c904ee029498f87390c52041c63d840702a31c244f44107936e137c63c89bb18cd03f616181b512c606dc07e825d1096054207ec1b50586041c0c28735109a2f842fa92b5015622fc4628d31115e25145fc8bed0e26273424884e91a1e1c9426d80fd0dc6114c12b8be8830b258c1be41078586258c0a881cd020e258c1618185078220540b78197078a4ad445f92a1254e23cc31d82b119be3e9c4e6873901a60fa46238a5b0e4a067420382910e12077c1694107967a041c1ba833e830b0e8c08383c1032e4ad445f92a70c762734680872514b6) (ReplayFast.packedGroup 6 0x87411a407d80fa4d6c9cb437b910e4b5a1bcc0d307d250047b1919e801f003c268405b801e016a1b6c00f0a090d960078bf286bb003c6064357801e34421a3c00f18490cf6007859e8673003c2844337801e324a198c00f18bd0c1e0078c38860b003c51042f3801e326a176c00f18990ba60078ca685c3003c5eb42dd801e3292169c00f18dd0abe0078500853f003c59b4291801e376213ec00f191109860078d4484ab003c6f4420f877a2802101d15708a2454a0fec1fd19aa212c66b41fd90ae218c67f41f78b0a4cec2c341ef8fb2458a0f2c81f1042012a010c00f0041077e1ff87bc83bb11d419141a18342346c3d08d1e83431e8c55a419b852211a42318a0c832343042674153a162213a09bc0d50349002e007800a8107112c04141258f8e0cf2084c00f1ba902ae2c880aa80af003c02b8b6c81c3003c02b40af81a6075a056c00f1d0d028e5ed8183192d01ee5da8857171d00765a9801d1a2901ae4ff80ac804b29b400ec0d701a63522007c01d001e0d7200ec07b00d621bc00780250146007403d8d188147065c0f2800f80f60074252807b001e01ae00e8330801f0074012806b00f602bc77788072362004c13086e3001e028c5f18e51154e0bcc61983e5029a17a42ca81a0815f00741bc40a3803a2c9a035c9cf004b007423a8024803b01ac00e882880d701ac00e833680d7007409b81250362223c8d886e31ca201ac00982af021213e405180af08360d8c07082bd012644e44aa82f2824b007409b8e51021217a415784f900d6028c05780e10672102c964897f0c7221cc182860526721b8c4da8acc81670d9425d40af803a0cdc057801d032102be09b80af129e27bc4d3879d0166007425140af826e054c092801d015e06c4035819a815f0f2401182c5003a03240358339021205b41dc80af081622fc0ee8855182507763f2823f1de2423c45a91391895066e084888f09f217a424088730cbd05f66ba87ca82a7394409bc01d1125049600e82ae819727ec72881c2815b0fcc5b840919c5210f2013c23f105d007600e80270c6615e417081e5004f024431881b1003a009c454891d068e01ac3338305060e02b406582030166302a065c86b095102b60a98b34812300743ee8027139e0244056817d016600740658136815b024405689ce812300743ee80911a1a066c01380cb803a21ac6278621019633d429785072626364c304872511a207744c440cb900e004a048c01d0fba02440cd801d10d6273c645801d1a0241d401388d723621a1c17183f503be0f2440e863309e203540658385252e083c0fb87ab108a19b2065c8d723621a1c68081df103a07b437f81fd0f7e16a409282dd12de07bc04e839b22f2446425b80ca812300743ee8d0101da34340cd8027003a21ac3328091002633d2048c86b07ea077c1e4801d103a0b8c319859504aa1c944dc81f70b8e1f6c4b89339012207f443b86d9068e145c1a2911906ae44142a1880d216e446c17682210109095664584f104aa16d422d8c2684ab197c613419b803a21ac59c415390d6041c5d8413790d618845c340ad857e024a013cab9003b009c23a836d03620b8c0568e51003a04dc0a9401d8c62247472883c9019a2284356847503620074161833f134e1c344d1827d0a7a05a209bc6310a82179448e813700d60c1c182863912fe4b240cd8bd117862f3c2048bc48337080c2058c0482a7009c056836d1ca218c448e81b102a602cc5998107163d054e318891d16462cc4035899f060e2cbc1748b1e815b009c23a8ac1015a0db4013838b019a1c940d8849f077217b40598613118e035c26982d3088607244308c72815b009c23a8ac106da009c0d8849f11660e2c31f88c6804f0db40a98e5106f6009c0358bf0804f0dec171836d02a6066c013829f1ca2184c12a91b10dc604dc5f68bdf015a2faa12ace5117820ec41ec861314ce4b244bf82551a72165427c84b484ab165412a437b85c60db40a9819b004e0a7c7288619139e46c440380130dc604dc31082f397fe311462380ad8b2a17a4056846f1a1d009e00e8026853f066c1b681531ca22ca4590806b07a5066e0a98633001e06ea0a9c38b139e0db41e382f303361a3c011829f06c6296c3e1896712aa054a179c36d078e008c263836d078e05d4262931300d61c9403a860b058a0df41bd8ac106da0fd4989872505c60bca1bdc4ef1262167447a837f09c90bce30c82d107d2034c46888f9051e467c11e837b05e613c4247845a898b131452d44c786da0f1c01180b3098b054c310896686db1d2c1b642d38b260b4a25dc3af1c8503ee36480fa895b1c4437f84568953041c64a42e98bda0ba2252c86b1875128e2a8830510aa2f74250ca051931127e4308bda89232d3c6238cdf182d040628f810088d727e4450402787ea0f24495870d134e171c55e802685af0b5c18a42b1856215e2055c5f10155116e31187fa88872b2c010437d8e0e0df20c2c655030904de09b80208863152c7da441b87920a7a0efc39303bd038672880e085b70ecc16d441990f248c2206c46320850fe60548d80834b0b2c1b381a487c3126425e43d98bda17a465841cd85960d9c0e643b18e8e2304681436187da0f94629432787be0f9462040b5877a25ac6dd407b8c6602d40e082e3026201ea130c61314bd080e1d884b4832b))))) (q (q (q (ReplayFast.packedGroup 6 0x9a4169850f0746195c5018247235a02340f080e307520b94153821b0fee127a1d1c44b049a1f2c07ad211210203d426d42d385a60ddc19fc1b5062311d427b42d387fa228c0ad844b04d20dd40bc8a030a1e0b4c39542d5889a118490e42d387fa228c0ad844b0586023401f822f05a6105c07a844d21050b4e263911108a2446a161c2c308c635ea161d025089a409a126d2112046116490741ff88de0c4443a8414813f05dc2f1809f035d055e244815701a5059e0b380d283cf032c128419d8ace16ec2b2417f855a156a069c17f05a606d40694183877a02a4a00920d0b62153c47540d385a62fa40698c31033a2f340ff818318d6079c63a80c518e609dc0528b2d14f2300c283889b018a0084501850f067e03f422082ad06c6296c9a88c4283cf00844298c711ca21472069c0d303fe079c0ce8bcd004231ac5968ceb0a06300a0f3c0d317d206745e681ff18e6438c08d83c305a6079c62182d506de212c41d889b18e9079e639884b033a2f340ff8c7304ee02941698c7518d62cb44e68503136e300c636885f18e201d416181e681a725e463983b307460dbc16a83c303fe06745e690e304ee046c2e684f1131e1ebc42580d303b60932069c19d179a07fc13b80a505a62fa463a8629139a072c19d82211d4e12fc32380d31ced0ece0ce8bcd03fe0ecc08d90e312f231ca1d9c3b312f231d428ec84b18e513be2d08a4887670b4c2fd83b30b42290a1d9c89b07864d343d782d906ea0c620ffc2d3036a2fa445f92a709de22fc9538b2d076630c40ff8c6d1a02310c6c98c6883ff2cb41e18b4f1f4e310c0ff8c1a87670b4c28e8c73018a31d41d9885318e114761d9850790be31c2277cbe918ea13bc59643b990a62ce21d9c2d307660ee431385a10a0d0ee61dc882305a622fc9538a5b036a2fa45968fa71836280c63a84ef8b0231a21d9c3b905a60ecc0ce8bcd004231ac636850f0f5213bc50286e30b1e39e21d9c3b31a020ee44258c7487730ec463943b38766310c165819d179a0ee417188c312060b4c1b389ed0a8614bc28e8e548a870ecc62182d3117e241c0108e510a1e06d42208d3513aa395a1d9cc4305a622fc483819d179a208c4f6802118d6143c0da844117d2275452d419d82fe06dc169417f98aa21b44318c7102fe00844fd8c7282ff05fc4318c7282ff2f342a1802105a6100c675819d00760ecc1ee854b173a362c0bf88cd12423e9c28d8d3306d610040178c3a8a97008416985430686143c13a85aa8767150c010854b05a6374c28791af04ea36c40838dd0833b0084169854319d62f342a58d0118860ecc5b48dd31aca143c8d78275015236c40ce8dd08767150c6808c4306d2152c6da8bcd0766101449092c90a9a2e740bfc02119d6362c964817f0a0630ec4bc8e528a9b0b4c2a18bcd0766008428791af0e1609d42a69195097d044608885aa8a97215c63a82d3140621b4638454390ae31d22a0c70f07b114f624e80208a5f06dc2a6451d945e083228bc5c9270d141e2a280208407141c10145098e160082069d40f01a603546e7412385c20c1c09183368a0f118422691548a0b143c010424d849a32d20e1d1b11cea26a40e1450188ae228227fd02508c6486227bc4f705d113e63a980e089ef212c42984e489eb0ee451944f187861dea277c18325c62902037c06f12b91396268835785ba032e065802084c30a441ab80d704c10b2619990c4816702cc16488f689b743c40d39180814302841d544d39b822a720dfc11b037d024604883aa8523034c06a829084b31bbc12c417f82da0ebc054817e89a3038459c40ad909602b2263c461089a4452262c85f195912ee8a291ba894b212c174424d849a12945ad80a919b10ce625390bf125e0ce2205c81b081512de34d8788896b1d843ad905e894b22ec5ad44a3967221b44298b9681771b0c05d449f893e11442269282893f49942309270890349bc230926288df1c8c09e84f716fe4542221d24108a640d221ec86d10be318a20dcbf510da2f9a205c81d01e1053e1fd814e82af19c40ab8463089a40fa204c7c1268a104a1f9c629073209041228a770f790fb62ff8830872727347f9889a863b0c746d5884b1b590c76429885f1b5d0aa63cb934c84a3038414f417980160a7a02bc2b9058a015c15c81b517c20aa412882bf05720e4c18e81b71bd60fb45b8817921ca377218ec2b905520e4c18e8251057e27340db872502f2330c5b88ddd00d613cc3118a3487270ae459282b9063a09441c981b717890e4e46e86e3018a0ef405483931bbe439452b83831bcd0e4e05483ed21ca307a18ec2a904a20afc15c8d6d018a214c6b742a990be094214dc9791875094615c82c5184d05e65b88cc3015235b206cc3e901a609447d3406d82f605e415c80d9005201b4037806307263aec6ff831d07e20e9415480030dc605d42e78177267206ec1f989e704ae10243b8897b05362e62204c0030dc6095c0ba87871e3250ec0b38b5a87e7000c371942887270fc415c80d902f205d40bd80291aea000c37183a5072609ec4ed80a50822000c371817502ee06ec46e8373044a0f641e987611f1d0f4e1e98ca887b3143c3c343d39672322c6278bf517b229846c943c78a1600821d8ce5100410e2e1e282c31fc90e16198829f06d6002c183437f88ae1ce4066421d9d6e) (ReplayFast.packedGroup 6 0x35f48b291a7237a127408a8e19260e0f44135814b075606ac0b1438584aa46ec349867505d6105c25d84f30752017c0309165234e085c15291b3040e435a1bdc6930cea24e449f930f132e105c27d85a90a5a103217ec255010a0bac8dd8551053e0bf434983b30746000427484f30a4d0bf6175825523761a4c33a893f132e13e420b42aba026021415590d285d70bac12a823504aa46ec175901305fa0cd48da42eb84aa46ec16991b523ba470c157c2550fe646ea12ac255236a0abc809848305d6191c157901306f608bc2418255236a14648d98771237e09f410d84d5070a10ec4ee90d286f70abc809848304aa46d4175c2c301090abe12a91b5055e021423e82d4855f09548da805505d600cc157864b0a7a1132157c255236a0bac21b86c50d960dec019805508860ea449c893b261e256c29e83cd055e1d7c22591be888700cc1758055099246fc221844b089b0f3449a889d0105112e33c867b237a470436a93af129a0a2c0ef444389d2139c59c4439a61e0f3221bc25106f709548da86cd05d50a260c48e9e84ab0954144808484ab191c12a428988ee47141444255a38a10dc869825506f510de3548477063d0dee0429013055703dc14f42898656404a12ac25108ee1aa49eb8771237e434c3e0833523860dec8d382ab106e0a2412a44298a2210a2074c14d01d2314460b831717fd03ae1ac89ac813f027c075443382f20c1a216c1e120a510ae0568359222110a62d2869c85171e3c14544238a1e4622210c7110d1620aa0a0c1410d450176369805c883f478c16491d4883b4874164922e882f112c35f433d88960cf2206c44b08390fb6225841e879b112c21043b3889610e21d4c44b086d0e8e2258432855f112c15740d388ce034a1c4c46901a50db623280d286b313b4069433f89d6034a19cc4e301a50cbe2cd80d2865b13f4069432b88c6034a189c46101a50c262cb80d285fb117406942eb88b2034a16ac45301a50b4e22880d28593113c06942c3889a034a158c42d01a50a8e21580d284d31af4069425f88c20ce202cc059096d05461608150830b198c0c241178af6045a12ec3ed02f107be31681ee805f00bc0bc425382da097a127c1e506b109364258e36848f215c4318e8884074e0472680be8273006409c41ff8076031452d406b879a03041f992b2803b01ac00e41e188be034a0cdc19b03c2433c195910e83c30cb4164419b865e43ba0b9c8530989056e9908313105504b612785570aaa463a092d183049e1564910412384820f141f883aa81e7048c09287571b4a415c07990a8824b416489780f32155048e25a875b0ec244d407990ac8217183c2f1410989be034a072c4b11321038e35285ff13a618f42d386cf0ed620ac4fe853b2829037e0f080d2817f066c24680d2815b10a406940358e1612fa018c753067e00c431581fe806302fc19f80ad0e1e00c4069850d0ea6037c0ff83fd036635d401a8697035e0baca1140df85761a7a05fc0ad096612e4383803101a605dc31782bb017d010e3838043028502fe286869f0086042a056c03101a6143415d8388808707943eb40358ce6059406140318896010c07280310622280c2fe850f036a0ddc0568035111a1f942d58a85017e050c25f87cb02ae4a6405d40bf8e7e1b0ca0b4035815a0c44018850f036a0ddc8d7862b14060aec02180e50896168412e80350d92089410c822f06ee0b8c14280df017e038c33d844d08a6021480f803d1c162592071c22f09fd037e6b587b90f221bd42c640bf817e103493140bf889a114c826403587fa112c02180e505760c44287825d006206d41bb80bf02ee04b424e80df0e7e0a9415182fd046a0bac9d18203097e4bfc0a18d85061200d4240844d08a24a0201ac03511b624cc12940df85760c442878784815b0c443158544806300c402180cf07fa05dc1888a03036a195c09691af03661c7c39684ed015a2f6c4258bdc815b023c1b48c5125762ffa047c17318c5013621885af0e4604f4007812322b900c615d804301ca112c02688470061013602682bb241e1134908407180e22efc42b8b9480e3212c4318b96809b1d4c287847502b5010e021844b0ea601340da8e51057a11d42728a5b01be04243f280ad089616b44d9404d8086112c1fe8177057601341c286570e3e04b4126404d8086112c15d80df00761d4c24e83fd02ee0a14123829f140618ac28781b30fca04940d7867302ca013404680e304d20ddc09680c3245a01c4047842d00b2480a038c219093d013602183fd048e0a7c31581af02ca0aec339803b140604943f281b30a1e112c06f8753093a0a14026806500e20a9c12080c304d248b4047c463208a3ff4265808f06d909a688b912308b24032123c04308960aec1fe8177048e0ddc096800b049b18ac28781b3035e19cc0b280c309a5091e021844b0576037c1fe82470c56143c0d788e50499091e3a981ff89ca208c158415b894a1392071c04308960ff414f8a030c56143c3f28125035e495481c88d908b24922021c2bb008606cc0d889fb0561010e16983fd1146056c22582690622280c0da850f01c61c7c12391ad011a1f2c02184bf0e1607fc1d482a704360b5421142478a1e0ff4451815b089609a40f0d3fb0885038e1fe88a30622143c0ad844b04d20b0c1fe88a3028a0c440da815b0896)) (q (ReplayFast.packedGroup 6 0x54c64784f3195605ce8d784290a8a1b844dd8c3f1942163c3ce84a082a72cf41ac8c8e820b04140c58caa820b054c082817282a70ba408a8bf90c5603e401081b317ba062c655854502a626ec2d28c991942041c61f91af00e5054e174811517f218ac010818b1956151459e8c8f06b2054c06b8c2b07fa06bc7a282bb167a0d6417480210a1e04545fc80f9242248640568ca102ba01cc8d7837682a70ba4010818b1956143c87a82e90042062c655850f220a04545fc81b317ba2cf407c8c65058208ac15d8c1318562794054872102a5062e07c886d18c9045608a8c1301f231940cb82e9004233ac65688671956062c16087170e1e143c77685410d4a33045cd418b81f206e208ac11502e703e40394115991e03e463283df167a3f3c953891f0a360414087c86d1955041607c8c65004246bc1b58c3e81f3008464780f9182604145fc8115195a39440878caa822b323c08a810517f2188c61580f918260ba40db8bdd0bf22cf40a5c1ad2801045607c8c13191e04546558105021e2fe208ac2e9036e2f7407c8c13191e008415e81b51ca22fe46568b3d0c4617e4a0080d5117e4a9c0d1819f06c2051452340f985d222040a582b5022a0f14120827b03a24bf405282e9167a06dc5ee802119d632b41e08c8f0c46035413b88bf11861b94953890306c6068c1c0836110f603e417c8c3e82970afc647810517f2188c615811500420ba46758cad078a06dc5ee8b3d05a223349648277014a09fc122814b0a1e3bb419283d882971d346558c2b191e036c0cb872901da43f208ac0210e1e32ac647810517f200840878c1319d605ca087cb3d05d206dc5ee83bd09e603540548a3921ca295c6568383115a0a0c46e4105836a0ba207cc02119d632b443d87a3187d03de16a902881c31074169836d243503765e580a9165503461c687ce812f0cb419f8b30811f1324265910a810b01fc28940838e72288a011c3c5004501fe286802080e7041404740618182008202fd0430586413202dc20504b901660238739074d01560f080d3204d013e027822f00a7034c1649024809f1aa41978001045e034c0f0803d0cfe409c9eb9001009e1b3c3418801206101460e2869b00b21b4c47091b70f3e3422027c22f043240643b8902f00b2238498780378a7a1092000c001237200dc80980d300b600dc809800123720144029805522ca469c8da805f236608648dd87f9009d017e01b901300a6469c02a91b50d6e01448b28001237220243fe91c11106470a02dc0012372092401b901300fe008403091bb00be00048dc848700660bfc285808323821b2c02d88990a5a01ca03fc06123761a9c02f8037202600048dc89271eae11cc01982ff0106470444c86830f1e2434025833d0a5a14d44c6805b0f7e44f445385ff079e0c3c9b782e50aee08c436f835480e7243419e406180020372027c449238500de0398001006e11ec6fa4037a36a00dc00091b90d42469c10b818a806f000402791b5010a46e403f803722ca025c22a4037809e021483984a7006e01cc00091b900ca018449c930f079a0fb433d8535238244f40108041021e06341f0802880c3017c027808500e60e8c1d984cb0992018486991bf234e0a94149407f800201cc8da805f237201fc49e890d01a2459419e852d0a6a4d6489e40d1a36a01fc04bc941236e0004039804f090a23a410d91b3253e469a03fc05f009e02140398001237211541d1916509964f34869404f80e60f1c010829f009e01ce00091b900e60b248da4073a64e00048dc86a906da46ea02fc0011bea00048dc83090b221544039805f08f646d42aa85572386459435383370042180c0684073800246e42a88073000246e4184802100fe20048e0407f8aa200049b786290cd5017e02f8001237216442a883370042180c04b86a700fe4594068c0d1031501fe02f80012372008424e83090b22404c01983ed126a22742a8855700a246d403f8473010a03dc4f590d281a3268c1a585230a8d025e00091b90aa201ce8e193370aaa45948da80732805017e00091b90aa246ec3fc88051022470c8e091b30e4e08d202dc78f02f21efa000c25523760bac000847f202611c48da8055006619d435c8021112e127421c404f8a1a0382000c255237602143b3800120260bac02f85a5010a09548dd809721a603dc027805b236a19d4019917f20260bac12a91bb234e1a5403f88df082d025e0009013010a09548dd80d120e6045404b40d18002404c0428255237603e412f4097806614f4293408b836a03b2000c08b05d6017c2d2808504aa46ec23c80d1236a018c33a8693029619f420b9073132a264c01f8097261e1d3c10b8029234e0004368414b810a09543b391ba811709548dd82eb011611e48da86930cea017c2d280d100c602143b3867d082e41cc4ca803f012e4c3c1198029000226c432091be8117095411d405f85d6017c8da8479202600cc12a91bb010a022c4ca930f0a7a35f208ac6910d2a46fc32091a68117022c02f91b504aa46ec33a808505d60abc8e1857100de45148df8691082d022e175805f236a11e4155405f810a0954213815705fa0344031825523761a4c33a82eb01160a7c1bd8385132a264c987874f217e41cc04b8029000226c48df81f10c820a140f991a6800342fc83989271eae000402f80610326) (q (ReplayFast.packedGroup 6 0x6dc0228b1f1662280c5928cdf119a4b2413b80a5119e4c5c1a1858f11361f0c0ff8e51058a06d428780ff015a0ab4082819c808b0084011806b016a0d0c2fe81ff113618a4162850f036e043c07f85ab01d201643aa82ad0e0e01141ec8a9b12e903a603580b500460b1401081ff021e06d450180ed01fa39440db816301d2430a07fc0210bfa143c07f83430b1e226c3e189cd0e7a1ce450183f50c5239440da81b708060df44dd80590096093c0808ee107863612087c021036a20d416280398e1e095c01c40ef8042280c314883516760454387803906fa26ec02c8c9703ae314205ac02100d6394406780b501de296c3e3810f1676051c2c08c29119e242c09881d5187a2754628410f9096033a077c0cf004201ac728826f004502d6067806b0042020e728821080d7008c03580490106033c062809390be3232041c853009101ae01181b5009206dc041806b01de304406280b280d7008c0da8083009201ac087861b016613cc0db80c5139a2f6c5fb8725015229a2041c85f0091008e128812105ba024c1a384a508662074011835d047e020c176812105ba0efc40a827d05e6008417182cb0f460d9c948836502ee06c431888a1019a0b8475291970e7a05b40e687e7116a0cdc3ca88ff0c06178c0df82fa8127020c176827d05e60c441b28179060e04dc14f408382420b74011827d04a20b140418347094a11d404981ba81070d7411f829f01ae024c14f825100420b840dd80a90bf226b405a84e106b21b8c1be878301061292090c0211ca20942011c02100460b74304892b04a1008e1288023004209442528121068e0bb4411827d05e6008414f817901ae0c1c0d287a303920d9405685ad06122284235890124d5048638b8475037504565fb8c2901b23042087c1ff016503fe5878eda8167214c06740ab90be2fda035c85310be033c0628b3a809301ac63084d10042322c07f862b0156033c024840119d61ef43518719005e303c3e1872517b230ec59c80a906d60b6c64a810f0166313c0f68c2701ae2792087c4e114fe0d6207fcc8b17ea03fc055806b18c2134401080cf009233ac6078d01189e0da40d48c2707fe07bc9a181df0e86001c38c84ad13fa30ec55d8bd881ff2fd4645806b193a02ac067804901fe313c4db86210536325207fc02109a201ac0248ceb181e18a41fd83a70e3200bc3928bd91876261425481ed184d02ae507806b80d6043c64e84d1036e2f6409f8bf519162ce40778581181e233446780a92592242c13b85031952325410688dd0f6a1b8c61d89d50306313c0ea8c2680d713440da84d1036e2f6406780c5195217e440a889b0f8627343928021167218a40878c9d02da289c5fa80ef01fe187c60787d5062e29e461388bf11860cec9538d31265a2584645806b0cde32fc0cf83810292042433585a70b1e325428f80990f4202ac2af878d09261254090842e821f134408a84d1036e2f6441a813f021e2ce405c8bf50236303c0a9820e821f043c64a812709a206dc5ec85f3167204fc5fa80ef181e50040a9c8bf254e01ac72c413f836a1342093c4d1022b033c68081b501ff134459c80c5036e2f6407780ff181d043e27784d081ff02a41e940ef817218a440e80210bfa06e44e6889b0d5a03bc07f866b0b4a07fc08789cb0bc604543ca892c822b142c4e2410f804218a433585a50b4e163c285889b0f860f141fa82bf0822062c5ec811509520dbc61d40ff81de02e40dc89cd11361ab441a9389007103be05c81b9139a226c35683c5106a008415a80ef00721b8c4968003101503be0dc82b50dca02e444d8629004233ac285866b0b4a03bc03687ef069237fc052818b07a503be12083c5113620742c58345055102e60108ceb00ef033c429884b195101ae5fa8a1316710126654886318c100e601080cf007201244d581b88093156c3ea83fb19d620740ba8da707a2030425f850f0c8e0fcc50c8281024e33740248ab1027d00e601080b9007206e406080ed01fa12fc01080c107a2033c287864700d60fcc1bb827f0502088473b4039819e0fd41e2856106ea103c06789cd11361ab41e283f5017218a401085fd0072143c323839301da03f40aa83f301de177411189231e4a034c756403986c6033c44d87c3078a27341fa8629004217f432493a900ee09ec56383a501da03f401c87c10a8208bc05d87d303fe054c07f842b021d01de067889b004217f4314864927522aac4e683f5044a088c105854101da00e43e080ef00ee058205cc0cf004233ac40e83ff1406077c1208a5903721b9415a83c525fa09ec05283d302e6191c0c5812304ce36a42bf80b88317000c3b28f8682e74bf437293a10e8a2ddc0ef86290bfa192425883c501720d4c036824e82a72c845948955164d04060b981530ed22fbc5fb810117c5054e1f2814d02a505ce5e48c4918a20404616415396864ecc4668b3318122f4c7738c96822b313c5fa8c9d0fa23252087cc47029a2fb2082c0e91b1903fe86382d51ffd03e6037844502d102460bb83d70121033e07c8073020a04545fc8c8f021e054c07c8c65167a0ba40d98bdd019e00844368ceb1956304c28780a9135a03fc2da85b10be622ac64c8d31088213640568ca0821f03e4632810f022a2fe417481b317ba18ac0b9802082a72cf408a8bf905d206cc5ee862b0042) (ReplayFast.packedGroup 6 0x20540b783bf04fa0354431833100463404347817926260bb41a383070e4a0f9444f40e581ca129416e40e5832e00844eb8250814f000497840859d3e4e8a02ac02d00020ffc9788055107d00b600087f0801710040174005800a280c0cb81c10d1e008a004c86316e100162828197037600140078607032e1384042870f038203042e984c31372123c392834708b609f2002c29f05220d5c1ae8347053e138413e8623060a0fa411f83bf102a002c44a81a301ca261451b8307000a00b446682cf059a1cc439780a711da002444282590c9d02864ce819c80ef050c100830c801f028401c875309ca05e4411862d014226e49d3807500420b14391800f06fa01dc14f80ed086216bc1309128814301dc0e0408b93ba3a340b2816880ef032c01340558d4a1932028c0a1021500ce0d981b103ce0cc416e802710a2033a00dc12d0249006609f81488003050400086c90d96094400c821504360cd40a940198d021a0c36489a900ee0064364801a800300cc000821b00a20a7a027c38d1fe9000636482510c8e1b2c02a833500021a0c0278801100603da02ac0330d92194400086cb151227c4028c6c91672217c340868313521b2459c815110a600645df403380021a1434186c90d9619bc28c80330116014402a80d32042202480d40558c8e47ec401920a80a3145424e8519066a015432380f710060142045c6c90d96146434180330002194410d9327011603c4323920a81e3000436486cb0a3200cc10d86830ca24c9c04588030c8e47ea045c2c923f22024900405581a6163c02782c90a6640547479032809f0154028403383d61b243658519000200cc6bf804f01e2022c15c83f1086903c636586c9006614643408683135203c2027c6cb0d9200cc28c86810d0626a40f580010ca2013c54480f1057214640da89a9004a191c74140258266212c012404f8a321a0434189a90d0a1944116932701e23a7418e8647036e013c0be880f083104ee1cd8dc081ef40dc16a924281d700944318a8c80ab034c164904280a349ac16a9054809f483c164921280671b24365851903d6006400dc6810d0626a4432401980021a1436486cb139a3cdc15c8ff1046203440da81fa800308ac11781410d0a1a0c3658001003248ac02a8f8724463e240a988bd230a006c8a4939b02aa08ac11786cb003201540a092230d0a0004341922b02a622f48c2801b229219bc36486810432489c32884bf0f82062418f8e4d0ad248b409c80511d3e0dd46bf8415125206f200dc53700350066342822b000208bc34186cb01ee013c91a80eb27b6461c00c8a8b0036452a00cc22b01ee08bc34286cb01d64f5c36486830ca215a41288e4d082a003400c813b036e00ca07bc647028d03ae027805d81ee486a028d1ef0dce017491440338d0a08ac0008219045e1a0434186c90d9619bc075804f246a47c4918902900660b5490d8251135243dc205882502a249643228f8b00a21fb4919923712a215dc807415182a22ce20aac6530ca20154911902705aa486472685691e5215ba0a9d02705aa48620a8c86d1729052692f82d52095051e364825082831a0434186c90d9609444d48141065a0cfc42f8bac82831b24024413f85860cac820406f8f0a01bc0ab41278e2210843d88a070d1904862e08c1880bf017c93182d52099046e18983892099045693e832b20ad043e1898389209504269a2900f10910416082905306da415a082c38901a64a2a050c0a10bc5040608090410592414a080c0d305aa49a202fc32b00bd03fe1b8831a81f3050442140ef90ae3a4a075c05524460cac81440e98aba11141d040e582de057a06ed24d05a64902026c0dd1801009e12880a3102a18c440e817700420a7c0748179060e0eec02687a30a422644132849705da0b2c1b380eb03620b1423a840705c20d1c32a87070bf20f8c01384f506ba046c539919302a203943c3404d82f203a401080eb0c6206c416289b9009a0df403a40eb81ae028a074c0a30072035e431833081472cec0748c3d05ba008464680eb009206d41a18a0318c606cc61480cd075e0dac1ee80d70e4a101448f89211a624b2405185a10b4e042464f40eb81d60b72074cb3b01fe0b740808c970b4e03a460880ef007206cc5ed80a9193e008421e88a1019a012407c850f140632346148359015a035c90c9099222235d48be410185ba06cc5ed80ef0072318c0748c110a0622fc479843d019a01243928a03191a30a41ee8b5e81ff03bc01c82dd00420d0c43240ef81d2304416e81b317b60c0c6288b3b036a318c1b481d312424b24281820f192e046c27740e985ba03a402480eb836a10f2074c02101d222843ec87d3125a0c0c16e81b3080205dc3478343152a252c00885a10b4a15d426788a30646277409d82c10d92087414c40e987960b74318840102ee008401c8c9f18c610f445080cd00922cec0a087250e82143c387823d191a30a406b83dd051e23ec4a38a3b021102d601c806b97ce106c01086ab008b218c5fb40398042008c0db806b036a0b1472880b503fe280c07e804517da2f045fb8b210bf200e45ef80ff01d500e601081b5106a00e2022c06b0042008c05a81b5140603f44e6872503fe394416280ef0042008c03580b5140606dc0228b31163e2c9466f88cd259203a4387842281d30084011806b016a)))) (q (q (ReplayFast.packedGroup 6 0x195c08580eb0179022604481c101da01fc025848922fe08dc11d8cdd01fa02f4401880d226102f688487ff221902de05e80b7031e00cc8d8895d13b204640258489043e1a3416b87228233195429482df008e0462082c1c101da05cc40e93ef1ab2178c94a852b035a35043cc83190cae042c075910d0fda443a030c06100fe1e1c16281b900fe1e1c131827104da068c0a781790efe1cf439c8173039a20740bb88a108024d5408287970e461a3402540c1829e05e403f8787018211ac1148488818301fc3c380c1236200aa060c07f0efe1e1c0e080ed0376053c0bc81ff058a05cc01080fd016a06e44cc818f018241f40eb837702c603e441e81f7219e05340f141f78f9a078e620886318a1075e40e8345035906ee0cf802082a7028c0e481bb02a6218c5e541bb90c631020a9c1bb02a507264318c00837717e40b6881514f20f6c45f8c590132316a028c15500a1053e0df80208253078c094823a82871c3c010412f901a499a095c1470981048e0c581f6823b0e340e4405b80b60012074c8251675034e0b781ae80d305542f14029831202fc0b080d301ca08740148165037614840ba818b00d2125c24c84af096203a409c843f01ae031c04d40f3858e050a074c189043a03942b486b303ae06ec1ca81a523be062c0a793dd094603cc02440698bc6206c20580d7072a04e42b4402983761ebc290818902ea04bc298812b031605840b280690462039419a802901a6178c41081e50816059c14b843f01d20ca40eb40d3823a0e240698fd6823b3b3c1b68eca8053125c24c804b087e00a2036c0ed00da0dd42c4406d80da0fc412b82b504820474352800103ca048c2bf8e1501ae44ac372822506e639cc1c58da9037a4ba212bc3c501da0ad41208279044a1b92126c18b02f2057a123c07106b2091a0f4cb3b02a7218c595411581ae01ca087c24d04ad004e0098cf6820b05cc07c40dd820a037207bc0f702a50416161831324890406391805e81ef0b0c19590248197215c067407d83721404038401980fa006403e80f1020102c659581a51675026e010816510c9015602a80ce810f00e4432407d80fa0414078807d021e045203ec021010e01f4354831f108e39340c582610196057c058809a81970cac216409ba096034c851408781e203dc04381551c9a062c07882650ad6178c354805d0f82211c006831f066a09ac94c81e9037a0b1406b80cb0fde026a0f4c8470d5203c4726808702aa062c132856b0bc609ac13387c103d2077c03941e9908e01f435480f11c9a021c0aa818b04ca15ac2f1826b04ce0c7c0f480eb0ae601ca0f4d00b065644720c8c04b03120b043c181e90e461e6c1cb839f03220a9c06541e9858229bc0ed8a6503d21d42135c05d27de3fdc1608782816305440a389da80fb01f40a3802080fb008413588471c9a062c2a886a9063e4f6c19a8165036212fc94c81330f820a24058807d04ce09ba03ec32b240a46848ac833300f909be13788870ee640b2137c00d002e01c416280d701961fbc061426b8d520172133c00d002e46c467580c284cb3b541958fd084c3059402e424d86260b0c8aa4247848e093471a40ef90c603ba12fc1331c990976352805c829f196c3288d73029e0ca212cc149264109161228313058649ba12bc25722ad00260048b668237046c82d4245a5020b4c931423d848a08f20a1c143245e034c815425785a6454a119c363046508860c5817500d107860f08220836b051c0af818b037e06d43858255807201ca096c17302590946128915a848b0b4c1649256847b49141b692428137030c064809b042d078611e81e104890946164836d22a909260c5815e848b0b2492e423d86da088211dc1e3000208da0bdc14702f64b52118c18b00ba029c13942238d0e25b210ec52104390886110925b05a649d2110c2c30626499a002d335000905fe0bf800480b30164002421d90fa0012071c0e3000908663e28004842f27140024215a2ea0012023c047000908463358004841f150400241ff83fe0012106c5170009082e2048004840b0fcc00241f38e3200120efc1df000907c612b800483df104c00241eb8f7600120f3c7630009075e3f1800483a7282c00241cd937600120e4c7bd0009071643480048383280c00241bf868600120dec89b000906ee20a8004836f229c00241b59cf200120d9c20d000906c62a28004835b156c00241a591ba00120d1c9630009040e0818004833f492c00240c5818a00120c9c9cd000906363b480048317189c00241898b4200120c1c5a7000905e62d2800482eb17ec00241738c5200120b7c62b0009059e0da800482cb143c00241618a1600120afc64900090556321800482a3180400241498bfe00120a3c5fd0009050e1b683892051050600280210ea6219442987110dfe011c067413f876e3172099c441000904b61ff802c824b0494827831320b904961c4832b2505042e391816316fe36348cc40f7897e0082078c64700090396245816681af06dc002405d80021b3a029c05300b9032e1f38782800b001414f4027893614fa011c7b70515003e3c284ab02ad00161288753000a0d9427280cb004e1292002c02104a20394007800504ea0b7406b8197004203c41ae825101ca2a54162802303760fd40608ded099d03c6072802104a2003c002827505ba) (q (ReplayFast.packedGroup 6 0x1c2c4fd8fe91802195c6178bcb0be612fc052802f18320fac11f8170805f0e3c15d857d03f24f34068402b81660122000c001009202cc01c8037000200ac1b4886d189d00ae01b8657005600bc1ff89790016000420d8c5d18b6306462080af0e3d00de01b803907f600ac0f981b8806f000401b800b010d00de0bb803902e60e9c0d687db07f62074000880f101a00ac08181f3007600dc1b58021009201345e58141030e070c62d80c703da1b6c16381d30a7e017491740378072000461d886d185d00ae0438001807200f4401880f005600dc3fb8001015200240568c5d1882019c5f3813f029a0282033cea51e5600240568089019a2cac39681eb05160d649314001801207ac01281730002016201ec02b04aa00de01e81a50366031401b936f01b100f60108089235e1c2c3708657007a002408881b6807b1e3c044901126de1dfa015c08906c600f40a48039004246bc38586e113f63fa432b802b071e0e34067835b102e215c1008bcb18ba30bc30e825318b64a64063403d807200f40108073037e00242d5403d807200843fb880d00e605cc004883f035a06fc39c80ad0cae082c54280bb24e1006e01c8025045a04ec01d80a7003500de36a8082804b037401280e5007200ec114823d01fe087c18480e5045208f48d6880d01ca4e8c033841f24ce468c904867f007a260c470930f1172076417181590a5a00da07fc0390076009407280dd01fe094408e926705620a8c089841f02d623543a782132412260c0fa81192345047601c83090075046619088e48227087c07240ff90220094169812e804b03c401240e190e2012206ec02501e20382012c0250041011e07f810a804b07840ab8025009200e42d58175010e214c0938979019e03740a08046804b00940898033022f05f408ac2c1041d044e04480ad004a1f2c0318115007206e408981c101f9045688a83132221044e4fd8254804b00e404481e10b5602b425f870b022600cc69081fb022a05fc01241158112037632b837701b90096044824700e2444401282bb2431044e04484bf0e0e1c2c10c8497007206e403981c11446022a085d0990626426a07fc2d3214102b601080ff015a014207cc16101f102c6201885f10a602c459d80cf0e22072a082cb7f01aa068207fc03b1ca2296a023d299008d03e60a3824c801f003c3c340d98112071a060d00f0f820922036d0ed00da35d205ec16703f502e60e3830b021d02de3548173001210049ed831f035d02d60ab81c1001201444ee835902d203ac04fd11b05a64442041c687051501a6053825d03dd014604180cf016a027c04e808900d2064c0de80c50b5601d43e083b5000202dc3918051048902de04f83b5186902d604f8089026600e204fcc590042022404f8b3110c632344fd8275034646bc5e88c85180e0b6c61a409f819e020e04181670169020e04f8021010606e205ac85718b1027e01089fb106a045204ec089013306d40104095812a0cac16a9110812b4014161900281230e641c8408982ca008203fc189044101de29082310051018601c80b90e061c5420340518f4e1e8c73d402b82920474990401f93f601ca004c01f00d201fc015806100a20ddc004817300b201be383802080c31bdc1264051801201443b781ef02e60e9c160802b003e01a40e68f2b037201840e0809880c3235ca02809480a31b3400f800900a2050c1864051838205cc03f805102f2340410682f080a31b3403f8785038245fc028916709110146366801f001206b417a87d500ee0082025c4cd2205010626484d5220900ae00480cd0ed60a8420088a1006605dc00f806902e6073440e807f0082112408b835100560df4382870907ae0144242402b82e607344508041022e0704103801f00d236cc00480cd0ed61ce4150807f00b2115c3398a3100561c3c1864041801203343b5873d0e720a8420088a1003e01a40b981c1103a01fc0d780410096115c3ca8a3100de05546e1809e808303343b582a1080222840198177038205cc40e87050e120f5c04e83ab01220d041a7830c803f00240b981cd00fe053c0bc80b5019a2284150824b08d61dac111806100b20df4344815701fe033439c803300820c04089801f0055018605b8173039a002405a824b114203343b5873d029e05e4150803302ee01a40e0881d12963a943f380890f2a051c2f181ff091e054c38f823303a2065c05180610e5902de0b98009016a2284066873d0e72053c0bc840102ee1c3c1e581cf01f21e54121802a816b053c0bc8069001205cc0e681c100421c1c387870b00b202660ff80b509224a9c48f809907ee02a643189ae81330c9c04c851b07ed02660e48c10803b218c00e408982e60164580828722e61f9c0f74069804200e40bc81be80131b34004406180d201845ff8369180101a60c683691791018640a816d015217e453c88bf118a02644778c5b05ee3082015c17702e6207424d8068801300840cf814f02f201fc3c3877f02e6073440e8061001200ac6ba80c9114211ac8be89a102d2030c08b817a801301fc3c382c5038201843bf87370182053c0bc873d0e721c940b981cd02a246c401980ed273e063c08280b7011219540238163017a0b6441d8315041200240cd8b2903fe02d460b80d917fd002600e80eb10c62c8c00489a5130a2e3205ec0ed0e46) (ReplayFast.packedGroup 6 0x9c04e8155003a06e4a268007000616ac01b800d000a069c011802b03022acc3eb402b803e02840e1806705de3502011c01f0e161b8429c80a0800b1b0c00186c9003a06e404e85ab006e003402d8027000e022417383770cae00143b5825901420e34331852501a60514010803101ea008a013c01f013a00740dc8003004e1b0c45e80b7063e06bc1c6802b001a3fa4010402b804e022412f4027803e027400e81b9000e012c357830b088e05a40d783fd0151005e031806501a5001e1628007003a06e2006c0ef0081001e00f82c5000e513404e85ab001a00bc96b820b111a4d1401e865b002e00ac1c6839d006a1c2c0138214806b0b14039402f801a001c012400d803e001c162809d0b560554a2680890d921b0c3bc92d303ca008454d85e3092e27f40394007803e00cc16282c10112001c0648d7502fa051c0d8800d108e477c041802b032a02fc05a400d811200fc0ab4007811204cc0038033058a000c04e808300f602743e08051000602241ac8021097e00bc3bc800d21421fcc852402381122e3c43180351765003615d800d001f1c2c37091af005650143a8400d858a0b040fe80ef07f1001e01982c50582000c0448021004612fc0c487790e160a8403881fd01de0fe40034003801e000c0068089045a00fe115800101bd000e02e800d001e1b0c364801d0a5a022404e81550042000c2ec849700a202ec03a84bf00ce00fc01881b91ca2101c0368751012a04c408281008063007c01b8751006205742df403f8042022403a84bf001e1b0c02e809d02aa000c24c801d045e089c0be803f239a3a7402789df037101d604e8021001e1b0c02e81550006125c364876b15221c2c039800f0ed6003403a822f017a00040024075801a022407b4003803e022410b86e30005017629680890b560262006c52d011200342d58202801b0084007801d0112211c00684bf00ba35d400f81a30d860c7c19a81470d9202240d880c10321003600e800f108e003400b86c3063e4c9c36480890ef20e1c37d870b0e1e2a440618a9d0332033a017c089092e1bec095400f804200740078089022e12fc385802f264e349c35781ef01b201ca017c089003a003c08b84bf0e0e1c2c10c86d700a214b40428025021e00bc06c8167080e07ec03a811f0e460d641228105013d01d6162837502620f0c2088cc708d900be0dc803700e5003e00e852d011200bc063805101720d6401083390b56032c02c8075011e1c2c03e8407001e04c4391813d023e2dfc05790bd023602048af400f8112331c00740cb8a5a02e42d5802f018e007404482c505761dbc0dc80cb0106055a065ccc7048e0d7c05040c7805e007406c802b0372033405fc0210e16091a05cc089017d00be00f801d0a5a022405f815702aa16ac2b580b50bc20cd401791df061650540068f29022a35d425f876f0e161c1c54e8239046a01f41ba8e6e805f007c0448157017e14b42d58571024a20fc3f9802f24fd02d60ab80bf016a3f347e5856e816b02d42b783891d8d02d61c48ec8815f022405c40a98112245a023c853008d02860a4815a800b0224002409181120a52047c08901f5021e0e0812c810705e42b9407581120d32033c0890f0501760a3929880b302243c3404b81121e12023c051191501160288cec8087007c0048d0100b21b241fd81090049007606b802113f601cc06b81c10042011c4fd803301fa03b4028801d1a02012c15b805d06b2010c0528067008a2f9a033c623064e28da02ec0d700662c84595871f164606a45924043804202240a880d7008e27ec01981c101fa03b4028801d1a02012c25e849706b2000401089fb011244140218185224202ec3ff911a80970224391865706ee4434882835916fd011e0448133003b014401089fb01ae00741ac81e8803b00844fd80d700e602b406b8033011207040f580ed222203ac00e4023811206d200ec05101ae00cc0448071038203b4888801d0045010671e884b1c75007e0c58039008205bc0b98021003e06e2021d061038a1c8a020c17301c100f646c873b01a500be41b80ce805702243bf4023969a036c1d6401181f20082001c0030085001e08582c3008d00160288005248201049284005811e012c9234001802200ac000818b000a0624003802f00d1001e000800500561fdc4078189101a4a3c401928d02ea3f5c12d85211a02062c2a4800701ae064c0b386db004604e41948123005f084401040078a4205d4680818b0cae1edc09a8457037250540664005802200040158d010fee2034024802110be03e4034802f0cae2194003800519d612b4163923a805f34041b180c501ae064c1fa8c511676325c0518bdb0e4a0d9c5fb85f3187a04c41e18c2908220de415f8c10802300840158001031606c40288d01005e195c07380890266070400488030fee20341b1871f06b200f401988a1129610042b98011006e15d40948683016900f607580ed2236448c4c69120806f0dfc450402f81120b140c9807501f60082015c0cf000200ac0448133109600bc06b803706c60b140488167004239446288b3b17ee325c5ed83670c4a17cc61e81311852052c60881db071500de1b18167058a0fbc20883c507922cec5fb8c9717b6304431281d50be6052c614402f9096205c000802b011204cc065836318c6008462d81a3235e))) (q (ReplayFast.packedGroup 5 0x3e0a38014801300640168021012e09a40078005002e4894004801b19d610f2004c009019a16ac14e803e8027006421e802c800b001400c806a801f0014016800f006a007400b8d7317da03b4009401d8032021c01e401982ce005c002802d018a02aa00bc0b30059004e0118be0800f03e46808269006242e2002c043005a214c00280cf0e4a064a002c041005a00640108039000e0074311885310be033c0628d0118a20f940128005119a234460892c9263e00a401b83c5057e137413f827b0b6a02940ed8aac800f010c06b802d0086214c0038193019d001e010885f10a6010c020804519fe005c0d281b307920a140138057026223c46649405199e00bc01580070025011642f8043018a2f6a021c02d149610f40108ceb07aa214c4368041019e30040f38120808300b4020804301ae21b462c4043808a21b4429885f19a233c406b80c519dd01060168093149a031402380ce8057060c015403f85662282002ca810009000e0018078807b000c07040378006018200fc003003e015201ac00304b900c60018068805f04dc002402d80060122015c01f042100a60018204804f000c4a640259b260012011d18b0009007606a80048037000c163401989e6001200bc0030e99005600f815e800b0014010400d801a01fc00a400d802e0034008c003003e00440724017800601a40144015803e000c9c08025005a000c200801a802304241ff80f2801b393400781df00060032007c003014d00361638052800b000c002886d167100260018183031211ac0348024800f000c0c4807f00ed00160028b2b019e00e4001801f167206f43e980b0800b0ee4001c021000e000c0f880050e1600e4001800900e5001e0018009058a0aec0108073003e000c0e686cd00121b848d78877001d00160088003800a001c010808f002a04340448133001a000c067884b192d005601c8004801b0ec4002c005000e01642848005004e00740dc8003002a00940448133006e003200ac007000a01bc02c4005803e009c04e81550b1e00740dc944d01121b243618005026602b401d8015002e008c028861b00e6228406681690e721f0c145824f0e4a1dac0a2848f003206744b4931f09ae0d64074805e8047001404e944d000e008a00bc005013a51340038017004700ac0104017803e02240028133003a06e403993a70086022a00ac089000a04cc05686c3004e027400e81b9289a001c0d580210056008c10d822f002e1f2c04693a30122077478082470f5e005432b92408057038c385806680471b240138089003a06e403988a1019a1ce4145876b0032028c412805e800b007c36186c903ca) (q (ReplayFast.packedGroup 2 0x44000886d027a25cc00340038032000a009c0050032004c007800902c200cc675802d02fa09a4429886d003e01348534013803200240b08309065e00ec03f802d10da316a007c0190136002600280190012003c0bc803b030600b400b80150026002c4368bcb18b6041c617401580660012004c0090042) (ReplayFast.packedGroup 1 0x42002407880050032004c007800902c200b400180cf19d60a340058031001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38639 : (runProg 6 (evenMask 217) (s38639,get4 s38639 0) p38639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h34 h60 h64 h72 h76 h80 h84 h98 h103
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s38639 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 (R u60 Z3064 60) 64),(R Z6736 u24 24),(R u1 Z3 1)⟩,⟨(R u84 Z971 84),(R (R Z4050 u12 12) u76 76),Z7602,(R u84 Z971 84)⟩,⟨(R u93 Z1595 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2359 109),Z5646,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3325,(R Z6971 u24 24),(R Z164 u20 20)⟩,⟨Z1146,Z4334,Z7805,Z1146⟩,⟨Z1863,(R (R Z5027 u12 12) u76 76),Z1863,Z1863⟩,⟨(R u113 Z2549 113),(R Z5827 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3564,(R Z7116 u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1341,Z4656,Z1341,Z1341⟩,⟨Z2051,Z5211,Z2051,Z2051⟩,⟨Z2769,Z6074,Z2769,Z2769⟩⟩,⟨⟨(R Z693 u16 16),Z3761,(R Z7332 u24 24),(R Z693 u16 16)⟩,⟨(R u29 Z1473 29),(R Z4838 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2235,Z5457,Z2235,Z2235⟩,⟨(R Z2888 u128 128),(R Z6452 u24 24),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u109 (R u93 Z3151 93) 109),Z6815,(R u65 Z29 65)⟩,⟨(R u84 Z1028 84),(R (R Z4101 u12 12) u76 76),(R Z7658 u24 24),(R u84 Z1028 84)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R (R Z4972 u12 12) u76 76),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u45 Z2396 45),Z5716,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3373,Z7010,(R u65 Z239 65)⟩,⟨Z1187,Z4406,Z1187,Z1187⟩,⟨(R u34 Z1931 34),(R (R Z5046 u12 12) u76 76),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u49 Z2591 49),Z5868,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z477,Z3615,Z7149,Z477⟩,⟨Z1360,(R (R (R Z4734 u12 12) u72 72) u76 76),Z1360,Z1360⟩,⟨(R u109 Z2110 109),Z5253,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2785,Z6138,Z2785,Z2785⟩⟩,⟨⟨(R Z747 u16 16),Z3825,Z7372,(R Z747 u16 16)⟩,⟨(R u93 Z1494 93),(R Z4869 u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2269,Z5494,Z2269,Z2269⟩,⟨(R u60 Z2958 60),Z6500,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3259 u128 128),Z6851,(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),Z4146,Z7697,(R u93 Z1070 93)⟩,⟨(R Z1812 u103 103),(R (R Z4991 u12 12) u76 76),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2472,Z5743,Z2472,Z2472⟩⟩,⟨⟨Z293,Z3452,Z7055,Z293⟩,⟨(R u84 Z1240 84),(R Z4522 u103 103),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1974,Z5110,Z1974,Z1974⟩,⟨Z2660,Z5988,Z2660,Z2660⟩⟩,⟨⟨Z510,Z3651,Z7207,Z510⟩,⟨Z1390,(R Z4757 u72 72),Z1390,Z1390⟩,⟨Z2175,Z5284,Z2175,Z2175⟩,⟨Z2822,(R Z6248 u24 24),Z2822,Z2822⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z3879,(R Z7509 u24 24),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1510 29),(R (R Z4904 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2306 45),Z5532,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2998 u124 124),Z6588,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u64 (R u60 Z3276 60) 64),Z6876,(R u1 Z104 1)⟩,⟨(R Z1121 u24 24),Z4198,Z7772,(R Z1121 u24 24)⟩,⟨(R u34 Z1830 34),(R (R Z5008 u12 12) u76 76),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2514 113),Z5785,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z326,Z3500,(R Z7095 u24 24),Z326⟩,⟨Z1304,Z4584,Z1304,Z1304⟩,⟨Z2030,Z5159,Z2030,Z2030⟩,⟨Z2731,Z6034,Z2731,Z2731⟩⟩,⟨⟨(R Z560 u76 76),Z3710,Z7285,(R Z560 u76 76)⟩,⟨Z1412,(R Z4806 u72 72),Z1412,Z1412⟩,⟨Z2211,Z5309,Z2211,Z2211⟩,⟨(R u64 Z2851 64),Z6382,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u84 Z923 84),(R Z4008 u72 72),Z7544,(R u84 Z923 84)⟩,⟨(R u29 Z1557 29),(R (R Z4923 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2326 109),Z5567,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3046 u124 124),Z6660,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u60 Z3068 60),Z6742,(R u1 Z10 1)⟩,⟨(R u84 Z1016 84),(R (R Z4066 u12 12) u76 76),Z7612,(R u84 Z1016 84)⟩,⟨(R u80 Z1640 80),(R (R Z4959 u12 12) u76 76),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2363 109),Z5675,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3331,(R Z6976 u24 24),(R u84 Z177 84)⟩,⟨Z1167,Z4356,Z7813,Z1167⟩,⟨(R Z1867 u98 98),(R (R (R Z5031 u12 12) u76 76) u103 103),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u113 Z2555 113),(R Z5837 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3574,Z7122,(R u1 Z414 1)⟩,⟨Z1346,Z4694,Z1346,Z1346⟩,⟨Z2056,Z5221,Z2056,Z2056⟩,⟨Z2773,Z6084,Z2773,Z2773⟩⟩,⟨⟨(R u80 Z708 80),Z3765,(R Z7337 u24 24),(R u80 Z708 80)⟩,⟨(R u29 Z1477 29),(R Z4848 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2239,Z5466,Z2239,Z2239⟩,⟨Z2893,(R Z6464 u24 24),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3202,(R Z6822 u24 24),(R u65 Z34 65)⟩,⟨(R u84 Z1032 84),(R (R Z4106 u12 12) u76 76),(R Z7663 u24 24),(R u84 Z1032 84)⟩,⟨Z1770,(R (R Z4977 u12 12) u76 76),Z1770,Z1770⟩,⟨(R u109 Z2411 109),Z5720,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z261,Z3390,Z7022,Z261⟩,⟨Z1196,Z4442,Z1196,Z1196⟩,⟨Z1940,(R (R Z5052 u12 12) u76 76),Z1940,Z1940⟩,⟨(R u113 Z2604 113),Z5947,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3620,Z7155,(R Z483 u12 12)⟩,⟨Z1367,(R (R (R Z4739 u12 12) u72 72) u76 76),Z1367,Z1367⟩,⟨(R u109 Z2128 109),(R Z5260 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2795,Z6150,Z2795,Z2795⟩⟩,⟨⟨(R u80 Z756 80),Z3835,Z7490,(R u80 Z756 80)⟩,⟨(R u93 Z1498 93),(R (R Z4876 u72 72) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5502,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2965,Z6516,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3263,Z6857,(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),Z4156,Z7703,(R u93 Z1083 93)⟩,⟨(R Z1817 u103 103),(R (R Z4995 u12 12) u76 76),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2482 u128 128),Z5749,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z297 u72 72),Z3458,Z7060,(R Z297 u72 72)⟩,⟨Z1254,Z4534,Z1254,Z1254⟩,⟨Z1983,Z5126,Z1983,Z1983⟩,⟨(R u84 Z2667 84),Z6000,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z525,Z3679,(R Z7230 u24 24),Z525⟩,⟨Z1395,(R Z4764 u72 72),Z1395,Z1395⟩,⟨(R Z2184 u98 98),(R Z5290 u103 103),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2835,Z6270,Z2835,Z2835⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3884,Z7515,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1530 93),(R (R Z4909 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2314 109),Z5537,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3006 60),Z6596,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u64 Z3280 64),Z6906,(R u65 Z118 65)⟩,⟨Z1128,Z4220,Z7777,Z1128⟩,⟨(R u34 Z1834 34),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2518 113),(R Z5792 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3506,Z7100,(R (R Z348 u72 72) u103 103)⟩,⟨Z1315,Z4602,Z1315,Z1315⟩,⟨Z2034,Z5164,Z2034,Z2034⟩,⟨Z2749,Z6048,Z2749,Z2749⟩⟩,⟨⟨Z564,Z3721,Z7311,Z564⟩,⟨(R u60 Z1420 60),(R Z4816 u72 72),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2215,Z5424,Z2215,Z2215⟩,⟨(R Z2863 u24 24),Z6414,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z934,(R Z4014 u72 72),Z7559,Z934⟩,⟨(R u29 Z1567 29),(R (R Z4927 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2331 45),Z5580,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3050 u124 124),Z6674,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u60 Z3072 60),Z6770,(R u65 Z21 65)⟩,⟨(R u84 Z1020 84),(R (R Z4078 u12 12) u76 76),(R Z7635 u24 24),(R u84 Z1020 84)⟩,⟨(R Z1654 u128 128),(R (R Z4964 u12 12) u76 76),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2382,Z5694,Z2382,Z2382⟩⟩,⟨⟨(R u1 Z206 1),Z3339,Z6983,(R u1 Z206 1)⟩,⟨Z1174,Z4378,Z7825,Z1174⟩,⟨(R u45 Z1873 45),(R (R Z5036 u12 12) u76 76),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2576 49),Z5846,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3589,Z7137,(R u65 Z440 65)⟩,⟨Z1352,Z4706,Z1352,Z1352⟩,⟨Z2073,Z5230,Z2073,Z2073⟩,⟨Z2777,Z6094,Z2777,Z2777⟩⟩,⟨⟨(R u80 Z712 80),Z3787,Z7344,(R u80 Z712 80)⟩,⟨(R u93 Z1486 93),(R Z4854 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2245 60),Z5475,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u113 Z2927 113),(R Z6472 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3208 u128 128),(R Z6826 u24 24),(R u1 Z38 1)⟩,⟨(R u84 Z1036 84),(R (R Z4118 u12 12) u76 76),(R Z7668 u24 24),(R u84 Z1036 84)⟩,⟨Z1783,(R (R Z4981 u12 12) u76 76),Z1783,Z1783⟩,⟨(R u109 Z2424 109),(R Z5727 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z269,Z3397,Z7040,Z269⟩,⟨Z1200,Z4466,Z1200,Z1200⟩,⟨Z1954,Z5064,Z1954,Z1954⟩,⟨(R u113 Z2614 113),Z5966,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z502,Z3637,Z7160,Z502⟩,⟨Z1374,(R (R (R (R Z4743 u12 12) u72 72) u76 76) u103 103),Z1374,Z1374⟩,⟨(R u34 Z2145 34),Z5272,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2806,(R Z6188 u24 24),Z2806,Z2806⟩⟩,⟨⟨(R u80 Z806 80),Z3861,Z7495,(R u80 Z806 80)⟩,⟨(R u29 Z1502 29),(R Z4885 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2297 45),Z5511,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2989,Z6570,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u64 Z3268 64),Z6863,(R u1 Z90 1)⟩,⟨Z1102,Z4170,Z7708,Z1102⟩,⟨(R u34 Z1821 34),(R (R Z5000 u12 12) u76 76),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2506 113),(R Z5764 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z303,Z3464,Z7082,Z303⟩,⟨(R u29 Z1266 29),Z4548,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1994,(R Z5140 u103 103),Z1994,Z1994⟩,⟨Z2681,Z6008,Z2681,Z2681⟩⟩,⟨⟨(R Z536 u12 12),Z3684,Z7245,(R Z536 u12 12)⟩,⟨Z1402,(R Z4780 u72 72),Z1402,Z1402⟩,⟨Z2189,Z5298,Z2189,Z2189⟩,⟨(R Z2839 u103 103),Z6280,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z883,(R (R (R Z3974 u12 12) u72 72) u76 76),Z7520,Z883⟩,⟨(R u93 Z1534 93),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2318 109),Z5544,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3018,Z6612,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 Z3284 64),Z6946,(R u65 Z128 65)⟩,⟨Z1135,Z4246,Z7785,Z1135⟩,⟨Z1849,(R (R Z5017 u12 12) u76 76),Z1849,Z1849⟩,⟨(R u49 Z2523 49),Z5806,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3533,(R Z7107 u24 24),(R Z352 u103 103)⟩,⟨Z1323,Z4616,Z1323,Z1323⟩,⟨Z2039,(R Z5171 u103 103),Z2039,Z2039⟩,⟨Z2754,(R Z6055 u24 24),Z2754,Z2754⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3733,(R Z7320 u24 24),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1441 84),(R Z4824 u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2223,Z5434,Z2223,Z2223⟩,⟨Z2872,Z6424,Z2872,Z2872⟩⟩,⟨⟨(R Z957 u20 20),(R Z4024 u72 72),(R Z7571 u24 24),(R Z957 u20 20)⟩,⟨(R u93 Z1581 93),(R (R Z4931 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2335 45),Z5606,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u60 Z3056 60),Z6682,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 (R u29 Z3124 29) 45),(R Z6806 u24 24),(R u65 Z25 65)⟩,⟨(R u84 Z1024 84),(R (R Z4088 u12 12) u76 76),(R Z7652 u24 24),(R u84 Z1024 84)⟩,⟨(R u34 Z1723 34),(R (R Z4968 u12 12) u76 76),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u45 Z2386 45),Z5701,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3355,Z7001,(R u65 Z226 65)⟩,⟨Z1181,(R Z4392 u103 103),Z1181,Z1181⟩,⟨(R u109 Z1906 109),(R (R Z5041 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2587 49),Z5856,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z455,Z3595,Z7145,Z455⟩,⟨Z1356,Z4720,Z1356,Z1356⟩,⟨(R (R Z2081 u72 72) u103 103),Z5236,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2781,(R Z6122 u24 24),Z2781,Z2781⟩⟩,⟨⟨Z741,Z3800,Z7350,Z741⟩,⟨(R u93 Z1490 93),(R Z4859 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2254 60),(R Z5483 u103 103),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u113 Z2939 113),(R Z6482 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3237,Z6837,(R u1 Z43 1)⟩,⟨(R u84 Z1040 84),Z4130,(R Z7675 u24 24),(R u84 Z1040 84)⟩,⟨(R Z1789 u33 33),(R (R Z4986 u12 12) u76 76),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R Z2457 u16 16),Z5734,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z283,Z3417,Z7046,Z283⟩,⟨(R u84 Z1232 84),Z4512,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1970,(R Z5094 u103 103),Z1970,Z1970⟩,⟨Z2626,Z5980,Z2626,Z2626⟩⟩,⟨⟨(R Z506 u76 76),Z3644,Z7175,(R Z506 u76 76)⟩,⟨Z1383,(R (R (R Z4747 u12 12) u72 72) u76 76),Z1383,Z1383⟩,⟨Z2159,(R Z5277 u103 103),Z2159,Z2159⟩,⟨Z2815,Z6228,Z2815,Z2815⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z3874,(R Z7505 u24 24),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1506 29),(R Z4897 u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2301 45),Z5526,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2993 u124 124),Z6578,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 Z3272 64),Z6870,(R u1 Z100 1)⟩,⟨(R Z1117 u24 24),Z4182,Z7725,(R Z1117 u24 24)⟩,⟨Z1825,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1825,Z1825⟩,⟨(R u113 Z2510 113),Z5779,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z316,Z3493,Z7087,Z316⟩,⟨(R u93 Z1287 93),(R Z4560 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1999,Z5148,Z1999,Z1999⟩,⟨(R u113 Z2714 113),Z6018,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z555,Z3690,Z7267,Z555⟩,⟨Z1407,(R Z4801 u72 72),Z1407,Z1407⟩,⟨Z2199,Z5303,Z2199,Z2199⟩,⟨Z2843,(R Z6356 u24 24),Z2843,Z2843⟩⟩,⟨⟨(R Z907 u20 20),(R Z3990 u72 72),Z7540,(R Z907 u20 20)⟩,⟨Z1553,(R (R Z4917 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 Z2322 109),(R Z5561 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3042,Z6632,Z3042,Z3042⟩⟩⟩,⟨⟨⟨Z141,Z3319,Z6951,Z141⟩,⟨Z1142,Z4314,Z7799,Z1142⟩,⟨Z1853,(R (R Z5022 u12 12) u76 76),Z1853,Z1853⟩,⟨(R u49 (R u34 Z2528 34) 49),Z5812,(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨Z366,Z3540,(R Z7112 u24 24),Z366⟩,⟨Z1329,(R Z4636 u103 103),Z1329,Z1329⟩,⟨Z2045,Z5183,Z2045,Z2045⟩,⟨Z2762,Z6060,Z2762,Z2762⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3741,Z7325,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),(R Z4829 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2230,Z5445,Z2230,Z2230⟩,⟨Z2879,Z6436,Z2879,Z2879⟩⟩,⟨⟨(R u84 Z967 84),(R Z4042 u72 72),Z7579,(R u84 Z967 84)⟩,⟨(R u93 Z1591 93),(R (R Z4936 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2339 45),Z5633,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u60 Z3060 60),Z6704,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 (R u60 Z3065 60) 64),Z6739,(R u1 Z5 1)⟩,⟨(R u84 Z972 84),(R (R Z4052 u12 12) u76 76),Z7603,(R u84 Z972 84)⟩,⟨Z1606,(R (R Z4956 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u109 Z2360 109),Z5666,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3326,(R Z6973 u24 24),(R (R Z165 u12 12) u20 20)⟩,⟨Z1147,Z4336,Z7806,Z1147⟩,⟨Z1864,(R (R Z5028 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u113 Z2550 113),(R Z5828 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3566,Z7119,(R (R Z379 u16 16) u24 24)⟩,⟨Z1343,Z4660,Z1343,Z1343⟩,⟨Z2053,Z5213,Z2053,Z2053⟩,⟨Z2770,Z6078,Z2770,Z2770⟩⟩,⟨⟨(R Z694 u16 16),Z3762,(R Z7334 u24 24),(R Z694 u16 16)⟩,⟨(R u29 Z1474 29),(R Z4840 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2236,Z5458,Z2236,Z2236⟩,⟨(R Z2890 u128 128),(R Z6458 u24 24),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3158,(R Z6818 u24 24),(R u65 Z30 65)⟩,⟨(R u84 Z1029 84),(R (R Z4102 u12 12) u76 76),(R Z7660 u24 24),(R u84 Z1029 84)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R Z4973 u12 12) u76 76),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u45 Z2397 45),(R Z5717 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z244,Z3375,Z7011,Z244⟩,⟨Z1190,Z4414,Z1190,Z1190⟩,⟨(R u34 Z1935 34),(R (R Z5047 u12 12) u76 76),(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨Z2600,Z5871,Z2600,Z2600⟩⟩,⟨⟨Z478,Z3616,Z7150,Z478⟩,⟨Z1362,(R (R (R Z4736 u12 12) u72 72) u76 76),Z1362,Z1362⟩,⟨(R u109 Z2115 109),Z5256,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2786,Z6140,Z2786,Z2786⟩⟩,⟨⟨(R Z748 u16 16),Z3826,Z7377,(R Z748 u16 16)⟩,⟨(R u93 Z1495 93),(R Z4872 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2270,Z5498,Z2270,Z2270⟩,⟨(R u60 Z2959 60),Z6504,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3260 u128 128),Z6853,(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z4148,Z7698,(R u93 Z1076 93)⟩,⟨(R Z1813 u103 103),(R (R Z4992 u12 12) u76 76),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u80 Z2474 80),Z5745,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R Z294 u72 72),Z3454,(R Z7056 u24 24),(R Z294 u72 72)⟩,⟨Z1242,(R Z4524 u103 103),Z1242,Z1242⟩,⟨(R Z1975 u98 98),Z5113,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u84 Z2661 84),Z5994,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z511 u76 76),Z3672,Z7208,(R Z511 u76 76)⟩,⟨Z1391,(R Z4758 u72 72),Z1391,Z1391⟩,⟨Z2178,(R Z5286 u103 103),Z2178,Z2178⟩,⟨Z2828,Z6252,Z2828,Z2828⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z3880,(R Z7510 u24 24),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1527 93),(R (R Z4906 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2308 45),Z5533,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2999,Z6590,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 (R u60 Z3277 60) 64),Z6887,(R u65 Z115 65)⟩,⟨Z1124,Z4200,Z7773,Z1124⟩,⟨(R u34 Z1831 34),(R (R Z5010 u12 12) u76 76),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2515 113),Z5788,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z340,Z3501,Z7096,Z340⟩,⟨Z1307,Z4588,Z1307,Z1307⟩,⟨Z2031,Z5160,Z2031,Z2031⟩,⟨Z2734,Z6036,Z2734,Z2734⟩⟩,⟨⟨(R Z561 u76 76),Z3715,Z7307,(R Z561 u76 76)⟩,⟨Z1413,(R Z4809 u72 72),Z1413,Z1413⟩,⟨Z2212,Z5312,Z2212,Z2212⟩,⟨Z2852,(R Z6402 u24 24),Z2852,Z2852⟩⟩,⟨⟨(R u84 Z924 84),(R Z4009 u72 72),Z7546,(R u84 Z924 84)⟩,⟨(R u29 Z1564 29),(R (R Z4924 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2328 109),Z5573,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3047 u124 124),Z6664,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R u64 (R u60 Z3069 60) 64),Z6743,(R (R u1 Z18 1) u33 33)⟩,⟨(R u84 Z1017 84),(R (R Z4068 u12 12) u76 76),Z7615,(R u84 Z1017 84)⟩,⟨(R u80 Z1644 80),(R (R Z4960 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2364 109),(R Z5681 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3333,(R Z6978 u24 24),(R u84 Z183 84)⟩,⟨(R Z1169 u24 24),Z4362,Z7818,(R Z1169 u24 24)⟩,⟨(R Z1868 u98 98),(R (R (R Z5032 u12 12) u76 76) u103 103),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2557 113),Z5842,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3575,Z7124,(R u1 Z415 1)⟩,⟨Z1347,Z4696,Z1347,Z1347⟩,⟨Z2067,Z5224,Z2067,Z2067⟩,⟨Z2774,Z6086,Z2774,Z2774⟩⟩,⟨⟨(R u80 Z709 80),Z3767,(R Z7339 u24 24),(R u80 Z709 80)⟩,⟨(R u29 Z1483 29),(R Z4850 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2240,Z5469,Z2240,Z2240⟩,⟨(R u49 Z2895 49),(R Z6466 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨Z35,(R Z3205 u128 128),(R Z6823 u24 24),Z35⟩,⟨(R u84 Z1033 84),(R (R Z4108 u12 12) u76 76),(R Z7664 u24 24),(R u84 Z1033 84)⟩,⟨Z1773,(R (R Z4978 u12 12) u76 76),Z1773,Z1773⟩,⟨(R u109 Z2412 109),Z5723,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z262,Z3392,Z7023,Z262⟩,⟨Z1197,Z4449,Z1197,Z1197⟩,⟨(R u34 Z1943 34),(R (R Z5053 u12 12) u76 76),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u113 Z2605 113),Z5954,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z491,Z3632,Z7156,Z491⟩,⟨Z1368,(R (R (R Z4740 u12 12) u72 72) u76 76),Z1368,Z1368⟩,⟨Z2133,Z5262,Z2133,Z2133⟩,⟨Z2796,Z6154,Z2796,Z2796⟩⟩,⟨⟨(R u80 Z758 80),Z3837,Z7492,(R u80 Z758 80)⟩,⟨(R u93 Z1499 93),(R (R Z4879 u72 72) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z5504,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z2978,Z6520,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R u64 (R u60 Z3265 60) 64),Z6858,(R Z87 u98 98)⟩,⟨Z1091,(R Z4160 u103 103),Z7705,Z1091⟩,⟨Z1818,(R (R Z4996 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u49 Z2490 49),Z5752,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z298,Z3460,Z7061,Z298⟩,⟨(R u29 Z1255 29),Z4538,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1984,Z5133,Z1984,Z1984⟩,⟨(R u84 Z2670 84),Z6002,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z528,Z3680,(R Z7231 u24 24),Z528⟩,⟨Z1396,(R Z4766 u72 72),Z1396,Z1396⟩,⟨(R Z2186 u98 98),(R Z5291 u103 103),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z2836 u103 103),Z6272,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3885,Z7516,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z4910 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2315 109),Z5538,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3008 60),Z6606,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 (R u60 Z3281 60) 64),Z6909,(R u65 Z125 65)⟩,⟨Z1131,(R Z4222 u103 103),Z7779,Z1131⟩,⟨Z1836,(R (R Z5014 u12 12) u76 76),Z1836,Z1836⟩,⟨(R u113 Z2519 113),(R Z5794 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3527,Z7101,(R (R Z349 u72 72) u103 103)⟩,⟨Z1316,Z4604,Z1316,Z1316⟩,⟨Z2036,(R Z5167 u103 103),Z2036,Z2036⟩,⟨Z2750,Z6050,Z2750,Z2750⟩⟩,⟨⟨Z618,Z3722,Z7312,Z618⟩,⟨(R u60 Z1426 60),(R Z4819 u72 72),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2217,Z5426,Z2217,Z2217⟩,⟨Z2867,Z6416,Z2867,Z2867⟩⟩,⟨⟨Z936,(R Z4016 u72 72),(R Z7567 u24 24),Z936⟩,⟨(R u29 Z1568 29),(R (R Z4928 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2332 45),Z5586,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3051,Z6676,Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u60 Z3076 60),(R Z6794 u24 24),(R u65 Z22 65)⟩,⟨(R u84 Z1021 84),(R (R Z4080 u12 12) u76 76),(R Z7636 u24 24),(R u84 Z1021 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4965 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2383 45),Z5697,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3341,Z6984,(R u1 Z207 1)⟩,⟨Z1175,Z4384,Z7835,Z1175⟩,⟨(R u45 Z1885 45),(R (R Z5037 u12 12) u76 76),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2578 49),Z5852,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3591,Z7138,(R u65 Z441 65)⟩,⟨Z1353,Z4714,Z1353,Z1353⟩,⟨(R (R Z2078 u72 72) u103 103),Z5231,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2778,Z6096,Z2778,Z2778⟩⟩,⟨⟨Z715,Z3793,Z7345,Z715⟩,⟨(R u93 Z1487 93),(R Z4855 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2247,Z5476,Z2247,Z2247⟩,⟨(R u113 Z2928 113),(R Z6474 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3209,Z6830,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u84 Z1037 84),(R (R Z4120 u12 12) u76 76),(R Z7669 u24 24),(R u84 Z1037 84)⟩,⟨(R Z1786 u33 33),(R (R Z4982 u12 12) u76 76),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2435,(R Z5728 u103 103),Z2435,Z2435⟩⟩,⟨⟨Z272,Z3399,(R Z7041 u24 24),Z272⟩,⟨(R u84 Z1228 84),Z4476,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1960,Z5068,Z1960,Z1960⟩,⟨(R u113 Z2615 113),Z5968,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z503,Z3639,Z7161,Z503⟩,⟨Z1380,(R (R (R Z4744 u12 12) u72 72) u76 76),Z1380,Z1380⟩,⟨(R u34 Z2150 34),Z5273,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2807,Z6192,Z2807,Z2807⟩⟩,⟨⟨(R u80 Z807 80),Z3866,(R Z7501 u24 24),(R u80 Z807 80)⟩,⟨(R u29 Z1503 29),(R Z4887 u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2298 45),Z5516,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2990,Z6572,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 (R u60 Z3269 60) 64),Z6864,(R u1 Z91 1)⟩,⟨Z1112,Z4172,Z7709,Z1112⟩,⟨(R u34 Z1822 34),(R (R Z5001 u12 12) u76 76),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2507 113),Z5770,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z308,Z3465,(R Z7083 u24 24),Z308⟩,⟨(R u29 Z1267 29),Z4550,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1995,Z5142,Z1995,Z1995⟩,⟨(R u49 Z2682 49),Z6010,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z537 u12 12),Z3686,Z7257,(R Z537 u12 12)⟩,⟨Z1403,(R Z4782 u72 72),Z1403,Z1403⟩,⟨Z2191,Z5299,Z2191,Z2191⟩,⟨Z2840,Z6284,Z2840,Z2840⟩⟩,⟨⟨Z900,(R (R (R Z3976 u12 12) u72 72) u76 76),Z7531,Z900⟩,⟨(R u93 Z1535 93),(R (R Z4914 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2319 109),Z5547,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3037,Z6614,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u64 Z3288 64),(R Z6947 u24 24),(R u65 Z129 65)⟩,⟨Z1137,Z4248,Z7789,Z1137⟩,⟨Z1850,(R (R Z5019 u12 12) u76 76),Z1850,Z1850⟩,⟨(R u49 Z2524 49),Z5807,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z354,Z3536,(R Z7109 u24 24),Z354⟩,⟨Z1324,Z4618,Z1324,Z1324⟩,⟨Z2040,Z5173,Z2040,Z2040⟩,⟨Z2755,(R Z6056 u24 24),Z2755,Z2755⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3735,Z7321,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u84 Z1444 84),(R Z4825 u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2224,Z5436,Z2224,Z2224⟩,⟨Z2873,Z6426,Z2873,Z2873⟩⟩,⟨⟨(R Z959 u20 20),(R Z4030 u72 72),(R Z7572 u24 24),(R Z959 u20 20)⟩,⟨(R u93 Z1582 93),(R (R Z4932 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2336 45),(R Z5617 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6683,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u109 (R u93 Z3141 93) 109),Z6807,(R u65 Z26 65)⟩,⟨(R u84 Z1025 84),(R (R (R Z4090 u12 12) u76 76) u103 103),(R Z7653 u24 24),(R u84 Z1025 84)⟩,⟨(R u34 Z1729 34),(R (R Z4969 u12 12) u76 76),(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨(R u45 Z2393 45),(R Z5709 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3357,Z7003,(R u65 Z227 65)⟩,⟨Z1183,Z4401,Z1183,Z1183⟩,⟨(R Z1920 u103 103),(R (R Z5042 u12 12) u76 76),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2588 49),Z5859,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z459,Z3596,Z7146,Z459⟩,⟨Z1357,Z4730,Z1357,Z1357⟩,⟨(R Z2082 u72 72),Z5240,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2782,Z6128,Z2782,Z2782⟩⟩,⟨⟨Z742,Z3813,Z7364,Z742⟩,⟨(R u93 Z1491 93),(R (R Z4860 u72 72) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 Z2256 60),(R Z5486 u103 103),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z2942,(R Z6484 u24 24),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3254,Z6848,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u84 Z1041 84),Z4132,(R Z7676 u24 24),(R u84 Z1041 84)⟩,⟨(R Z1791 u33 33),(R (R Z4987 u12 12) u76 76),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2466,Z5736,Z2466,Z2466⟩⟩,⟨⟨Z290,Z3422,Z7047,Z290⟩,⟨(R u84 Z1234 84),Z4514,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R Z1971 u98 98),Z5096,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2628,(R Z5982 u24 24),Z2628,Z2628⟩⟩,⟨⟨(R Z507 u76 76),Z3645,(R Z7176 u24 24),(R Z507 u76 76)⟩,⟨Z1384,(R (R (R Z4749 u12 12) u72 72) u76 76),Z1384,Z1384⟩,⟨Z2165,Z5280,Z2165,Z2165⟩,⟨Z2817,Z6242,Z2817,Z2817⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z3875,(R Z7506 u24 24),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1507 29),(R Z4899 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2302 45),Z5527,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z2994 u124 124),Z6580,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u64 Z3273 64),Z6871,(R u1 Z101 1)⟩,⟨(R Z1118 u24 24),Z4184,Z7769,(R Z1118 u24 24)⟩,⟨Z1827,(R (R Z5005 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u113 Z2511 113),Z5781,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z320,Z3495,Z7088,Z320⟩,⟨(R u93 Z1292 93),Z4568,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2000,Z5150,Z2000,Z2000⟩,⟨(R u113 Z2719 113),Z6022,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z556,Z3691,Z7272,Z556⟩,⟨Z1408,(R Z4803 u72 72),Z1408,Z1408⟩,⟨Z2204,Z5305,Z2204,Z2204⟩,⟨(R u64 Z2845 64),Z6358,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u84 Z920 84),(R Z3992 u72 72),Z7541,(R u84 Z920 84)⟩,⟨(R u29 Z1554 29),(R (R Z4919 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2323 109),(R Z5562 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3043,Z6634,Z3043,Z3043⟩⟩⟩,⟨⟨⟨Z148,Z3320,Z6952,Z148⟩,⟨Z1143,Z4318,Z7801,Z1143⟩,⟨Z1854,(R (R Z5023 u12 12) u76 76),Z1854,Z1854⟩,⟨(R u49 (R u34 Z2530 34) 49),(R Z5821 u103 103),(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3542,(R Z7113 u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1330,(R Z4642 u103 103),Z1330,Z1330⟩,⟨Z2046,Z5185,Z2046,Z2046⟩,⟨Z2763,Z6066,Z2763,Z2763⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3756,Z7326,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1469 29),(R (R Z4830 u72 72) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2231,Z5449,Z2231,Z2231⟩,⟨Z2882,Z6440,Z2882,Z2882⟩⟩,⟨⟨(R u84 Z968 84),(R Z4044 u72 72),Z7581,(R u84 Z968 84)⟩,⟨(R u93 Z1592 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2356 109),Z5642,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u60 Z3061 60),(R Z6719 u24 24),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u60 Z3066 60),Z6740,(R u1 Z8 1)⟩,⟨Z979,(R (R Z4054 u12 12) u76 76),Z7607,Z979⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z4957 u12 12) u76 76),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2361 109),Z5668,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3327,(R Z6974 u24 24),(R (R Z166 u12 12) u20 20)⟩,⟨Z1148,Z4350,Z7809,Z1148⟩,⟨(R Z1865 u98 98),(R (R (R Z5029 u12 12) u76 76) u103 103),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2552 113),(R Z5830 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z406,Z3570,Z7120,Z406⟩,⟨Z1344,Z4666,Z1344,Z1344⟩,⟨Z2054,Z5217,Z2054,Z2054⟩,⟨Z2771,Z6080,Z2771,Z2771⟩⟩,⟨⟨(R Z695 u16 16),Z3763,(R Z7335 u24 24),(R Z695 u16 16)⟩,⟨(R u29 Z1475 29),(R (R Z4841 u72 72) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2237,Z5459,Z2237,Z2237⟩,⟨(R Z2891 u128 128),(R Z6460 u24 24),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3169 64),(R Z6820 u24 24),(R u65 Z31 65)⟩,⟨(R u84 Z1030 84),(R (R Z4104 u12 12) u76 76),(R Z7661 u24 24),(R u84 Z1030 84)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R (R Z4974 u12 12) u76 76),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u45 Z2398 45),Z5718,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z247,Z3382,Z7014,Z247⟩,⟨Z1193,Z4418,Z1193,Z1193⟩,⟨(R u34 Z1936 34),(R (R Z5049 u12 12) u76 76),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u113 Z2602 113),(R Z5907 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z480 u12 12),Z3617,Z7152,(R Z480 u12 12)⟩,⟨Z1363,(R (R (R Z4737 u12 12) u72 72) u76 76),Z1363,Z1363⟩,⟨(R u109 Z2121 109),Z5258,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2787,Z6142,Z2787,Z2787⟩⟩,⟨⟨Z750,Z3830,Z7390,Z750⟩,⟨(R u93 Z1496 93),(R Z4874 u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2273,Z5499,Z2273,Z2273⟩,⟨(R u60 Z2961 60),Z6512,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3261 u128 128),Z6854,(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),Z4152,Z7699,(R u93 Z1077 93)⟩,⟨(R Z1814 u103 103),(R (R Z4993 u12 12) u76 76),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u80 Z2476 80),Z5746,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R Z295 u72 72),Z3455,Z7057,(R Z295 u72 72)⟩,⟨(R u84 Z1245 84),Z4526,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z1976 u98 98),Z5120,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u84 Z2664 84),Z5996,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z512,Z3675,Z7209,Z512⟩,⟨Z1393,(R Z4759 u72 72),Z1393,Z1393⟩,⟨Z2181,(R Z5287 u103 103),Z2181,Z2181⟩,⟨Z2831,Z6258,Z2831,Z2831⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3881,Z7513,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),(R (R Z4907 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2312 45),(R Z5534 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3003 60),Z6592,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 Z3278 64),(R Z6889 u24 24),(R u65 Z116 65)⟩,⟨Z1125,Z4214,Z7774,Z1125⟩,⟨(R u34 Z1832 34),(R (R Z5011 u12 12) u76 76),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u113 Z2516 113),(R Z5790 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z343,Z3503,Z7098,Z343⟩,⟨Z1309,(R Z4590 u103 103),Z1309,Z1309⟩,⟨Z2032,Z5161,Z2032,Z2032⟩,⟨Z2743,Z6038,Z2743,Z2743⟩⟩,⟨⟨(R Z562 u76 76),Z3716,(R Z7308 u24 24),(R Z562 u76 76)⟩,⟨Z1414,(R Z4811 u72 72),Z1414,Z1414⟩,⟨Z2213,Z5421,Z2213,Z2213⟩,⟨(R u64 Z2854 64),(R Z6404 u24 24),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z926,(R Z4010 u72 72),Z7550,Z926⟩,⟨(R u29 Z1565 29),(R (R Z4925 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2329,Z5577,Z2329,Z2329⟩,⟨(R Z3048 u124 124),Z6666,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 (R u60 Z3070 60) 64),Z6746,(R u65 Z19 65)⟩,⟨(R u84 Z1018 84),(R (R Z4070 u12 12) u76 76),Z7625,(R u84 Z1018 84)⟩,⟨(R u80 Z1646 80),(R (R Z4961 u12 12) u76 76),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 Z2365 109),(R Z5682 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3335,(R Z6979 u24 24),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1171 u24 24),Z4364,Z7820,(R Z1171 u24 24)⟩,⟨(R Z1870 u98 98),(R (R (R Z5034 u12 12) u76 76) u103 103),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R Z2574 u98 98),Z5843,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z429,Z3578,Z7125,Z429⟩,⟨Z1348,Z4702,Z1348,Z1348⟩,⟨Z2068,Z5226,Z2068,Z2068⟩,⟨Z2775,Z6088,Z2775,Z2775⟩⟩,⟨⟨(R u80 Z710 80),Z3773,(R Z7340 u24 24),(R u80 Z710 80)⟩,⟨(R u93 Z1484 93),(R (R Z4851 u72 72) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2241,Z5472,Z2241,Z2241⟩,⟨Z2916,(R Z6468 u24 24),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3206 u128 128),(R Z6824 u24 24),(R u1 Z36 1)⟩,⟨(R u84 Z1034 84),(R (R Z4114 u12 12) u76 76),(R Z7665 u24 24),(R u84 Z1034 84)⟩,⟨Z1774,(R (R Z4979 u12 12) u76 76),Z1774,Z1774⟩,⟨(R u109 Z2420 109),Z5724,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z263,Z3393,Z7027,Z263⟩,⟨Z1198,Z4450,Z1198,Z1198⟩,⟨Z1948,(R (R Z5056 u12 12) u76 76),Z1948,Z1948⟩,⟨(R u113 Z2612 113),Z5958,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z492,Z3633,Z7158,Z492⟩,⟨Z1369,(R (R (R Z4741 u12 12) u72 72) u76 76),Z1369,Z1369⟩,⟨Z2136,Z5264,Z2136,Z2136⟩,⟨Z2797,Z6156,Z2797,Z2797⟩⟩,⟨⟨(R u80 Z759 80),Z3854,Z7493,(R u80 Z759 80)⟩,⟨Z1500,(R (R Z4881 u72 72) u103 103),Z1500,Z1500⟩,⟨(R (R Z2293 u76 76) u124 124),Z5505,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z2979,Z6524,Z2979,Z2979⟩⟩⟩,⟨⟨⟨Z88,(R u64 Z3266 64),Z6860,Z88⟩,⟨Z1095,Z4164,Z7706,Z1095⟩,⟨(R u34 Z1819 34),(R (R Z4997 u12 12) u76 76),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u49 Z2494 49),Z5754,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3462,Z7062,(R Z299 u72 72)⟩,⟨(R u29 Z1260 29),Z4540,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1987,Z5136,Z1987,Z1987⟩,⟨(R u84 Z2673 84),Z6004,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z531,Z3682,(R Z7235 u24 24),Z531⟩,⟨Z1400,(R Z4773 u72 72),Z1400,Z1400⟩,⟨(R Z2187 u98 98),Z5293,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z2837 u103 103),Z6274,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3888,Z7517,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1532 93),(R (R Z4911 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2316 109),Z5540,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3009 60),Z6608,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 (R u60 Z3282 60) 64),Z6914,(R u65 Z126 65)⟩,⟨Z1133,(R Z4224 u103 103),Z7780,Z1133⟩,⟨Z1837,(R (R Z5015 u12 12) u76 76),Z1837,Z1837⟩,⟨(R u113 Z2521 113),(R Z5795 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3528,Z7104,(R (R Z350 u72 72) u103 103)⟩,⟨Z1321,Z4606,Z1321,Z1321⟩,⟨Z2037,(R Z5168 u103 103),Z2037,Z2037⟩,⟨Z2751,(R Z6053 u24 24),Z2751,Z2751⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3726,Z7314,(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z4821 u72 72),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2218,Z5429,Z2218,Z2218⟩,⟨Z2869,Z6418,Z2869,Z2869⟩⟩,⟨⟨Z953,(R (R Z4018 u72 72) u103 103),(R Z7569 u24 24),Z953⟩,⟨(R u29 Z1569 29),(R (R (R Z4929 u12 12) u76 76) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2333 45),Z5593,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6678,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u45 (R u29 Z3115 29) 45),Z6797,(R u65 Z23 65)⟩,⟨(R u84 Z1022 84),(R (R Z4082 u12 12) u76 76),(R Z7638 u24 24),(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4966 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2384 45),Z5698,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z218,Z3351,Z6986,Z218⟩,⟨Z1179,Z4386,Z7844,Z1179⟩,⟨(R u45 Z1886 45),(R (R Z5038 u12 12) u76 76),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2579 49),Z5853,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3593,Z7139,(R u65 Z446 65)⟩,⟨Z1354,Z4716,Z1354,Z1354⟩,⟨(R (R Z2079 u72 72) u103 103),Z5233,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2779,Z6107,Z2779,Z2779⟩⟩,⟨⟨Z722,Z3794,Z7346,Z722⟩,⟨(R u93 Z1488 93),(R Z4857 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2248 60),Z5477,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u113 Z2933 113),(R Z6476 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3211,Z6831,(R u1 Z41 1)⟩,⟨(R u84 Z1038 84),Z4122,(R Z7670 u24 24),(R u84 Z1038 84)⟩,⟨(R Z1787 u33 33),(R (R (R Z4983 u12 12) u76 76) u103 103),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u64 Z2449 64),(R Z5730 u103 103),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z281,Z3401,Z7044,Z281⟩,⟨Z1229,Z4492,Z1229,Z1229⟩,⟨Z1965,Z5092,Z1965,Z1965⟩,⟨(R u113 Z2616 113),Z5974,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z504,Z3641,Z7163,Z504⟩,⟨Z1381,(R (R (R Z4745 u12 12) u72 72) u76 76),Z1381,Z1381⟩,⟨(R u34 Z2151 34),Z5275,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2809,Z6200,Z2809,Z2809⟩⟩,⟨⟨(R u80 Z813 80),Z3868,(R Z7503 u24 24),(R u80 Z813 80)⟩,⟨(R u29 Z1504 29),(R Z4888 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2299 45),Z5522,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2991,Z6574,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 (R u60 Z3270 60) 64),Z6866,(R u1 Z92 1)⟩,⟨Z1114,Z4174,Z7710,Z1114⟩,⟨Z1823,(R (R Z5002 u12 12) u76 76),Z1823,Z1823⟩,⟨(R u113 Z2508 113),Z5772,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z309,Z3488,Z7084,Z309⟩,⟨(R u93 Z1281 93),Z4552,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1996,Z5146,Z1996,Z1996⟩,⟨(R u113 Z2708 113),Z6012,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z550,Z3688,Z7259,Z550⟩,⟨Z1404,(R Z4783 u72 72),Z1404,Z1404⟩,⟨Z2197,Z5301,Z2197,Z2197⟩,⟨Z2841,Z6288,Z2841,Z2841⟩⟩,⟨⟨Z901,(R Z3980 u72 72),Z7533,Z901⟩,⟨(R u93 Z1536 93),(R (R Z4915 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2320 109),Z5554,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3038,Z6616,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3317,Z6948,(R u65 Z130 65)⟩,⟨Z1139,Z4250,Z7797,Z1139⟩,⟨Z1851,(R (R Z5020 u12 12) u76 76),Z1851,Z1851⟩,⟨(R u49 (R u34 Z2525 34) 49),Z5809,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨Z357,Z3538,(R Z7110 u24 24),Z357⟩,⟨Z1327,Z4620,Z1327,Z1327⟩,⟨Z2043,Z5179,Z2043,Z2043⟩,⟨Z2757,Z6058,Z2757,Z2757⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3738,Z7323,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1450 84),(R Z4827 u72 72),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2225,Z5438,Z2225,Z2225⟩,⟨Z2876,Z6428,Z2876,Z2876⟩⟩,⟨⟨(R Z960 u20 20),(R Z4034 u72 72),(R Z7575 u24 24),(R Z960 u20 20)⟩,⟨(R u93 Z1583 93),(R (R Z4933 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2337 45),Z5620,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6684,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u109 (R u93 Z3147 93) 109),Z6809,(R u65 Z27 65)⟩,⟨(R u84 Z1026 84),(R (R (R Z4092 u12 12) u76 76) u103 103),(R Z7654 u24 24),(R u84 Z1026 84)⟩,⟨(R u34 (R Z1733 u33 33) 34),(R (R Z4970 u12 12) u76 76),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u45 Z2394 45),Z5713,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3359,Z7007,(R u65 Z232 65)⟩,⟨Z1184,Z4402,Z1184,Z1184⟩,⟨Z1924,(R (R Z5043 u12 12) u76 76),Z1924,Z1924⟩,⟨(R u49 Z2589 49),Z5864,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z465,Z3613,Z7147,Z465⟩,⟨Z1358,Z4732,Z1358,Z1358⟩,⟨Z2083,Z5242,Z2083,Z2083⟩,⟨Z2783,Z6134,Z2783,Z2783⟩⟩,⟨⟨(R Z745 u16 16),Z3818,Z7368,(R Z745 u16 16)⟩,⟨(R u93 Z1492 93),(R Z4864 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 Z2259 60),Z5489,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z2946,(R Z6486 u24 24),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3255,Z6849,(R u34 (R u1 Z45 1) 34)⟩,⟨Z1042,Z4134,(R Z7679 u24 24),Z1042⟩,⟨Z1800,(R (R Z4989 u12 12) u76 76),Z1800,Z1800⟩,⟨(R u80 Z2468 80),Z5737,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z291,Z3427,Z7050,Z291⟩,⟨Z1236,Z4518,Z1236,Z1236⟩,⟨(R Z1972 u98 98),Z5097,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u60 Z2645 60),(R Z5984 u24 24),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z508 u76 76),Z3647,(R Z7203 u24 24),(R Z508 u76 76)⟩,⟨Z1386,(R (R (R Z4750 u12 12) u72 72) u76 76),Z1386,Z1386⟩,⟨Z2166,Z5281,Z2166,Z2166⟩,⟨Z2818,Z6244,Z2818,Z2818⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z3877,(R Z7507 u24 24),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1508 29),(R Z4900 u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2303 45),Z5528,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2995 u124 124),Z6582,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u64 Z3274 64),Z6872,(R u1 Z102 1)⟩,⟨(R Z1119 u24 24),Z4186,Z7770,(R Z1119 u24 24)⟩,⟨Z1828,(R (R Z5006 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u113 Z2512 113),Z5782,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z322,Z3496,Z7089,Z322⟩,⟨(R u93 Z1293 93),Z4572,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2001,Z5152,Z2001,Z2001⟩,⟨(R u113 Z2720 113),Z6024,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z557,Z3696,Z7275,Z557⟩,⟨Z1409,(R Z4804 u72 72),Z1409,Z1409⟩,⟨Z2209,Z5306,Z2209,Z2209⟩,⟨Z2846,Z6360,Z2846,Z2846⟩⟩,⟨⟨(R u84 Z921 84),(R Z3994 u72 72),Z7542,(R u84 Z921 84)⟩,⟨(R u29 Z1555 29),(R (R Z4920 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2324 109),(R Z5564 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3044,Z6654,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3322,Z6953,(R (R Z162 u12 12) u20 20)⟩,⟨Z1144,Z4326,Z7803,Z1144⟩,⟨Z1861,(R (R Z5024 u12 12) u76 76),Z1861,Z1861⟩,⟨(R u49 Z2531 49),(R Z5823 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3543,(R Z7114 u24 24),(R Z375 u16 16)⟩,⟨Z1335,(R Z4644 u103 103),Z1335,Z1335⟩,⟨Z2049,Z5186,Z2049,Z2049⟩,⟨Z2764,Z6070,Z2764,Z2764⟩⟩,⟨⟨Z671,Z3758,Z7329,Z671⟩,⟨(R u29 Z1470 29),(R Z4831 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2232,Z5455,Z2232,Z2232⟩,⟨Z2885,Z6444,Z2885,Z2885⟩⟩,⟨⟨(R u84 Z969 84),(R Z4046 u72 72),Z7597,(R u84 Z969 84)⟩,⟨(R u93 Z1593 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2357 109),Z5643,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u60 Z3062 60),Z6729,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u60 Z3067 60),Z6741,(R u1 Z9 1)⟩,⟨Z988,(R (R Z4062 u12 12) u76 76),Z7608,Z988⟩,⟨(R u80 Z1638 80),(R (R (R Z4958 u12 12) u76 76) u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2362 109),Z5671,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3328,(R Z6975 u24 24),(R (R Z167 u12 12) u20 20)⟩,⟨Z1165,Z4352,Z7810,Z1165⟩,⟨(R Z1866 u98 98),(R (R (R Z5030 u12 12) u76 76) u103 103),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2553 113),(R Z5831 u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3572,Z7121,(R u1 Z408 1)⟩,⟨Z1345,Z4668,Z1345,Z1345⟩,⟨Z2055,Z5220,Z2055,Z2055⟩,⟨Z2772,Z6082,Z2772,Z2772⟩⟩,⟨⟨Z696,Z3764,(R Z7336 u24 24),Z696⟩,⟨(R u29 Z1476 29),(R Z4845 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2238,Z5464,Z2238,Z2238⟩,⟨(R Z2892 u128 128),(R Z6462 u24 24),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3183,(R Z6821 u24 24),(R u65 Z32 65)⟩,⟨(R u84 Z1031 84),(R (R Z4105 u12 12) u76 76),(R Z7662 u24 24),(R u84 Z1031 84)⟩,⟨Z1765,(R (R Z4975 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u109 Z2409 109),Z5719,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z250,Z3385,Z7016,Z250⟩,⟨Z1195,Z4426,Z1195,Z1195⟩,⟨(R u34 Z1937 34),(R (R Z5050 u12 12) u76 76),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u113 Z2603 113),Z5935,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3618,Z7154,(R Z481 u12 12)⟩,⟨Z1365,(R (R (R Z4738 u12 12) u72 72) u76 76),Z1365,Z1365⟩,⟨(R u109 Z2122 109),Z5259,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2791,Z6148,Z2791,Z2791⟩⟩,⟨⟨(R u80 Z755 80),Z3833,(R Z7489 u24 24),(R u80 Z755 80)⟩,⟨(R u93 Z1497 93),(R Z4875 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2279,Z5501,Z2279,Z2279⟩,⟨(R u60 Z2962 60),Z6514,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3262 u128 128),Z6856,(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),Z4154,Z7701,(R u93 Z1082 93)⟩,⟨Z1815,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1815,Z1815⟩,⟨(R u80 Z2479 80),Z5748,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R Z296 u72 72),Z3456,Z7059,(R Z296 u72 72)⟩,⟨(R Z1251 u72 72),Z4530,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1980,Z5122,Z1980,Z1980⟩,⟨Z2666,Z5998,Z2666,Z2666⟩⟩,⟨⟨Z524,Z3677,Z7212,Z524⟩,⟨Z1394,(R (R Z4760 u72 72) u103 103),Z1394,Z1394⟩,⟨(R Z2183 u98 98),(R Z5288 u103 103),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2834 u103 103),Z6260,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3882,Z7514,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1529 93),(R (R Z4908 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2313 109),Z5536,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3005 60),Z6594,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u64 Z3279 64),(R Z6905 u24 24),(R u65 Z117 65)⟩,⟨Z1127,Z4216,Z7776,Z1127⟩,⟨(R u34 Z1833 34),(R (R Z5012 u12 12) u76 76),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u113 Z2517 113),(R Z5791 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3505,Z7099,(R Z347 u72 72)⟩,⟨Z1310,(R Z4592 u103 103),Z1310,Z1310⟩,⟨Z2033,Z5163,Z2033,Z2033⟩,⟨Z2748,Z6046,Z2748,Z2748⟩⟩,⟨⟨(R Z563 u76 76),Z3719,Z7309,(R Z563 u76 76)⟩,⟨(R u60 Z1417 60),(R Z4815 u72 72),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2214,Z5422,Z2214,Z2214⟩,⟨(R u64 Z2857 64),Z6408,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z927,(R Z4012 u72 72),Z7555,Z927⟩,⟨(R u29 Z1566 29),(R (R Z4926 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2330 45),Z5579,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3049 u124 124),Z6668,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R u60 Z3071 60) 64),Z6766,(R u65 Z20 65)⟩,⟨(R u84 Z1019 84),(R (R Z4074 u12 12) u76 76),(R Z7634 u24 24),(R u84 Z1019 84)⟩,⟨(R u80 Z1649 80),(R (R Z4962 u12 12) u76 76),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2381,Z5693,Z2381,Z2381⟩⟩,⟨⟨(R u1 Z195 1),Z3337,(R Z6980 u24 24),(R u1 Z195 1)⟩,⟨(R Z1172 u24 24),Z4366,Z7821,(R Z1172 u24 24)⟩,⟨Z1871,(R (R (R Z5035 u12 12) u76 76) u103 103),Z1871,Z1871⟩,⟨Z2575,Z5845,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z434 65),Z3585,Z7126,(R u65 Z434 65)⟩,⟨Z1349,Z4704,Z1349,Z1349⟩,⟨Z2070,Z5229,Z2070,Z2070⟩,⟨Z2776,Z6090,Z2776,Z2776⟩⟩,⟨⟨(R u80 Z711 80),Z3774,(R Z7341 u24 24),(R u80 Z711 80)⟩,⟨(R u93 Z1485 93),(R Z4852 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2242,Z5474,Z2242,Z2242⟩,⟨(R u113 Z2921 113),(R Z6470 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3207 u128 128),(R Z6825 u24 24),(R u1 Z37 1)⟩,⟨(R u84 Z1035 84),(R (R Z4116 u12 12) u76 76),(R Z7667 u24 24),(R u84 Z1035 84)⟩,⟨Z1782,(R (R Z4980 u12 12) u76 76),Z1782,Z1782⟩,⟨(R u109 Z2421 109),(R Z5726 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z267,Z3395,Z7029,Z267⟩,⟨Z1199,Z4462,Z1199,Z1199⟩,⟨Z1953,Z5058,Z1953,Z1953⟩,⟨(R u113 Z2613 113),Z5962,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z495,Z3635,Z7159,Z495⟩,⟨Z1370,(R (R (R Z4742 u12 12) u72 72) u76 76),Z1370,Z1370⟩,⟨(R u34 Z2138 34),(R Z5269 u103 103),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2803,(R Z6186 u24 24),Z2803,Z2803⟩⟩,⟨⟨Z776,Z3860,Z7494,Z776⟩,⟨(R u29 Z1501 29),(R (R Z4882 u72 72) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z5508,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z2982,Z6528,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u64 Z3267 64),Z6861,(R u1 Z89 1)⟩,⟨Z1101,Z4169,Z7707,Z1101⟩,⟨(R u34 Z1820 34),(R (R Z4998 u12 12) u76 76),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u49 (R Z2505 u33 33) 49),(R Z5763 u103 103),(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨Z300,Z3463,Z7066,Z300⟩,⟨(R u29 Z1261 29),Z4546,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1989,Z5137,Z1989,Z1989⟩,⟨(R Z2675 u124 124),Z6006,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z534 u12 12),Z3683,Z7242,(R Z534 u12 12)⟩,⟨Z1401,(R Z4774 u72 72),Z1401,Z1401⟩,⟨(R Z2188 u98 98),Z5296,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z2838 u103 103),Z6278,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z3973 u12 12) u72 72) u76 76),Z7519,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1533 93),(R (R Z4912 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2317 109),(R Z5543 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3015,Z6610,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 (R u60 Z3283 60) 64),(R Z6920 u24 24),(R u65 Z127 65)⟩,⟨Z1134,Z4240,Z7784,Z1134⟩,⟨Z1838,(R (R Z5016 u12 12) u76 76),Z1838,Z1838⟩,⟨Z2522,Z5797,Z2522,Z2522⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3531,Z7105,(R (R Z351 u72 72) u103 103)⟩,⟨Z1322,Z4608,Z1322,Z1322⟩,⟨Z2038,(R Z5170 u103 103),Z2038,Z2038⟩,⟨Z2752,(R Z6054 u24 24),Z2752,Z2752⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3729,Z7318,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1440,(R Z4822 u72 72),Z1440,Z1440⟩,⟨Z2220,Z5430,Z2220,Z2220⟩,⟨Z2870,Z6420,Z2870,Z2870⟩⟩,⟨⟨Z954,(R (R Z4020 u72 72) u103 103),(R Z7570 u24 24),Z954⟩,⟨(R u93 Z1580 93),(R (R Z4930 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2334 45),Z5601,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u60 Z3054 60),Z6681,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 (R u29 Z3121 29) 45),Z6798,(R u65 Z24 65)⟩,⟨(R u84 Z1023 84),(R (R Z4084 u12 12) u76 76),(R Z7640 u24 24),(R u84 Z1023 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4967 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2385 45),Z5700,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3352,Z6987,(R u65 Z221 65)⟩,⟨Z1180,(R Z4390 u103 103),Z7846,Z1180⟩,⟨(R u109 Z1905 109),(R (R Z5040 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2586 49),Z5855,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3594,Z7143,(R u65 Z447 65)⟩,⟨Z1355,Z4718,Z1355,Z1355⟩,⟨(R (R Z2080 u72 72) u103 103),Z5234,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2780,Z6114,Z2780,Z2780⟩⟩,⟨⟨Z724,Z3799,Z7347,Z724⟩,⟨(R u93 Z1489 93),(R Z4858 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2250 60),Z5479,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u113 Z2934 113),(R Z6478 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R u64 Z3216 64),Z6832,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u84 Z1039 84),Z4124,(R Z7671 u24 24),(R u84 Z1039 84)⟩,⟨(R Z1788 u33 33),(R (R Z4985 u12 12) u76 76),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u64 Z2452 64),(R Z5731 u103 103),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z282,Z3415,Z7045,Z282⟩,⟨Z1231,Z4510,Z1231,Z1231⟩,⟨Z1966,Z5093,Z1966,Z1966⟩,⟨(R u113 Z2617 113),Z5978,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z505,Z3642,Z7165,Z505⟩,⟨Z1382,(R (R (R Z4746 u12 12) u72 72) u76 76),Z1382,Z1382⟩,⟨(R u34 Z2156 34),Z5276,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2810,Z6214,Z2810,Z2810⟩⟩,⟨⟨(R u80 Z819 80),Z3873,(R Z7504 u24 24),(R u80 Z819 80)⟩,⟨(R u29 Z1505 29),(R Z4890 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2300 45),(R Z5524 u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2992,Z6576,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u64 (R u60 Z3271 60) 64),Z6869,(R u1 Z99 1)⟩,⟨(R Z1116 u24 24),Z4176,Z7712,(R Z1116 u24 24)⟩,⟨Z1824,(R (R Z5003 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u113 Z2509 113),Z5777,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z310,Z3489,Z7086,Z310⟩,⟨(R u93 Z1286 93),Z4556,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1998,Z5147,Z1998,Z1998⟩,⟨(R u113 Z2713 113),Z6014,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z551,Z3689,Z7266,Z551⟩,⟨Z1406,(R Z4800 u72 72),Z1406,Z1406⟩,⟨Z2198,Z5302,Z2198,Z2198⟩,⟨(R u64 Z2842 64),(R Z6354 u24 24),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z906 u20 20),(R Z3982 u72 72),Z7539,(R Z906 u20 20)⟩,⟨Z1552,(R (R Z4916 u12 12) u76 76),Z1552,Z1552⟩,⟨(R u109 Z2321 109),Z5557,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3041,Z6630,Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z139,Z3318,Z6950,Z139⟩,⟨Z1140,Z4252,Z7798,Z1140⟩,⟨Z1852,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1852,Z1852⟩,⟨(R u49 Z2526 49),Z5810,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z360,Z3539,(R Z7111 u24 24),Z360⟩,⟨Z1328,(R Z4632 u103 103),Z1328,Z1328⟩,⟨Z2044,Z5182,Z2044,Z2044⟩,⟨Z2759,Z6059,Z2759,Z2759⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3739,Z7324,(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z4828 u72 72),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2229,Z5441,Z2229,Z2229⟩,⟨Z2878,Z6430,Z2878,Z2878⟩⟩,⟨⟨Z962,(R Z4036 u72 72),(R Z7576 u24 24),Z962⟩,⟨(R u93 Z1590 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2338 45),(R Z5627 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6694,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u109 (R u93 Z3150 93) 109),Z6810,(R u65 Z28 65)⟩,⟨(R u84 Z1027 84),(R (R Z4094 u12 12) u76 76),(R Z7657 u24 24),(R u84 Z1027 84)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u45 Z2395 45),Z5715,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3361,Z7009,(R u65 Z233 65)⟩,⟨Z1186,Z4404,Z1186,Z1186⟩,⟨(R u34 Z1925 34),(R (R Z5045 u12 12) u76 76),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u49 Z2590 49),Z5865,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z469,Z3614,Z7148,Z469⟩,⟨Z1359,(R (R (R Z4733 u12 12) u72 72) u76 76),Z1359,Z1359⟩,⟨(R u45 Z2084 45),Z5245,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2784,Z6136,Z2784,Z2784⟩⟩,⟨⟨(R Z746 u16 16),Z3823,Z7371,(R Z746 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z4868 u72 72) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2264 u12 12),Z5492,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u60 Z2950 60),(R Z6488 u24 24),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3258 u128 128),Z6850,(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),Z4138,(R Z7680 u24 24),(R u29 Z1044 29)⟩,⟨Z1811,(R (R Z4990 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u80 Z2470 80),Z5742,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z292,Z3451,Z7054,Z292⟩,⟨(R u84 Z1238 84),Z4520,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z1973 u98 98),Z5108,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2651 u20 20),Z5986,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z509 u76 76),Z3649,Z7204,(R Z509 u76 76)⟩,⟨Z1388,(R Z4753 u72 72),Z1388,Z1388⟩,⟨Z2174,Z5283,Z2174,Z2174⟩,⟨Z2820,(R Z6246 u24 24),Z2820,Z2820⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z3878,(R Z7508 u24 24),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1509 29),(R Z4903 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2304 45),Z5531,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z2996 u124 124),Z6586,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u64 (R u60 Z3275 60) 64),Z6874,(R u1 Z103 1)⟩,⟨Z1120,Z4188,Z7771,Z1120⟩,⟨(R u34 Z1829 34),(R (R Z5007 u12 12) u76 76),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u113 Z2513 113),Z5784,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z323,Z3498,Z7093,Z323⟩,⟨(R u93 Z1299 93),Z4576,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2002,Z5156,Z2002,Z2002⟩,⟨(R u113 Z2726 113),Z6030,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z559 u76 76),Z3707,Z7280,(R Z559 u76 76)⟩,⟨Z1411,(R (R Z4805 u72 72) u103 103),Z1411,Z1411⟩,⟨Z2210,Z5308,Z2210,Z2210⟩,⟨(R u64 Z2848 64),Z6372,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u84 Z922 84),(R Z4006 u72 72),Z7543,(R u84 Z922 84)⟩,⟨(R u29 Z1556 29),(R (R Z4922 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2325 109),(R Z5565 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3045,Z6656,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3324,(R Z6959 u24 24),(R Z163 u12 12)⟩,⟨Z1145,Z4332,Z7804,Z1145⟩,⟨Z1862,(R (R Z5025 u12 12) u76 76),Z1862,Z1862⟩,⟨(R u49 (R u34 Z2532 34) 49),(R Z5824 u103 103),(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3563,(R Z7115 u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1336,(R Z4648 u103 103),Z1336,Z1336⟩,⟨Z2050,Z5192,Z2050,Z2050⟩,⟨Z2768,Z6072,Z2768,Z2768⟩⟩,⟨⟨(R Z692 u16 16),Z3759,Z7330,(R Z692 u16 16)⟩,⟨(R u29 Z1472 29),(R Z4836 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2233,(R Z5456 u103 103),Z2233,Z2233⟩,⟨(R Z2887 u128 128),(R Z6450 u24 24),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u84 Z970 84),(R Z4048 u72 72),Z7598,(R u84 Z970 84)⟩,⟨(R u93 Z1594 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2358 109),Z5645,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6732,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38639 ok38639)
