import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s19677 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7379481339386699038744) (lf 57349) (lf 57349)) (node (lf 1071961176664260750) (lf 963870381587464246) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 53332287332425) (lf 3473761)) (node (node (lf 3154255887) (lf 9371729702649489375262) (lf 3154255887) (lf 3154255887)) (node (lf 516157) (lf 747672313524437000) (lf 516157) (lf 516157)) (lf 1892547) (lf 783718705078321192)) (node (node (lf 7896026205551422750854) (lf 7896107275837910876200) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 46734412128261) (lf 107764488110136) (lf 46734412128261) (lf 46734412128261)) (lf 1144050110474928310) (lf 963880284506996808)) (node (node (lf 8486322021408760414342) (lf 8264961095818015064110) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249052440094493458500) (lf 7969930296323065118788) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 3522861) (lf 9371729694952907980816))) (node (node (node (lf 1105927) (lf 819738700702728216) (lf 1105927) (lf 1105927)) (node (lf 7717953587) (lf 1008911876090396736) (lf 7717953587) (lf 7717953587)) (lf 761931) (lf 3416479)) (node (node (lf 26939175854089) (lf 864777994974527518) (lf 26939175854089) (lf 26939175854089)) (node (lf 12752142506) (lf 6124994650483552600078) (lf 12752142506) (lf 12752142506)) (lf 15638257831) (lf 105557613084716)) (node (node (lf 14563877001) (lf 963865983540641836) (lf 14563877001) (lf 14563877001)) (node (lf 1035945575395639430) (lf 127557308317776) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 115457138711704186634616894) (lf 139646433132611)) (node (node (lf 31338833158153) (lf 1144009971320061998) (lf 31338833158153) (lf 31338833158153)) (lf 12322920488879407054862) (lf 3506487) (lf 864770298393133072))) (node (node (node (lf 11208417415) (lf 1143997876692156440) (lf 11208417415) (lf 11208417415)) (node (lf 65424633159703) (lf 13153894427) (lf 65424633159703) (lf 65424633159703)) (lf 8523620447) (lf 1008885487811190800)) (node (node (lf 1253523) (lf 9371909846634584522782) (lf 1253523) (lf 1253523)) (node (lf 12953575599) (lf 747680004737122326) (lf 12953575599) (lf 12953575599)) (lf 1908905) (lf 105557613084724)) (node (node (lf 122058542669974) (lf 900825483422728236) (lf 122058542669974) (lf 122058542669974)) (node (lf 48933166948361) (lf 882795691481890852) (lf 48933166948361) (lf 48933166948361)) (lf 3178761) (lf 9371630615761105649680)) (node (node (lf 1044928033423917192) (lf 105558753935412) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 123159329702032) (lf 3391821) (lf 711652306961285144))) (node (node (node (lf 756688309946753158) (lf 819741997224263710) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 31339772813337) (lf 107761266884616) (lf 31339772813337) (lf 31339772813337)) (lf 70925010329681) (lf 756694358199435294)) (node (node (lf 118207768879251) (lf 963862685005807656) (lf 118207768879251) (lf 118207768879251)) (node (lf 11806492703664705568816) (lf 11140464678) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 15973810384) (lf 105564055699520)) (node (node (lf 1351842) (lf 1008923970718318636) (lf 1351842) (lf 1351842)) (node (lf 128107668971721) (lf 1044926381605847078) (lf 128107668971721) (lf 128107668971721)) (lf 3490073) (lf 79168327221264)) (node (node (lf 1351112876781576228) (lf 1144037459110920244) (lf 1351112876781576228) (lf 1351112876781576228)) (lf 65426781003799) (lf 3408215) (lf 756688305919426584)))) (node (node (node (node (lf 1204359) (lf 8264925054926368129048) (lf 1204359) (lf 1204359)) (node (lf 35737416622125) (lf 9371909859828724056118) (lf 35737416622125) (lf 35737416622125)) (lf 12691792317210438467608) (lf 3309923)) (node (node (lf 96216999387275) (lf 86867056164894) (lf 96216999387275) (lf 96216999387275)) (node (lf 1007677) (lf 8560117987306438590472) (lf 1007677) (lf 1007677)) (lf 6778560549) (lf 864783491928686632)) (node (node (lf 48932092846089) (lf 1008898681950797864) (lf 48932092846089) (lf 48932092846089)) (node (lf 13423386818) (lf 108864805060676) (lf 13423386818) (lf 13423386818)) (lf 16577667257) (lf 5637767235)) (node (node (lf 31338833174565) (lf 864786791604420654) (lf 31338833174565) (lf 31338833174565)) (node (lf 1495245658989871172) (lf 8560226107782356140102) (lf 1495245658989871172) (lf 1495245658989871172)) (lf 3522863) (lf 79170474770448))) (node (node (node (lf 4764803079) (lf 7379562404179991855128) (lf 4764803079) (lf 4764803079)) (node (lf 11363464596172608782372) (lf 9371954901322555981888) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 778267) (lf 3441023)) (node (node (lf 1225023082331250702) (lf 9371810767442782191646) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 1564735) (lf 118756785979406) (lf 1564735) (lf 1564735)) (lf 16577781927) (lf 123156241842220)) (node (node (lf 221203) (lf 109955995041836) (lf 221203) (lf 221203)) (node (lf 57729259987013) (lf 135254426697816) (lf 57729259987013) (lf 57729259987013)) (lf 140204243271870) (lf 1144037459110920259)) (node (node (lf 57728186064937) (lf 8265105211006091182126) (lf 57728186064937) (lf 57728186064937)) (lf 6510223437) (lf 3473723) (lf 9371810759746200797200))) (node (node (node (lf 22541666230281) (lf 9371909843336049639448) (lf 22541666230281) (lf 22541666230281)) (node (lf 93696104730988573316399126) (lf 14496235547) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 6376054815) (lf 783709901133471768)) (node (node (lf 17044108140551) (lf 92364614238248) (lf 17044108140551) (lf 17044108140551)) (node (lf 12819292319) (lf 828744803398647830) (lf 12819292319) (lf 12819292319)) (lf 1957999) (lf 123151745310772)) (node (node (lf 1351843) (lf 1008911876090232876) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 7305793448880598712356) (lf 57729796874249) (lf 57729796874249)) (lf 3293449) (lf 711647909451644944)) (node (node (lf 1400875) (lf 109956263641140) (lf 1400875) (lf 1400875)) (lf 117661905731730) (lf 3539277) (lf 7084261376612771282968))) (node (node (node (lf 900812294652559497) (lf 86867056099358) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 35737953542185) (lf 135249057988616) (lf 35737953542185) (lf 35737953542185)) (lf 12986944728738600517712) (lf 864777994370547742)) (node (node (lf 100615582834823) (lf 819747496795750440) (lf 100615582834823) (lf 100615582834823)) (node (lf 1581246) (lf 127554489745446) (lf 1581246) (lf 1581246)) (lf 69826975162423) (lf 963877535526600768)) (node (node (lf 88859811120682653817520134) (lf 864786790262145070) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262142083443769540) (lf 972885277557686320) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 3440927) (lf 79170474704912)) (node (node (lf 61026184060943) (lf 7896071254737473241142) (lf 61026184060943) (lf 61026184060943)) (lf 119311441649815) (lf 3539287) (lf 783709901133545496)))) (node (node (node (node (lf 1335435) (lf 83567984410648) (lf 1335435) (lf 1335435)) (node (lf 35737416622097) (lf 7896107289032050409536) (lf 35737416622097) (lf 35737416622097)) (lf 14564384921) (lf 3342697)) (node (node (lf 96217938911371) (lf 7084369466302363254814) (lf 96217938911371) (lf 96217938911371)) (node (lf 1007679) (lf 8560172030501967134728) (lf 1007679) (lf 1007679)) (lf 7047274535) (lf 963877533915988008)) (node (node (lf 1261056277933662216) (lf 8265105207707556298792) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 98531217821732469624815622) (lf 135253084520516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15638143161) (lf 123151745384515)) (node (node (lf 26940786663433) (lf 900815588086579246) (lf 26940786663433) (lf 26940786663433)) (lf 7449747471) (lf 3391797) (lf 7084369458605781860368))) (node (node (node (lf 4765048839) (lf 8265006119719660945432) (lf 4765048839) (lf 4765048839)) (node (lf 1499191) (lf 1144024264971288648) (lf 1499191) (lf 1499191)) (lf 1827027) (lf 756694357259911184)) (node (node (lf 14026940559) (lf 86867056361502) (lf 14026940559) (lf 14026940559)) (node (lf 8523358271) (lf 8560172033800502018062) (lf 8523358271) (lf 8523358271)) (lf 13282128667113555558440) (lf 864786790463569966)) (node (node (lf 52228882882575) (lf 123151745187884) (lf 52228882882575) (lf 52228882882575)) (node (lf 44535120453641) (lf 135255903092846) (lf 44535120453641) (lf 44535120453641)) (lf 70927023611969) (lf 6420151563962208682000)) (node (node (lf 128104447402149) (lf 900819985864507444) (lf 128104447402149) (lf 128104447402149)) (lf 6510223377) (lf 3408193) (lf 963849490866470928))) (node (node (node (lf 79791760605869319544422404) (lf 6715371534432717832222) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7010591510958326464662) (lf 972885277557686299) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101321431) (lf 864774695835664408)) (node (node (lf 30238650327059) (lf 783718697629237288) (lf 30238650327059) (lf 30238650327059)) (node (lf 17114325151) (lf 11006246948) (lf 17114325151) (lf 17114325151)) (lf 17114718439) (lf 100060658950198)) (node (node (lf 1351717) (lf 1008916274136809516) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 828753594659766310) (lf 128106595147973) (lf 128106595147973)) (lf 3408145) (lf 711647911599128592)) (node (node (lf 11745452171) (lf 117653516156980) (lf 11745452171) (lf 11745452171)) (lf 1531274456747122770) (lf 3539279) (lf 8264852997332330070040))) (node (node (node (lf 1400971) (lf 783713200071098398) (lf 1400971) (lf 1400971)) (node (lf 12953526455) (lf 6789140484234552836104) (lf 12953526455) (lf 12953526455)) (lf 12987084341976316444752) (lf 86866519416862)) (node (node (lf 118208171532435) (lf 7379562412976084877352) (lf 118208171532435) (lf 118208171532435)) (node (lf 614467) (lf 12348489776) (lf 614467) (lf 614467)) (lf 17114783975) (lf 1008913531800387648)) (node (node (lf 100616656707719) (lf 963865983540690990) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560262142083443769480) (lf 8560172056890246201400) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 3195173) (lf 783705503489703952)) (node (node (lf 91276186993368266130636814) (lf 900819986669961270) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 9076770979996205891734) (lf 3440987) (lf 83567984345112)))) (node (node (node (node (lf 873787397950750854) (lf 1143997876691959832) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 35737416572945) (lf 963875879145537600) (lf 35737416572945) (lf 35737416572945)) (lf 14564270233) (lf 3342711)) (node (node (lf 783713206245908618) (lf 7896026205547059920926) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 94905178124558540946620442) (lf 8560226073697495678984) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 6912794663) (lf 95668450738220)) (node (node (lf 101715094462601) (lf 819750793317302316) (lf 101715094462601) (lf 101715094462601)) (node (lf 1035945575462789314) (lf 127556637229126) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1007723) (lf 117653516222531)) (node (node (lf 57727112241161) (lf 9371846805035894243374) (lf 57727112241161) (lf 57727112241161)) (lf 6375923727) (lf 3522869) (lf 7896026197850478526480))) (node (node (node (lf 13355786375) (lf 9371846792941266337816) (lf 13355786375) (lf 13355786375)) (node (lf 65424767508503) (lf 1144031961552699468) (lf 65424767508503) (lf 65424767508503)) (lf 6241820749) (lf 878307490117713936)) (node (node (lf 10109185075051814371347) (lf 963857187447930910) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 4228243487) (lf 118757322850326) (lf 4228243487) (lf 4228243487)) (lf 15638257865) (lf 1008901980485435427)) (node (node (lf 10551960982613777399822) (lf 100061195714604) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 48933703852101) (lf 7969741127546529169444) (lf 48933703852101) (lf 48933703852101)) (lf 3449251) (lf 684626313297985552)) (node (node (lf 128104447385737) (lf 1008906378532012084) (lf 128104447385737) (lf 128104447385737)) (lf 53331750363153) (lf 3547567) (lf 8265105194513416765456))) (node (node (node (lf 92919001391241) (lf 8264898036627138740254) (lf 92919001391241) (lf 92919001391241)) (node (lf 9076653869361651826838) (lf 118755846742104) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14967038111) (lf 963853888912908312)) (node (node (lf 47832447049751) (lf 8264925063722461151272) (lf 47832447049751) (lf 47832447049751)) (node (lf 11806208975238779568176) (lf 118758262374436) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1958121) (lf 900825483422752832)) (node (node (lf 88255274378863047984037892) (lf 139646433067052) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455614601) (lf 7305793449980110340134) (lf 114912455614601) (lf 114912455614601)) (lf 3358995) (lf 756683905725431824)) (node (node (lf 11068316686594672508964) (lf 123151745450036) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 1761367) (lf 3473749) (lf 6715371531134182948888))) (node (node (node (lf 1171471) (lf 783713201681711134) (lf 1171471) (lf 1171471)) (node (lf 12953526441) (lf 747672308155727880) (lf 12953526441) (lf 12953526441)) (lf 843877) (lf 1008893184392585246)) (node (node (lf 6715326495144419672198) (lf 8265006128515753967656) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1663171) (lf 15570108464) (lf 1663171) (lf 1663171)) (lf 16577781943) (lf 109964249628744)) (node (node (lf 127005875298439) (lf 7379517380278345973806) (lf 127005875298439) (lf 127005875298439)) (node (lf 5167996939) (lf 7969885260326791331908) (lf 5167996939) (lf 5167996939)) (lf 3391789) (lf 783705505100316688)) (node (node (lf 131403384938639) (lf 100061195894838) (lf 131403384938639) (lf 131403384938639)) (lf 48934106603593) (lf 3318163) (lf 1143997876691894296))))) (node (node (node (node (node (lf 548871) (lf 783709903146827800) (lf 548871) (lf 548871)) (node (lf 1071961176664227982) (lf 1008906378532257846) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 53332287332377) (lf 3490145)) (node (node (lf 2080497675) (lf 819741997224329246) (lf 2080497675) (lf 2080497675)) (node (lf 499763) (lf 1044909887320358920) (lf 499763) (lf 499763)) (lf 15436628130) (lf 92369915904040)) (node (node (lf 1253401) (lf 8265042157312772997160) (lf 1253401) (lf 1253401)) (node (lf 97926681079912863791333380) (lf 108863999754296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2023641) (lf 1008916280780783688)) (node (node (lf 8486322024707295297670) (lf 9371765740242601426990) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249052440094493458500) (lf 8560226106682844512324) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 3359023) (lf 819734300642934800))) (node (node (node (lf 1006706695) (lf 7896026202248525037592) (lf 1006706695) (lf 1006706695)) (node (lf 12282388627) (lf 1144019866924777536) (lf 12282388627) (lf 12282388627)) (lf 778323) (lf 3359103)) (node (node (lf 44531361898505) (lf 864777995511398430) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362575925) (lf 7969669057857863204878) (lf 4362575925) (lf 4362575925)) (lf 16577847527) (lf 107215269134380)) (node (node (lf 119309428007049) (lf 1008901980485435436) (lf 119309428007049) (lf 119309428007049)) (node (lf 1646665) (lf 135253889826896) (lf 1646665) (lf 1646665)) (lf 115457138711704186097745982) (lf 1008923970718318659)) (node (node (lf 57728185999397) (lf 963865983540953134) (lf 57728185999397) (lf 57728185999397)) (lf 12322920488879004368910) (lf 3522871) (lf 864770298930003984))) (node (node (node (lf 13355901063) (lf 1008889885857841176) (lf 13355901063) (lf 13355901063)) (node (lf 93694038668630720082395158) (lf 13154345028) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6510338079) (lf 711652308504789016)) (node (node (lf 1245330) (lf 9371954882630858309662) (lf 1245330) (lf 1245330)) (node (lf 12953575583) (lf 828744798566744086) (lf 12953575583) (lf 12953575583)) (lf 15638012073) (lf 107215269134388)) (node (node (lf 122058542669966) (lf 105558217064492) (lf 122058542669966) (lf 122058542669966)) (node (lf 57729259970569) (lf 1044925280483147812) (lf 57729259970569) (lf 57729259970569)) (lf 3211529) (lf 6198817656675055681552)) (node (node (lf 8560118005452542083208) (lf 963875879145439284) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1728595) (lf 3440973) (lf 6420178589958019465240))) (node (node (node (lf 900803498022609030) (lf 864777994169057310) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 35737953558569) (lf 108860778528776) (lf 35737953558569) (lf 35737953558569)) (lf 70925010313305) (lf 89620801224734)) (node (node (lf 87421443301511) (lf 1008898681950601256) (lf 87421443301511) (lf 87421443301511)) (node (lf 11806492703664571351088) (lf 101166210285606) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 2023543) (lf 105558753960000)) (node (node (lf 1368103) (lf 1144031961552699436) (lf 1368103) (lf 1368103)) (node (lf 119311039013001) (lf 1044936275599491120) (lf 119311039013001) (lf 119311039013001)) (lf 3522841) (lf 864770297587662864)) (node (node (lf 1433647) (lf 7379562420672666271798) (lf 1433647) (lf 1433647)) (lf 103367511432038939215151174) (lf 3424599) (lf 7895963151853741735960)))) (node (node (node (node (lf 1335431) (lf 9371729699350954491928) (lf 1335431) (lf 1335431)) (node (lf 26941189365777) (lf 9371954895824997842998) (lf 26941189365777) (lf 26941189365777)) (lf 15101272279) (lf 3178857)) (node (node (lf 87420906365063) (lf 963857187447668766) (lf 87420906365063) (lf 87420906365063)) (node (lf 516147) (lf 7305793433487435923464) (lf 516147) (lf 516147)) (lf 1892455) (lf 878307491728326696)) (node (node (lf 1261056275853262856) (lf 1144006672785178664) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1614018) (lf 114362363281476) (lf 1614018) (lf 1614018)) (lf 1908953) (lf 13086916684)) (node (node (lf 22542605918217) (lf 7896071250339426730030) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495245659191222340) (lf 8560262142076933308496) (lf 1495245659191222340) (lf 1495245659191222340)) (lf 3178801) (lf 963849490866274320))) (node (node (node (lf 1543626759) (lf 864774696439644184) (lf 1543626759) (lf 1543626759)) (node (lf 11363464596172608782372) (lf 109956800544840) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 680011) (lf 3473791)) (node (node (lf 10035389090457605750792) (lf 900806791993557022) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362592311) (lf 130851414065166) (lf 4362592311) (lf 4362592311)) (lf 15503777959) (lf 139648916504620)) (node (node (lf 221195) (lf 5100699692) (lf 221195) (lf 221195)) (node (lf 40136939708425) (lf 14496563288) (lf 40136939708425) (lf 40136939708425)) (lf 140204243140798) (lf 5829855753602429288464)) (node (node (lf 57727649128457) (lf 9371909855430677545006) (lf 57727649128457) (lf 57727649128457)) (lf 5436448785) (lf 3506491) (lf 7896107262643771342864))) (node (node (node (lf 40133852274697) (lf 9371954879332323426328) (lf 40133852274697) (lf 40133852274697)) (node (lf 101717107859607) (lf 14496522328) (lf 101717107859607) (lf 101717107859607)) (lf 1040479) (lf 783709902542848024)) (node (node (lf 30238650343447) (lf 963862685005742120) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325175) (lf 7969885235038023893014) (lf 17114325175) (lf 17114325175)) (lf 8523735147) (lf 864791194952532022)) (node (node (lf 1368227) (lf 1144019866924613676) (lf 1368227) (lf 1368227)) (node (lf 57730333745161) (lf 7969876235535350530084) (lf 57730333745161) (lf 57730333745161)) (lf 3326217) (lf 6715326490739862650896)) (node (node (lf 3154485291) (lf 963880277192015924) (lf 3154485291) (lf 3154485291)) (lf 48933972369477) (lf 3359055) (lf 711652309108768792))) (node (node (node (lf 1138699) (lf 963857187447603230) (lf 1138699) (lf 1138699)) (node (lf 35737953542169) (lf 9127854088) (lf 35737953542169) (lf 35737953542169)) (lf 12987084341976450695256) (lf 878307491057238046)) (node (node (lf 118207768879239) (lf 7896026211044618059816) (lf 118207768879239) (lf 118207768879239)) (node (lf 1581240) (lf 130853024677926) (lf 1581240) (lf 1581240)) (lf 69826975031351) (lf 1008911876090232867)) (node (node (lf 100617059377319) (lf 900815587817979950) (lf 100617059377319) (lf 100617059377319)) (node (lf 7969930299079227113608) (lf 972891874627551280) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3473695) (lf 963849490866208784)) (node (node (lf 61026049810471) (lf 8265006136212335362102) (lf 61026049810471) (lf 61026049810471)) (lf 9076798002144061571270) (lf 3277145) (lf 83566373732376)))) (node (node (node (node (lf 1597579) (lf 83568521281560) (lf 1597579) (lf 1597579)) (node (lf 35737416605737) (lf 8265042170506912530496) (lf 35737416605737) (lf 35737416605737)) (lf 15101272265) (lf 3285391)) (node (node (lf 96217938911367) (lf 7379517371482252951582) (lf 96217938911367) (lf 96217938911367)) (node (lf 417835) (lf 7674737322161552801800) (lf 417835) (lf 417835)) (lf 7986864231) (lf 1008898686447255592)) (node (node (lf 10268893321) (lf 9371909852132142661672) (lf 10268893321) (lf 10268893321)) (node (lf 127008023060679) (lf 13154385988) (lf 127008023060679) (lf 127008023060679)) (lf 135255501242552) (lf 123158389325900)) (node (node (lf 57727649128487) (lf 900815588623450158) (lf 57727649128487) (lf 57727649128487)) (lf 7449698375) (lf 3424565) (lf 7379517363785671557136))) (node (node (node (lf 9597689991) (lf 9371810764144247308312) (lf 9597689991) (lf 9597689991)) (node (lf 31339772796967) (lf 117653516222540) (lf 31339772796967) (lf 31339772796967)) (lf 14899888330) (lf 89619861700624)) (node (node (lf 14026940553) (lf 963857187447865374) (lf 14026940553) (lf 14026940553)) (node (lf 4228309039) (lf 7969930266636251168782) (lf 4228309039) (lf 4228309039)) (lf 1621353597059530792) (lf 900827139535339566)) (node (node (lf 10551816850382935736334) (lf 139646432870444) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 57730333745223) (lf 16509829238) (lf 57730333745223) (lf 57730333745223)) (lf 3195139) (lf 684626311687372816)) (node (node (lf 128105521160359) (lf 100060658843700) (lf 128105521160359) (lf 128105521160359)) (lf 53331750395977) (lf 3473729) (lf 1143993478645645328))) (node (node (node (lf 79791760605869320014209030) (lf 7084306415907579953182) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 9076653869361651925158) (lf 972885279906660420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 17114603743) (lf 900803493190197272)) (node (node (lf 47830836371475) (lf 7379481348182792060968) (lf 47830836371475) (lf 47830836371475)) (node (lf 9371810785588483047582) (lf 101166076067876) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 16040911023) (lf 100061195821110)) (node (node (lf 29140078370853) (lf 5637767212) (lf 29140078370853) (lf 29140078370853)) (node (lf 110514274869385) (lf 1044926379994775590) (lf 110514274869385) (lf 110514274869385)) (lf 3457297) (lf 7895918111459421437968)) (node (node (lf 95668988559498) (lf 123151745384500) (lf 95668988559498) (lf 95668988559498)) (lf 1531272257522516036) (lf 3375445) (lf 9371657641756916432920))) (node (node (node (lf 1663115) (lf 6715398556030482104350) (lf 1663115) (lf 1663115)) (node (lf 101717107875993) (lf 7969732104954111623176) (lf 101717107875993) (lf 101717107875993)) (lf 15101313240) (lf 107212987531294)) (node (node (lf 100615985488007) (lf 864783492532666408) (lf 100615985488007) (lf 100615985488007)) (node (lf 680003) (lf 13153894448) (lf 680003) (lf 680003)) (lf 17114783959) (lf 1144019866924638272)) (node (node (lf 127005875314855) (lf 1008901980485484590) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560262142083443753096) (lf 8560181064089500958776) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 3162407) (lf 6715398548333900709904)) (node (node (lf 91277957943850287122169894) (lf 7896107283534492270646) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 9076798002144061472918) (lf 3473755) (lf 83568521216024)))) (node (node (node (node (lf 2483101701) (lf 7084369463003828371480) (lf 2483101701) (lf 2483101701)) (node (lf 11215908654132681310224) (lf 1008911876090331200) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 1008925627905540248) (lf 3449251)) (node (node (lf 783713206245908614) (lf 8264961087021922041886) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1564851) (lf 8560262102494514708488) (lf 1564851) (lf 1564851)) (lf 16040927463) (lf 10939170860)) (node (node (lf 119307280507017) (lf 864786790262095916) (lf 119307280507017) (lf 119307280507017)) (node (lf 963880284776317062) (lf 130855172161606) (lf 963880284776317062) (lf 963880284776317062)) (lf 2089087) (lf 117660831105108)) (node (node (lf 31339370061861) (lf 95663149383726) (lf 31339370061861) (lf 31339370061861)) (lf 7449665551) (lf 3359031) (lf 8264961079325340647440))) (node (node (node (lf 10134610055) (lf 83568521478168) (lf 10134610055) (lf 10134610055)) (node (lf 30239992635415) (lf 1008923970718318676) (lf 30239992635415) (lf 30239992635415)) (lf 1826911) (lf 79169938022416)) (node (node (lf 1237139) (lf 1008893184392724510) (lf 1237139) (lf 1237139)) (node (lf 8523341871) (lf 135249997512726) (lf 8523341871) (lf 8523341871)) (lf 15638257865) (lf 1008901980485607470)) (node (node (lf 86441664369572064459407374) (lf 963870381587218476) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729796874309) (lf 8560036937906308562980) (lf 57729796874309) (lf 57729796874309)) (lf 3482023) (lf 684626313834856464)) (node (node (lf 128105521160329) (lf 1144014369366392884) (lf 128105521160329) (lf 128105521160329)) (lf 15101206729) (lf 3195205) (lf 9371909838938003128336))) (node (node (node (lf 110511187435657) (lf 9371702681051725103134) (lf 110511187435657) (lf 110511187435657)) (node (lf 1515577) (lf 90169080578056) (lf 1515577) (lf 1515577)) (lf 17114587295) (lf 1008889885857701912)) (node (node (lf 84023517546404981246148614) (lf 9371729708147047514152) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 96718788228421268288241712) (lf 127554355527716) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1958097) (lf 900827140743299136)) (node (node (lf 88255274414891845003001860) (lf 117653516222508) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107668906183) (lf 7674728331454972461094) (lf 128107668906183) (lf 128107668906183)) (lf 3162391) (lf 7379454313390888255504)) (node (node (lf 11068316686594672508964) (lf 139646433132596) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 65426915254343) (lf 3490133) (lf 7084306412609045069848))) (node (node (node (lf 17043571204107) (lf 783713202218582046) (lf 17043571204107) (lf 17043571204107)) (node (lf 12953526425) (lf 6789149491433807593480) (lf 12953526425) (lf 12953526425)) (lf 843843) (lf 1144001175226966046)) (node (node (lf 7896026205551489900690) (lf 9371810772940340330536) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1728707) (lf 15972810800) (lf 1728707) (lf 1728707)) (lf 16577650871) (lf 109956800512067)) (node (node (lf 6715398561535624495238) (lf 819750794793762862) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 614411) (lf 8560181070686570725444) (lf 614411) (lf 614411)) (lf 3440941) (lf 783705505637187600)) (node (node (lf 855780147877691534) (lf 963870381587398710) (lf 855780147877691534) (lf 855780147877691534)) (lf 48934106603545) (lf 3375457) (lf 783709901536215064))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 783709903683698712) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959233624260750) (lf 1144014369366638646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 48933972287513) (lf 3514795)) (node (node (lf 3154370575) (lf 864777994169122846) (lf 3154370575) (lf 3154370575)) (node (lf 499755) (lf 7231952413996934955016) (lf 499755) (lf 499755)) (lf 7047258181) (lf 819747502097350696)) (node (node (lf 31337759301641) (lf 9371846801737359360040) (lf 31337759301641) (lf 31337759301641)) (node (lf 97926681115941660810297348) (lf 127555697705016) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 2023609) (lf 1144024264971190339)) (node (node (lf 1384489) (lf 7379562416274619760686) (lf 1384489) (lf 1384489)) (node (lf 1495239061920104516) (lf 8560262135479863541828) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3457327) (lf 864770297587728400))) (node (node (node (lf 1543577607) (lf 8264961083723387158552) (lf 1543577607) (lf 1543577607)) (node (lf 100067571941522) (lf 8265105220901695832128) (lf 100067571941522) (lf 100067571941522)) (lf 778315) (lf 3383707)) (node (node (lf 44533509398543) (lf 7896071241543333707806) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362575917) (lf 91268994875406) (lf 4362575917) (lf 4362575917)) (lf 16040911047) (lf 109964249595948)) (node (node (lf 972878684850667656) (lf 1144009971319816236) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 44535120453701) (lf 127557845188696) (lf 44535120453701) (lf 44535120453701)) (lf 115457101795695841518534718) (lf 1144031961552699459)) (node (node (lf 57727112224777) (lf 1008901980485746734) (lf 57727112224777) (lf 57727112224777)) (lf 1712209) (lf 3359035) (lf 7896071233846752313360))) (node (node (node (lf 13356032135) (lf 1143997876692221976) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407855654) (lf 13288128539) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 778327) (lf 756688304778575896)) (node (node (lf 1237015) (lf 900812289283031080) (lf 1237015) (lf 1237015)) (node (lf 17114341567) (lf 882787994900496406) (lf 17114341567) (lf 17114341567)) (lf 15638012073) (lf 109964249595956)) (node (node (lf 303139) (lf 105558753935404) (lf 303139) (lf 303139)) (node (lf 57730333810761) (lf 90168543805476) (lf 57730333810761) (lf 57730333810761)) (lf 3227913) (lf 711647908914774032)) (node (node (lf 1044936279962468488) (lf 1008911876090232884) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 5839167571) (lf 3457357) (lf 711652307498156056))) (node (node (node (lf 900812294115631238) (lf 900806791724892190) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 35737953558553) (lf 118756383326216) (lf 35737953558553) (lf 35737953558553)) (lf 70925010280529) (lf 86865915314206)) (node (node (lf 100615985504407) (lf 1144006672784982056) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953567416) (lf 107763280150566) (lf 12953567416) (lf 12953567416)) (lf 69826975260759) (lf 107215269298240)) (node (node (lf 30239724216359) (lf 1144037459110920236) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035209) (lf 1107986671322202160) (lf 128107132035209) (lf 128107132035209)) (lf 3359007) (lf 900799095143497744)) (node (node (lf 26941189316623) (lf 864791189114060854) (lf 26941189316623) (lf 26941189316623)) (lf 103366625961301253300994070) (lf 3473751) (lf 8264898033328603856920)))) (node (node (node (node (lf 1597575) (lf 819738698689445912) (lf 1597575) (lf 1597575)) (node (lf 35737416622121) (lf 900825483691229248) (lf 35737416622121) (lf 35737416622121)) (lf 14564384969) (lf 3211625)) (node (node (lf 96216999387271) (lf 1008893184392462366) (lf 96216999387271) (lf 96216999387271)) (node (lf 516139) (lf 7674728314962298044424) (lf 516139) (lf 516139)) (lf 7449944167) (lf 900827139132686376)) (node (node (lf 1261056277933662230) (lf 963862685006069800) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 1630279) (lf 118760409858116) (lf 1630279) (lf 1630279)) (lf 1908921) (lf 117653516156995)) (node (node (lf 57727112241189) (lf 8265006131814288850990) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449747527) (lf 8781623070961850581072) (lf 7449747527) (lf 7449747527)) (lf 3244337) (lf 1008885487811067920))) (node (node (node (lf 2617368583) (lf 864774696976515096) (lf 2617368583) (lf 2617368583)) (node (lf 1387141674337476658) (lf 1144024264971223112) (lf 1387141674337476658) (lf 1387141674337476658)) (lf 679963) (lf 3506559)) (node (node (lf 1225023082331250696) (lf 7896107270340352737310) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 4362592303) (lf 135249460641806) (lf 4362592303) (lf 4362592303)) (lf 9076870068535266164902) (lf 864786790262095907)) (node (node (lf 1302559) (lf 5637570604) (lf 1302559) (lf 1302559)) (node (lf 48933703852103) (lf 135255500439656) (lf 48933703852103) (lf 48933703852103)) (lf 140203706269886) (lf 6198790635077291409424)) (node (node (lf 57728185999369) (lf 9371954891426951331886) (lf 57728185999369) (lf 57728185999369)) (lf 6510223433) (lf 3350935) (lf 9371846788543219826704))) (node (node (node (lf 79790579942186610048679940) (lf 756691601769955358) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 135802102669479) (lf 16509747227) (lf 135802102669479) (lf 135802102669479)) (lf 778271) (lf 83567380430872)) (node (node (lf 47830836387863) (lf 1008898681950535720) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226783) (lf 972859991474765846) (lf 12819226783) (lf 12819226783)) (lf 69826438291503) (lf 864791188510081078)) (node (node (lf 1400995) (lf 109956263641132) (lf 1400995) (lf 1400995)) (node (lf 114912455614661) (lf 7969885242734605287460) (lf 114912455614661) (lf 114912455614661)) (lf 3457291) (lf 7084261372214724771856)) (node (node (lf 3020251147) (lf 1008916274136809524) (lf 3020251147) (lf 3020251147)) (lf 12544200349672429731908) (lf 3440975) (lf 711652309645639704))) (node (node (node (lf 9814001136677396004875) (lf 1008893184392396830) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 31339638497305) (lf 6125057697579801018376) (lf 31339638497305) (lf 31339638497305)) (lf 12987084341976450695248) (lf 900806791725080606)) (node (node (lf 118209782161559) (lf 8264961092519480180776) (lf 118209782161559) (lf 118209782161559)) (node (lf 565315) (lf 135251071254566) (lf 565315) (lf 565315)) (lf 65427854778423) (lf 1008911880586788928)) (node (node (lf 96218610196615) (lf 95662612316206) (lf 96218610196615) (lf 96218610196615)) (node (lf 8560226109437932765320) (lf 7305793459875714990136) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 3490079) (lf 1008885487811002384)) (node (node (lf 61026049810447) (lf 9371810780636921724982) (lf 61026049810447) (lf 61026049810447)) (lf 8191327264458147414166) (lf 3359067) (lf 819738698689380376)))) (node (node (node (node (lf 1335443) (lf 963853888912785432) (lf 1335443) (lf 1335443)) (node (lf 26941055115281) (lf 9371846814931498893376) (lf 26941055115281) (lf 26941055115281)) (lf 123709622395033) (lf 3482023)) (node (node (lf 711647915559436422) (lf 819741998700740638) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 417819) (lf 8560181037701221892104) (lf 417819) (lf 417819)) (lf 7449927751) (lf 1008913530189774888)) (node (node (lf 12416393367) (lf 9371954888128416448552) (lf 12416393367) (lf 12416393367)) (node (lf 118210990497927) (lf 114362497499206) (lf 118210990497927) (lf 118210990497927)) (lf 1040507) (lf 139646433067075)) (node (node (lf 31338833174537) (lf 7896107279136445759534) (lf 31338833174537) (lf 31338833174537)) (lf 5033746447) (lf 3473717) (lf 819734302119346192))) (node (node (node (lf 10134560903) (lf 900803493458673688) (lf 10134560903) (lf 10134560903)) (node (lf 31339772698647) (lf 139646433132620) (lf 31339772698647) (lf 31339772698647)) (lf 6510321749) (lf 864780748316999696)) (node (node (lf 114358941237384) (lf 1008893184392658974) (lf 114358941237384) (lf 114358941237384)) (node (lf 4228309023) (lf 108861718052886) (lf 4228309023) (lf 4228309023)) (lf 1621353596925313064) (lf 95662612439086)) (node (node (lf 10551960965571011592206) (lf 900819985864507436) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 48933166964745) (lf 747687701318516772) (lf 48933166964745) (lf 48933166964745)) (lf 3219847) (lf 6715299469142098378768)) (node (node (lf 128104447402121) (lf 100061195714612) (lf 128104447402121) (lf 128104447402121)) (lf 44535388905489) (lf 3506497) (lf 963849490866536464))) (node (node (node (lf 79791760605869320014209028) (lf 756691603917439006) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 9076653869361651925142) (lf 1107993268392067099) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101321375) (lf 83567984533528)) (node (node (lf 47832446984211) (lf 783718699776720936) (lf 47832446984211) (lf 47832446984211)) (node (lf 1581121) (lf 107763145932836) (lf 1581121) (lf 1581121)) (lf 17114718383) (lf 1008906378532118582)) (node (node (lf 29140078338053) (lf 117653516156972) (lf 29140078338053) (lf 29140078338053)) (node (lf 119311039013063) (lf 1107976775717486630) (lf 119311039013063) (lf 119311039013063)) (lf 3490065) (lf 8264852992934283558928)) (node (node (lf 26941055131685) (lf 139646433067060) (lf 26941055131685) (lf 26941055131685)) (lf 1531274456545771588) (lf 3391829) (lf 756688303235072024))) (node (node (node (lf 1187979) (lf 7084333437505344225310) (lf 1187979) (lf 1187979)) (node (lf 12416639145) (lf 8560027915313891016712) (lf 12416639145) (lf 12416639145)) (lf 15101313232) (lf 86867056287774)) (node (node (lf 118208171532423) (lf 864783493069537320) (lf 118208171532423) (lf 118208171532423)) (node (lf 1614019) (lf 13288128560) (lf 1614019) (lf 1614019)) (lf 17114783927) (lf 1144021520621748288)) (node (node (lf 127005875364007) (lf 1144009971319865390) (lf 127005875364007) (lf 127005875364007)) (node (lf 630859) (lf 7969930289725995352120) (lf 630859) (lf 630859)) (lf 3326247) (lf 7084333429808762830864)) (node (node (lf 91277957943850287122169870) (lf 8265042165009354391606) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1777753) (lf 3490139) (lf 963853888912719896)))) (node (node (node (node (lf 4630585349) (lf 7379517368183718068248) (lf 4630585349) (lf 4630585349)) (node (lf 3691421747) (lf 1144019866924712000) (lf 3691421747) (lf 3691421747)) (lf 778333) (lf 3187075)) (node (node (lf 783713206178758790) (lf 9371765731446508404766) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564843) (lf 1044909888931430408) (lf 1564843) (lf 1564843)) (lf 16577798375) (lf 100066497314860)) (node (node (lf 119309428007063) (lf 95662612267052) (lf 119309428007063) (lf 119309428007063)) (node (lf 1035937878814244998) (lf 135253218738246) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 70927023792239) (lf 123151745450051)) (node (node (lf 26940786647049) (lf 963865983540887598) (lf 26940786647049) (lf 26940786647049)) (lf 12322920488879407054918) (lf 3408183) (lf 9371765723749927010320))) (node (node (node (lf 11208351879) (lf 963853888912982040) (lf 11208351879) (lf 11208351879)) (node (lf 65424633258007) (lf 1144031961552699476) (lf 65424633258007) (lf 65424633258007)) (lf 6510338135) (lf 79170474893328)) (node (node (lf 1466515) (lf 1144001175227105310) (lf 1466515) (lf 1466515)) (node (lf 8523341855) (lf 10067378198) (lf 8523341855) (lf 8523341855)) (lf 15638257833) (lf 100066497314868)) (node (node (lf 104464276177038) (lf 1008906378532012076) (lf 104464276177038) (lf 104464276177038)) (node (lf 44535120437257) (lf 747687706687225892) (lf 44535120437257) (lf 44535120437257)) (lf 3514795) (lf 7895891089861657165840)) (node (node (lf 828755251310133384) (lf 900825483422728244) (lf 828755251310133384) (lf 828755251310133384)) (lf 14027399313) (lf 3162439) (lf 9371954874934276915216))) (node (node (node (lf 110512261177481) (lf 783713199668428830) (lf 110512261177481) (lf 110512261177481)) (node (lf 35737953558581) (lf 91268592222216) (lf 35737953558581) (lf 35737953558581)) (lf 1144037465621446814) (lf 1143997876692082712)) (node (node (lf 87421443301523) (lf 864783491727261736) (lf 87421443301523) (lf 87421443301523)) (node (lf 11806492703664705601592) (lf 135250937036836) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16040927441) (lf 105558217089088)) (node (node (lf 11275640994) (lf 123151745450028) (lf 11275640994) (lf 11275640994)) (node (lf 119310502125705) (lf 7969876236634862157862) (lf 119310502125705) (lf 119310502125705)) (lf 3408153) (lf 7895963147455695224848)) (node (node (lf 1351106279510458404) (lf 1008923970718318644) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 48934106488855) (lf 3539285) (lf 7379454317788934766616))) (node (node (node (lf 25840603766799) (lf 7895990176750040891422) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416524441) (lf 7969741112153366380552) (lf 12416524441) (lf 12416524441)) (lf 942147) (lf 1144021518340046878)) (node (node (lf 7896026202252887867526) (lf 900812289551695912) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 46734412161093) (lf 16509747248) (lf 46734412161093) (lf 46734412161093)) (lf 140204310323415) (lf 109964249694280)) (node (node (lf 8486322024707362447522) (lf 819750795330633774) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13624688778) (lf 9076689904751377694788) (lf 13624688778) (lf 13624688778)) (lf 3457325) (lf 7895990169053459496976)) (node (node (lf 1071961176664260774) (lf 1008906378532192310) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 53332287348809) (lf 3408225) (lf 6715398552731947221016))))) (node (node (node (node (node (lf 1138823) (lf 7895990173451506008088) (lf 1138823) (lf 1138823)) (node (lf 26941189365801) (lf 8265105215404137693238) (lf 26941189365801) (lf 26941189365801)) (lf 53332287234073) (lf 3539297)) (node (node (lf 87420906365067) (lf 86866519293982) (lf 87420906365067) (lf 87420906365067)) (node (lf 499739) (lf 7305739390291907379208) (lf 499739) (lf 499739)) (lf 7047258149) (lf 864783498371137576)) (node (node (lf 48929945346057) (lf 963862685006004264) (lf 48929945346057) (lf 48929945346057)) (node (lf 97926681115943859833552900) (lf 135252279214136) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16577798361) (lf 1144024269602144328)) (node (node (lf 26940786663461) (lf 864786791067549742) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495245659191222346) (lf 8781623064364780814404) (lf 1495245659191222346) (lf 1495245659191222346)) (lf 3506479) (lf 79169937899536))) (node (node (node (lf 2617319431) (lf 9371765728147973521432) (lf 2617319431) (lf 2617319431)) (node (lf 31339638579237) (lf 9371909865326282195008) (lf 31339638579237) (lf 31339638579237)) (lf 1007711) (lf 3408255)) (node (node (lf 44533509398537) (lf 8265006123018195828766) (lf 44533509398537) (lf 44533509398537)) (node (lf 4094074925) (lf 9529851918) (lf 4094074925) (lf 4094074925)) (lf 16040911015) (lf 5637693484)) (node (node (lf 253979) (lf 105557411659820) (lf 253979) (lf 253979)) (node (lf 48933166964805) (lf 130856380121176) (lf 48933166964805) (lf 48933166964805)) (lf 140204243271902) (lf 1144031966183538774)) (node (node (lf 31339370061833) (lf 1144009971320127534) (lf 31339370061833) (lf 31339370061833)) (lf 5436448841) (lf 3391803) (lf 8265006115321614434320))) (node (node (node (lf 1122313) (lf 8265105198911463276568) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855638) (lf 13288562758) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8523604055) (lf 83567380365336)) (node (node (lf 17044108140563) (lf 92364077367336) (lf 17044108140563) (lf 17044108140563)) (node (lf 12819292335) (lf 1107967979624464406) (lf 12819292335) (lf 12819292335)) (lf 7449960523) (lf 5637693492)) (node (node (lf 319523) (lf 963875879145439276) (lf 319523) (lf 319523)) (node (lf 48933703852041) (lf 8560118002699601379364) (lf 48933703852041) (lf 48933703852041)) (lf 3260681) (lf 6420178585559972954128)) (node (node (lf 1044936279962452104) (lf 1144019866924613684) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 7718215763) (lf 3490125) (lf 6715326495137909162008))) (node (node (node (lf 900812294652502150) (lf 86866519228446) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 31339772715033) (lf 127552476479496) (lf 31339772715033) (lf 31339772715033)) (lf 106390194929471084095537232) (lf 819741998096760862)) (node (node (lf 118208171548823) (lf 819747496258879528) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953567416) (lf 114360350015526) (lf 12953567416) (lf 12953567416)) (lf 69826975260727) (lf 963875879145463872)) (node (node (lf 88859811084653856798556166) (lf 819750793317351470) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668906121) (lf 936856480001851440) (lf 128107668906121) (lf 128107668906121)) (lf 3408159) (lf 79169937834000)) (node (node (lf 61026184060967) (lf 864791189650931766) (lf 61026184060967) (lf 61026184060967)) (lf 103367511432038939215151126) (lf 3490135) (lf 9371702677753190219800)))) (node (node (node (node (lf 1204363) (lf 864774695634239512) (lf 1204363) (lf 1204363)) (node (lf 26941189333009) (lf 900825484228100160) (lf 26941189333009) (lf 26941189333009)) (lf 119311441666201) (lf 3309929)) (node (node (lf 96217938927759) (lf 1144001175226843166) (lf 96217938927759) (lf 96217938927759)) (node (lf 516123) (lf 7969876220142187741192) (lf 516123) (lf 516123)) (lf 7047274567) (lf 92364614426664)) (node (node (lf 10330573028832560988168) (lf 1008898681950863400) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 5839069255) (lf 127556503011396) (lf 5839069255) (lf 5839069255)) (lf 1777849) (lf 123156241842252)) (node (node (lf 31339370061863) (lf 9371810776238875213870) (lf 31339370061863) (lf 31339370061863)) (lf 5436399631) (lf 3375413) (lf 1143993478645448720))) (node (node (node (lf 4764917767) (lf 7896071238244798824472) (lf 4764917767) (lf 4764917767)) (node (lf 1387141674337476644) (lf 963880277192114248) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 104576584825608356753915930) (lf 3539327)) (node (node (lf 9731956873) (lf 9371846796239801221150) (lf 9731956873) (lf 9731956873)) (node (lf 4362592287) (lf 9530507278) (lf 4362592287) (lf 4362592287)) (lf 13282128667113555558440) (lf 864786796906020910)) (node (node (lf 34636696838159) (lf 117653515960364) (lf 34636696838159) (lf 34636696838159)) (node (lf 57729796874311) (lf 15570305128) (lf 57729796874311) (lf 57729796874311)) (lf 1148553160883421374) (lf 684626311150501904)) (node (node (lf 92919941079177) (lf 864791188308672564) (lf 92919941079177) (lf 92919941079177)) (lf 5436416017) (lf 3375425) (lf 79170474967056))) (node (node (node (lf 79791760605864921497911300) (lf 6420223629252828135454) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617327796375) (lf 16509788278) (lf 100617327796375) (lf 100617327796375)) (lf 8523603999) (lf 819738699561877528)) (node (node (lf 47832447000599) (lf 1144006672784916520) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325167) (lf 91270471270436) (lf 17114325167) (lf 17114325167)) (lf 8523735087) (lf 900827140072210486)) (node (node (lf 1466531) (lf 963880277192015916) (lf 1466531) (lf 1466531)) (node (lf 119310502125765) (lf 1044925282094219300) (lf 119310502125765) (lf 119310502125765)) (lf 3522827) (lf 711647911062257680)) (node (node (lf 7181017131) (lf 5637767220) (lf 7181017131) (lf 7181017131)) (lf 12544200349672429731908) (lf 3457359) (lf 7895918115857467949080))) (node (node (node (lf 1171595) (lf 1144001175226777630) (lf 1171595) (lf 1171595)) (node (lf 35737953443865) (lf 738665108900970504) (lf 35737953443865) (lf 35737953443865)) (lf 12987084341976450662480) (lf 900827138461597726)) (node (node (lf 100615985488019) (lf 9371765736944066543656) (lf 100615985488019) (lf 100615985488019)) (node (lf 581699) (lf 11141120038) (lf 581699) (lf 581699)) (lf 13798732086116386390102) (lf 1008911876090257472)) (node (node (lf 127005338443943) (lf 95663149187118) (lf 127005338443943) (lf 127005338443943)) (node (lf 8560262138234951729288) (lf 7969876246530466807864) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 3522847) (lf 1143993478645383184)) (node (node (lf 61026049777679) (lf 900819986133090358) (lf 61026049777679) (lf 61026049777679)) (lf 9076798002144061571222) (lf 3391835) (lf 864774695634173976)))) (node (node (node (node (lf 1597587) (lf 1008889885857579032) (lf 1597587) (lf 1597587)) (node (lf 35737416605713) (lf 105558754033728) (lf 35737416605713) (lf 35737416605713)) (lf 15101272217) (lf 3252619)) (node (node (lf 783705509597364358) (lf 819741999237611550) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 352283) (lf 7969930263337716285448) (lf 352283) (lf 352283)) (lf 7449927719) (lf 1144006675268616232)) (node (node (lf 14563877015) (lf 95661001654316) (lf 14563877015) (lf 14563877015)) (node (lf 127008023044231) (lf 118760544075846) (lf 127008023044231) (lf 127008023044231)) (lf 1007731) (lf 139651063988300)) (node (node (lf 57728185999399) (lf 8265042160611307880494) (lf 57728185999399) (lf 57728185999399)) (lf 7449862215) (lf 3506485) (lf 819734302656217104))) (node (node (node (lf 11208302727) (lf 8265042148516679974936) (lf 11208302727) (lf 11208302727)) (node (lf 65424767508519) (lf 1008923970718318668) (lf 65424767508519) (lf 65424767508519)) (lf 6510321741) (lf 864770297789153296)) (node (node (lf 1204243) (lf 1144001175227039774) (lf 1204243) (lf 1204243)) (node (lf 8523341879) (lf 114359276273686) (lf 8523341879) (lf 8523341879)) (lf 1908967) (lf 95663149309998)) (node (node (lf 10551960982613777399830) (lf 100060658843692) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259986953) (lf 6789149506826970382372) (lf 57729259986953) (lf 57729259986953)) (lf 3293443) (lf 7084234350616960499728)) (node (node (lf 101716168319113) (lf 963870381587218484) (lf 101716168319113) (lf 101716168319113)) (lf 53331750395921) (lf 3522881) (lf 1143993478645710864))) (node (node (node (lf 84122371432583) (lf 7895963155152276619294) (lf 84122371432583) (lf 84122371432583)) (node (lf 9076626847213796245654) (lf 107760730013723) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 17114587351) (lf 83568521404440)) (node (node (lf 47830836371463) (lf 7895990182247599030312) (lf 47830836371463) (lf 47830836371463)) (node (lf 70922862534705) (lf 114360215797796) (lf 70922862534705) (lf 70922862534705)) (lf 139654017630382) (lf 900825489529700416)) (node (node (lf 55528894341157) (lf 123151745384492) (lf 55528894341157) (lf 55528894341157)) (node (lf 128107132035271) (lf 8560118003799113007142) (lf 128107132035271) (lf 128107132035271)) (lf 3522833) (lf 9371657637358869921808)) (node (node (lf 33538393350181) (lf 117653516222516) (lf 33538393350181) (lf 33538393350181)) (lf 1531274456747122756) (lf 3424597) (lf 6420223625954293252120))) (node (node (node (lf 1179786) (lf 7379481342685233922078) (lf 1179786) (lf 1179786)) (node (lf 12416639129) (lf 738665114269679624) (lf 12416639129) (lf 12416639129)) (lf 15101264080) (lf 963857187447791646)) (node (node (lf 118209782210711) (lf 7896071247040891846696) (lf 118209782210711) (lf 118209782210711)) (node (lf 1630403) (lf 13959299120) (lf 1630403) (lf 1630403)) (lf 16577781975) (lf 109956263641155)) (node (node (lf 127005338427527) (lf 7084369475098456277038) (lf 127005338427527) (lf 127005338427527)) (node (lf 7181279307) (lf 7674737355146901635140) (lf 7181279307) (lf 7181279307)) (lf 3375405) (lf 7379481334988652527632)) (node (node (lf 131404458746023) (lf 9371846809433940754486) (lf 131404458746023) (lf 131404458746023)) (lf 53332287348821) (lf 3539291) (lf 1008889885857513496)))) (node (node (node (node (lf 4630814725) (lf 819738700165857304) (lf 4630814725) (lf 4630814725)) (node (lf 3557187603) (lf 963875879145603136) (lf 3557187603) (lf 3557187603)) (lf 761939) (lf 3219847)) (node (node (lf 1187857) (lf 7379562407478526738462) (lf 1187857) (lf 1187857)) (node (lf 1466539) (lf 82472901722126) (lf 1466539) (lf 1466539)) (lf 15638257863) (lf 105564055535660)) (node (node (lf 12416393353) (lf 95663149137964) (lf 12416393353) (lf 12416393353)) (node (lf 8486466154191170060422) (lf 13288603718) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 115457138711704186634747998) (lf 123158389325908)) (node (node (lf 57727649128485) (lf 1008901980485681198) (lf 57727649128485) (lf 57727649128485)) (lf 12322848423588385046542) (lf 3424567) (lf 7379562399781945344016))) (node (node (node (lf 13355835527) (lf 1008889885857775640) (lf 13355835527) (lf 13355835527)) (node (lf 34638307581975) (lf 9371954913417183887446) (lf 34638307581975) (lf 34638307581975)) (lf 794719) (lf 963849490866397200)) (node (node (lf 1728659) (lf 8265105202209998159902) (lf 1728659) (lf 1728659)) (node (lf 12953575607) (lf 7231862349700968775702) (lf 12953575607) (lf 12953575607)) (lf 1908937) (lf 105564055535668)) (node (node (lf 122056462221454) (lf 1144014369366392876) (lf 122056462221454) (lf 122056462221454)) (node (lf 57730333745221) (lf 828752495148138532) (lf 57730333745221) (lf 57730333745221)) (lf 3547567) (lf 8264825971336519286800)) (node (node (lf 1044936279962468516) (lf 105558217064500) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 15101206673) (lf 3375437) (lf 6198817661073102192664))) (node (node (node (lf 110512261243017) (lf 86864908615710) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339772813353) (lf 101164197019656) (lf 31339772813353) (lf 31339772813353)) (lf 1843297) (lf 1144021517937393688)) (node (node (lf 100615582834835) (lf 92364077432872) (lf 100615582834835) (lf 100615582834835)) (node (lf 11806492703664705601584) (lf 11006902308) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 1908945) (lf 107215269232704)) (node (node (lf 11275640994) (lf 139646433132588) (lf 11275640994) (lf 11275640994)) (node (lf 128106595147913) (lf 7969930279830390702118) (lf 128106595147913) (lf 128106595147913)) (lf 3424537) (lf 8264898028930557345808)) (node (node (lf 1351112876781576234) (lf 1144031961552699444) (lf 1351112876781576234) (lf 1351112876781576234)) (lf 65426915254295) (lf 3359063) (lf 756688305382555672))) (node (node (node (lf 2080514063) (lf 8264925058224903012382) (lf 2080514063) (lf 2080514063)) (node (lf 864792845495894168) (lf 8560036922513145774088) (lf 864792845495894168) (lf 864792845495894168)) (lf 106994141370981130044981282) (lf 92369915838504)) (node (node (lf 7896026205551489900678) (lf 900812290088566824) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 55531042086981) (lf 1048624) (lf 55531042086981) (lf 55531042086981)) (lf 140204310192311) (lf 963880277192015939)) (node (node (lf 8486285992611741450374) (lf 7896026214343152943150) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388921925) (lf 891820486949388356) (lf 44535388921925) (lf 44535388921925)) (lf 3506477) (lf 8264925050528321617936)) (node (node (lf 1071952929991475342) (lf 1144014369366573110) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 53332287348761) (lf 3440993) (lf 7084333434206809341976))))))
set_option maxRecDepth 524288 in
private def p19677 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa8261ac01d00a1152e2a5804e800304240004c33870e17142d54497836205721f9c49707e530c62448302985f127c1ab8bd086a30d441844c2d895605fa5d8cbb10605015601980af00de01520dcc1b902b918862488620828f12440cc81469857167412340fd813601545ff800f01f9015624c8031013601540a3460383f2180a60cc02f183130a660382a0984f11ac612c5590bf9301e03881d298070b0c17446218c4218925f0c2d108b6050a5efc60b17f103f611880fc915b2f7c45680cb13e52f7e06780cd11252f66067816697470b3409e4b4d858604f2302c605168e2cdc0c98b3e896b09dc12b44b3896a11e4259431f80720c7a310cbdf0c41189601681e50922051a310c485095d186e13289b88c2b01d400c460988aa050a302c6051686063c59d4605832e06a459a4603894e05fa2fcc5f9169a0c945a545f986720cb45a445f7890a2fe218fc49f063d17d619b8c028be712445f045f1804e301a2dcc3a917b104ce09381328273049c09c415b828a056a183c2ed060d0c4612e8ba28277049c09d4137824e04da09ac1270269059e1778310828f051c0b345258a2a1492290c5150a41147e28a851e8a471454291406d8b7201b22d1c5b90b4515be2dc856e8ac716e42b145578b72155a2d3c6050b4d17be30286028bb718142ed45c78c0a171a2b0c6050ac100162fc80048a6f185429b45c58c2a17122a9c6150aa5164e30d85928ab318842ac454d8c4215322e0c6210b8116a631285a88173189405c459b8c4a166a23fc60908fd10be2fb842e8bdb17c421745ab8be610ba2d4c5ed085d169e2fa842e8ab317bc21742998b560a622a7c5a9053115362d382988173156405c406d8a9e01b229bc54d00d9001629b80049813129418c4bff806230225e8c2f717fd060e0a5818286fb11345e841d3829a074a0bfc14b02fd05f60a5817c85f30be41be4161829205820bdc14b02f50c7e17b831e844b053c11243c985f60f2227fc2cb09fd2ee60228bb898470a7c14e82529843037400c45ad885e0a642d685f497c3064c5f04c1f80722ef62528bbc8b5b18142d545758b5a15d25f0c14703ce2f825e4c0fd001e025a2f1c44117910f9e21785e307cd30760a58183027909360a5824d095205f260dc5fd0bab18842ea4c1985de3062182c2ed060905a60a3816898330f7418843f3828e0fca2f1c5e30c3617c260bc03f06411846242848d095d152e2a58611095d3056308854a9827047c033455b828e156a608c12100cd303e22984748b4b18942d28298981b0b141744c07828e0644603431d85ee127c1af831c9767052c5d9461d89f6095a2c5c11300cd15ce27d83f08ab7059c10d858b0ae5060630e855a80ab078c04b405382960602000c05300020152605c2ed003a0c12604c147093205a2603c1e502cd301630584ae88630b4422d814087e7079c0b343f187e210c41f94bbb808a2eea184c2f50611300e5fc80290c1e01442a4c5f90a91096608d803500cd095e12b829b04b130060578bee86330bdc18c4bff807e0c725d9c045176503fe165852a81f703fc00480fa960b13d45e24a5f94be2ffc56d81a116092ffe0d281ad15a5297e5338a5f0346296a0aec14902b92ff6157844317992fee1dd841308ed15f630a857c8b0316e42c04bf9891e12c25fbc1cb03e9060e16482cd03052fd63e487c504ba1f1a128c2c704a12e760fa8515173918462d6861097e702ec0614bf180de025a5f7c06f00ed2fb60a584a903052fae13c82ea97d3091c5f3c6290b3f186c2cf430b85ea0c2a5f2c27905c92f8e03780948c3f052c25384828c2f026c2a04571809e15c430f85428b1b185c2c64be1895e059c5efc09b0c15162e30e858a8b7b013c2de861d0a81175e30d85d697bb0ab416d430385da0c0a5edc61d0b792be657c8bdb15d2061c56d4bdb833e064c5674af995a22be40c68ae082b305140ac4bd986ea10dc1c14bd788b60b442964bd5876e02a25d0c2c917412f365e6846a89ff115c27f852a97a7049c15a80cb026d2f4609382b9010a04e25e7c46d179b0b7c5e5c6030c0a16d21c5c45317950e161c2842107152f2e162852c8a6b0f9c0dbc5390ad1057e0a481b702bd14ce00285350a652f262368523178f188c2fd455f8c36157a5e2c2cb0a512f0e30f857097830d5c309c49f177917ae30985ea86370bdc18d4bbd85ee0c725ddc2f7177914fe2b7846d0a7e181a2b2cbbb0ac92efe1cf8b9b8a7615aa2e7cb9b0b9d2ef6255831c81f302ec07c45cb8b962eee31285fa86430bdc1904bb9829612ac0c14bb784f209ec3f34bb58c4a172a2ccc53f0b3116ee30f85ba976712ac0c045df8c4a177a29dc53b0b9d15e631085788bcf18142f345398a72178a262c279098a144a5d8c4b10b76187c3064baf853e08125d6c14d029e0a825d1c2ab1745155629d8553015114f629e8554975716c42c8c6210b212ea617c82fb08652e9e1e283d0974b0f141f34ba3843a091a5d0c0e50281026e30e857281330264003809a973f18bc16d85b78a7e16da2c4c53f0b112e765cc8522973718543154b998c56161630a85848b0718942c14b97817600625cac5af172718942b24b918c5a15b6302856c8c4718943114b8f85be0b8e31186250b5d0b8621f846c85030b8c14082e088e3049c22182af026d11be238841d08dd) (ReplayFast.packedGroup 6 0x29b40d18a7e98ab13442944bd787562a0a5a1c38708560f4259ac3c50a6b112429a4a83810202a2537ca6f168631a45414a6f94de06640d28b3494f3112c62a445b9a022f5c22d84a31ab529be537818d14f1354627180c51aa135c625b85129a9f0af42278d4f19412a4e20883f095030ca454941ef95c22a9c0f78afa94ef29dc5404061806a01826b7c3c90865129e22482bd189e03646a7417d894e05f42944d6d8baa15726b5c2c305c935a601b8052849331b41244d67880a04425d2c3fb174935960658246953b113c5e9404182fa2ee40bd804107e129de53b818d1539358e155826505b9358614282d89abf01fc2aa4d5d8b82323266fccdf037908ee11d84270271356e5d484829a8f351c16c4c59889631626acc0eb062a0fc26abc5af1aab2e4c6954d53855e34aa6a8cd171a9f2e4409b423b824e2e4c2c1823b0b4934ce2278d329843038c61045558aaa15aa29ec53d0afd353615c81389a83024c6a04d2780fa0ae46934ba188b62e826a5c44d17a534a65ca82de8987130c6944d49855a0abc43f4d478b5e35165c9837c9793340427a8bc89a87211c06c87d09a83024400c4d3f904a281c066889a8ac315842da4c9b86fa0ae464d423b83e208ec0994d3d975a120a69dc2af0556226a69bc2ad1a6d34e625f84e09a6f0aac4c04d3585ea0bdc1b44d3380fa04e2698cce317a534be5ca82d89793116c1688d010282050c279803b179134b601b817a9a5701fc22681388a5f116c168852e815702041d580aa9a5305ac02f81c4991b0eac6464d27889204e2692c5af05b1348e2db82de9a4305cc0df4d1f81b2112409b4d1d82de06fa68dc17504a5346627c848299ab077c1c38c918b8e15fa62bc4d309052e7615a8c568a6f0ae429b45e38a2a178a2fac3290be918861538c9083070cec3104045808a060a095c3a919a904a62258b9c81eb112407a40b9825202e2036c12b00d9345e2278d16989f0adc6274cf7807233da618c01f186118960c986249a2f0af42904d1582d60942627c447189d03fe22980fe9a270a9410b82d89a23113c5c98623026e08e42904d0f8a6211042354d0d819611c2685c4d517ad14d629a813686f704e41bd80aa9a13112406681369a0f0ffc2374d0588d6340e5e3852097ab0b1c5ea4d0188b60b442954cff8586328a67ec2cf09aa14a267dc44d0a56149c15484c9173604e267cc4f1090508ce14982ab05b208cc0f845f5803a12142fa848f090a2fe400e860d0c1616ec5ed830507f6337209ac44d177e04d20c1c4ab064211640c18140999711141e28ccb07c9051e013814699ef0d646744cf5803e12241824cf3890a0cfc2f94cf184fa06fa091c06300ca048c0df4159803e12240ac4cef8142013a676c485188533ae24283028be312642f845ad82260182098c27700a504be09781310b5933a605980648ae3122400f857102b1339e0c5804e99cb113c09c4ce3972a0b72616c045185933862d882d899bf15f42d943eb89e60faa2fbc3290bed16f62de8cdd8052059a66dc443197d05fe250817e99b30abc16e40f5819a04d2078c0f101ea006266bc1d10401335621b8c8c99a7085402480ac973b072c0408b9c81ef0b2422c80f70281334621e8441144d333e16480e50279333622c80e7027d332e1cf8cc98a761792663c45901ce05025cec20b0576133c5ce4cc5859203cc09e4cc38aae181a660c31306d132fe09c81e18aca11aa0eec1e1050a077265ec441088622a25c4cb8315320cac5c44c7f98fe170a65dc3c507f60f420b6c27d02d906f61528209197105b60b681bc853b0b3c101c4f308ae14aa0ffc203053a07fa65cc1cb03bd32de1e285a8996313546584cb5887230ca611c16b184607f2659c45319630b3c2964caf8c521482656c213193932ae2e2856a9953090c2cd858e82fb12a40be4ca7840e3272652c2c1194709ec1724ca1857a113c2914c9f83ea16241d04c9b993607d264ec2a7043a097c0a982291926078264dc56d0b0d32662c181f4992f324c117442d845a163c2cb85a50bb610b41e84c958b6e1722145c2a5190e16c416d828d0516077c1168c938b2615ea643c5790b22321a648c29303aa08aa647c4d51609071e02c827d0982071a646c375070d322e20b84769913114423a4c8783be0a4c1164c8588a6320e1df84749903108c1e84c7f8bae0f4263ec00508fd31ee158852098f30ea423340438086049263bc41718c931d61bf83cc98e7138c062825698e30dd41c04c6f88a611ca636c59f0ad1129e253817c98d7188c2914c6983162d4a173c2c508a60b9c282852a98cf05941224c65877e11da631c3750741318613d82ea97372e6c1d04c5f88aa2e8262ecb910271316e225837518a93166267852298af113406c830f177e04ea62ac5230b9e0e822d3c5a70c59314e228840b08e5314616082e8989f13ac29045898b121742626c5e70c5909c613882ea97ab05ac0fd454f80860c6a29bc07d041604e45ea837b8aa615aa18fc731010a1caa11fc35f063d03560a282ef0a8615045e1809b17b605645ff816703ae075411f823b01aa153c299837b0a6d2e5e01d8b96989702f41124c4988a614aa623c03f1779180e01e8602988b16942c7822c988712442584c418b4a15dc0ef4c3f88b2050a61ec225054130ee2f083e298730d3c1844c3783a6)) (q (ReplayFast.packedGroup 6 0x4c600683350646019417a85f909be13645c38131015e319434a83ad07362aca2fcc2f5164a0ca45864131801a0cd4191806709020bdc17a8131064a17e45a5818704ee014c5ae41318902003456b818703362d7c0988b7496972d2c0cd8b6e970f2e341928b8694cb306c1e743eb88ae0faa19ac2f514ca38ac19a832714c138ae5328e2b05ee0bd41a08b089c570bdc5314a6585ee0bd45868b1706562992714c2f705ea12fc20c805b06dd2a1e22182b5150d050e166814297b30bdc58f8bd9064e142c5954e2785ee0bd47138b09065e2c3a713c32506762c62540c3431501387617b82f5077a38721f5c2f705f60faa712c2f51615388e21f846a9c430e9469a4bd985ea2c4a1f3c343090a0f9a082c0250209068604d8bdb17b205a2082c01b020a06840284ab588aa11ca1eec3dd156a0f7c58e43dd87ba0f6c55d4c15871e2ab207ec3d9013e03f22d6c1990922029c60a4035806a16b270fc1e7028d387625f83689a6b12fc69a43e78c1a182c30785bb17b615241f34e1b88d217ec5da844a87cf123c00e8c0b1c2e337418183c5088a0dd421c83e69c330e4c2d44c2586ea309270bc025020a30d270aca27099e262a702c4850686302a60ac4af182a38125ffc491004e182c307809b17b615245ff8167019e30d61a18c348a9f0fa42a74c7b8a6231ea709ca5b034a06645674e118a62343c5e58d8e9c1f0abc2218bce9c1b01fc1d88dce9c170b142954e0988aa0b0c0a04e0781962f4c13087128b1700d42c54685864e2c4a341c6850d0e097434140338066018a673c01b19cd38160138191009d340e2208d029c0710d421e8cbb1c03306c2344dff81960ad40f04d9f843a367a6fec25d05b537ee16785288987054c56b427384e6130a0c1c1930305371615a8dc498b30aec62c40d580620352097c127025d03f601d80fc990f0a9c6434df99bf2283c20188289bf3101c200882c98d71104635846a95370ac415682ab13052a3e5478407080623fa547c7e108021f7238dca8f06762a6a380c71b0e020fdc37e471b87fa100438d4df78882110c21e88c0885301f42144df58882110c3ab4df3855e34226eecddd0e8d353603e8d4c96e70b4c1504a8794fe11b2542ca8506522a1a5b8cb7106562dca6f8cdf111fe0fdc4804df188020ff44864def88822f3a681cd0308d931ae63585fa9bdb082c4a54deb8422085c4924de9942a10045114de7801e01da1b8c41906e1379615885e297030d0c5c04ddb886e10d450b4dcb886e10d44cd484d9b96213410c8dda909b21343a14de3880628aa6f0c7b307661eb23d7c437086a1eba6eccdd90f41377e6ef882d07fe287a6efc40307ee20ba682c40314451c2e21b84350e152ce633f82170d0d29f62208d0494e72ce453e818714e52ce60ce8191167137763b98d1f0ef9376e3a282131b95374e1038a6e9b9337246e94b478072019253fc565026d078622181e1026d06560ca8ddb168e06340d28a7e9bb706540d6819714fd2d1e5388199166d06560ca8b470312068453f4b4796ae062c5444195968e2cec0ca8a749bab37446ea484d842e2132568c18915a137663bc82090ecd375e105898a95d707a40f28aea9bab218c43a820b0e99374e4298875040e218a6e8cdd110ba08443a24dd18412085c3a34dcf88860abc6e6c46d0aca04e26e5c85310c608543a644298572336a213c5af084e10a42d24dc99b92213c104884c9b930834109885c997f110c1578cbe8fd3084410b87e89b8f10f41f14dc58892036409d4db180b202d26c5c2b1055e230a6bcc207039607ca6b9c59f0489355e10e8db29a87355c6894d3f9a8634fa6b2c2b51ac9350e6bc8d4298db362c47688e304ba23e222dc2d1175a116a633c2b518d9112e22580811b612f9e15b84eb1ae62f9c633417982f2095a6e1c27d024937060608d41199d324e64981dc973f2e7c6274be981b22fa26bfc2691afd36fe15b8d729b7b16441144d33857634ca115c22b052636226ddc2a3045934561118d149b7325cc12e898099af01dc5f78cd69acb15a42cf8d649b6f22d44368db58396082c6804db383960a9c2a64d65843a09846b24db1899e368268ac2751a2936be29e81de9aa3117421944c5881a1312129c2c702d60af42278d151aa2094a6d6c25d1a5d071613e84c1038936ae13082469b530af46ab4d7d857a35f26d3c21d045535ce2238d729b4b05240a581be9b47104427d85129b430dd41d583a09b3f033c5f44d9d82c206fa6cdc07f01e936665ca8d1e9b2f2f5414f8d149b2b0aac6894be9856e13ac5f48c4e9b270af46954d9189f603b430e8c2d1525363e15582dc9a3f0ad468f4c6d81b211241238c6d026d36362c985689b17362c4dc826913d5362e12f8263138908160b782049b130a940ed4d87854a077a6c2c00700ed360e22782bd026d344615e8d1099cb0af46724d8188320dca6bfcd5705b135f616e8b95153935ee15582d89af3033c06588be9aef132403c81fe98bb328415e844f18b935d60b781fe9ae713ac29240f381e603bc00c4a5d856a34aa11ec2b7089e345c11e813694b7299c52e818d14b5337e66f8d5b854a0b7a389c5690abe0432387c70f0e260062680c2bb0102133c22583ab06ea327a14ccd330ada0a62634c40505fa10ae1e6842b0701042e023810a96a7068c5a94a7f94f6) (q (ReplayFast.packedGroup 6 0x2ac60c883f280030d040004aa988aa18240a0800d80de0032251c4a309052a2e27a80fe950f00b41f94023804633ba53fc03f063529c6252848281472c8c55680a314d11f9621a846a85f3110c53f846880e701cc17c400d801a2e5a079c00d01e51f860068c208e1700346e04707801a350237ec00d1a791bd60068cf88dcb003462b46df801a3462078c00d01e1187e006861e890700342414019801a006236dc45709e6149a34ac303196a0c12346c0bb0226030a32fc25d1b1d18561328d7c8ab700dc0da8c1087d7009c67340638166018a170c3b105c10bee0a981dc85ef003430a41f783ee0bdc48783ff12190bde20183fb122107de3f087e507ee1f8a0ddcddf144228941fd88308027257c20187f8801b07dc00683eb0025025662c8b9106f9005e10c8280802707dc006870b0d2a06ec20c80170bf607dc0068013012a14c417d8b7114e106ee00b85fb0ab607dc0068013012a14c417d8b710dfa10d432f846c802f0bdc34a801303ee003404a86230bf2138c5c9801708e2031454981ba8cdf0514244801f18f9005e2ad82fb002e19ba08cc1190a25156e0fb800d002602542988ab0812b07dc17d86951752005c38380950822117217dc1f7001a1a541f582fb037700342ad86950d1a06ea009c013002e1b7c36d4017802e06ea36fc0130dca0c8c04a83f5150e003421a86df0dea0ecc1c283d70a43175c2e1451f888e14541e2843508ce17ec31185df0a42147c1f1828f1c312a1e20b869483ef07dc34a4a798bf6188c62c4a719c4211b2393c2a30e4d19ae5c9862308e219ac63d472784d60b7238bccbf17fa07a463546f988b2050a374c4530a4d005e00b86a28d8701e4361437b808e0dea361caeb03dd1a8e1de8d388d17032c5434639888218e233eccc308d119ce15e8d088c0b29dc0c581a516c1066e3748ade831b2c5c1cd8aa8831318140c4819b033e061c5ab4189831a06245a9455b888210f43934299824e145415e829889af0b1429444818576133c0408a78865b0cbc1a48a8a802f005c34a42f5859205020fccb37167e0644538418d96a206345b14017802e00340fbc4170659005e0dd8695013e19f400b84db07d6132424084d703c607dc03c808f03f20bd42ad41c580b207122adc2f7162a2bdc57380310932156c0c2818702ba2b5a17ac4410a620ac4291862d0ada1a9467284370ce507de24083eb09ae19f400b84db099202d46d8805b0d460b040fb82f502ba1c2c56b86a50dea1a2c5b3818716b51a8e26d80b51b6219f400b84c902ba2b5c38586f90d4a1b0c34581530d451be608f82e48deb2acc36d46a58a62379233ec4db0dea197c5c3848107d6135c166867d002e132417486a505621be237ac6f50cbf0ea432f46f58cfa005c26d84c9170e1bd415e86f98e1631aa37ac3a90ce519f600b853100261a9232fc3ad0df1005e0dd83eb0e2e136c26c801317b20fac00b865f0cfa10fc5d484590d1a030a32fc3eb0dea10dc585844305ee0bd41b48419081a197c56a872697b30fac1d4871696172c2c3834bc7874a11b25c6c07918b9050e0478142970f0fd469a4b75855a0b7a5b8c441088619f2590c55502712c2e71382f705ea2c2c58a832916412ac617a8ab116252dbe1628ca28e030cdc54643eb87d606ea348c3c518490fae34a869108220faa348c43f0d1b38a43808161038e1a3434886f9086e2dae1d48b6982562d7e2348a858b8a1802348c0950a1e142c0908a5f061e1a42346c2f7162e143c285812114be2c645318a850d192d76187839c95ab0ffc3598df284030b3c1004a8997960b7238fc3a908d91c3e1de805b01691c0e16882028d9f1acc1be46c581023682359c56508d11a961d486de8d0b0df41ba808507522e6a009c01318a201dc17482eb1806303415482bf04b6143c04a8e1d0d4a1acc38386cf0d8a19bc15381cb0a2a08740938c4485f70bdc17d841108b21a12006c00d0d2b005c06141a382a6084c59f400d801a02543818e290375003638f8017001a0bd400984190a1e142c381870f02c20bf40dd81c7161e2b5458081a30d29299e5338b7115112d2e2d88d129607072c0428c9a840313541004a8585ee0bd419b83431611299e542833706862db2195c32b14cd141e28381c295df17040954ab185ee2c7c5ec8329165d1bc615d8c6a8dd329ac0c58aee8cd7031427183f08c730edc23645f9888231ea1f6cbc708cd0cd6023836e865b11dc1df81bb802601da04ac095066a0c8c630800d17d6019a098c2c3187d02560dd8131012a1bc420086e4812b17e40dd86e9037617e4581813106660c9c196833506460bdc00682f505f6004c1f683bf00ca018c31c80e70cd6025403f84c115612c0e22886e9861e1ba2342c0e707d917e619684df05ea0bdc5848131067e2c0a196c13116960bdc2fc8131065a38922fcc2f5161106ee0dd85f90d092c0e17b8b18837704c419a82f70d0a06ec5818327067e2c62581c2f705ea2c3c1998b088d0b2c0c09882f7163e0bd43424b0382620bdc5ae8b0305ea0c9c5804b5d85ae0bd45ae832715e52d7617b8af496970bdc1938339162917e600683350646304a098c131098217e2592c2cd198d2ace36f82fd0dc904c60ae81308bf30bd458685f906522c922fcc2f7162d04c617b8b17064604c4006833519d20bd45b5832516d1) (ReplayFast.packedGroup 6 0x2cc416b84df00022bf40d88add030a06d45348b23006a00a40f4821a80db0c2c5888001036a29a400e81b3160e2bf40d88add030a052c0118105034100d65918a69014e2bf2000c4a1029600041ec803514d20d9c01b8d69047e2ca40bf82c707ba02ec127801903a20a8201ac035092e2b7201ac4df164613645988391005313645988aad17de2bf404f806c800314341858b11160e00d45348001005201bc59180a3067a078c05a875a80df00a45568001016e0352014c0010052137c59140298c062cc41c680d4800300d45348b0702960c2c588832300522c741ad835717662ca4591823103c604240378afd014e00040068541157604940c08025154a036a037c30b162229a40848b23014600042a385eb166611942044029806a29a40148b0703c601bc301849715fa2cc456e849504722c8c0588bee80df2ab40af803514d20c8c58383a506c22ca41858b11003a2934527839507322bf405081a70002150c2a085bb17b6057466e8add08f233d41e58694806b052c01b817f00de162c05d803506ca0d7c00c80891646305458e406f806e05fc2508d69058e052c12a8223003206e41b2835f16462c741c7806f155906e60dc8add06ce2ca41858b1101aa0c3419383f11202272c0a9894e83c7069c57e41a195760034556419d83562bf20c3c05115d9057e60a8b22828f2eec576412382be2c1a06acbbb163902de26e839b1661014657e803180a229a40188b1d016e2c441a98308816f02dc5568051180229a205bc031163a0144534803902a2058c01680b7013e0294591835905062cc45e08b2d024633cc59440b780a229a40188b1d007202dc5918183063a2cb205bc05114d2079403c8031163a058c1ac8283016607fc3bb877905fa1dea04bc283166101460188b1d01aa2c440a38b2d00a20cf45918c2f012e2ab2028c147165a03545888031163a025c5568c2f164602dc02840978142025a0a3c0d51622122400d8027068617cc2d68b3109b62c8a06ac01b004e00c458e818701aa2cb42438491028e0fcc3128b31155a311c191834d0b5a2c8a0a3c09b06f20c8c18440d580620d4458e409783ca025c59684d909be2cc4591833d07d5025e0c384910686051c04d83788077142c5944031806200ec591403180620e34028c4d9166100ee26f8031965a121c028803b14d2006c2d68031164500ee0a2803a80a32cb4197803b96462cb40a8816300620c8c19b833314d22ca40598d85024500c624384990062061c5268a4f033a29a400d8379013617c40a38aad03c602c4037809700762aec0d080d500a10de62438c04833b121c0c3805597be026c02a8625155905161c78c01155902de05383ea80db067400d8145155a01bc5268a4f029600f400c800d016e02fc1858abb16220094176833d0912013c2b8838d0a86075458e85bb0a66302c618837900da184c24f843906b60fbc594843b079610ba1f5c3eb0c2e29ea543c185035e2bf45768c01150e2ab2555cc1915752aa6083800d15752a9605b80c28d87082436141ad835a385a540c33b15011a0e35e8682951309846cf4537888614da53dc027156103b613b80ec8ab72eb4554436786ce156a141c359183d03560c380d484670a0c11946c3855a337a34ec2771b45174610b8da91ab5080e162820287430ab420e84210742327c2e882851a451a6e544846a8cc735142fd463382962d1434f8ae10cfe2ce410686330d32296c54186630d561a6c0a681fb058e098c34e41fb96ca33620a6c14b029a07f40fd84c9171907be10e8be883cf1b0c0f78aab03ce2a920fcc14b029207e40c3819d14f531a61578dad1a3d004604f801095c7097410e8dba9507052c0a68ae28dc30ec454146d78dc2100436b46cb856231a235ec6cb0d7e098c35e4c698a6237ba59ccb390432085434f4c6789b607fa62ec2771b2107861fb81e095c70b3c5714c5788a632c25b2c5af1726188c5634ae195c2305a5a8c20905b12b1e6728d771941296e0a5814d059a296a34dc2a3054a1a6a561c4410a452ace20187e4846b2b1c11a8ab3158508d6120823516a12b1e5b28235158d31162c8822c968b005463080c295d3054c1038b4495b7110c6a64a5b811e07ea0c5ce1314b62ba40c58ada95c309f45704c3f89d6319a612c3bb1a712ea62758ba898431124066852c9837305c63b8010982f00540614bd9824e11345ec404b8096359a008c01100ed1b2e12f82690d9503b6076861c97b30dd46194ae189823692568cad115c12bc61578d4295c713540fe4ae1829605245698ae3030e2bc2568c14b02922b445704ba9843a36aa24fc49f182d2e5e1d4874e8937120c538849b06d12e466718136970f0abc1088d291a991826166860896e30df41048d2e96cf34ac1d88d5e96c710dc1db8e0e96c303341ff81e096b708445414b57859a023c09e4b5585fa10e41eb4b53887231a259fc20917b92cde20b8c6e962f31d42d445659b2615941704b1587fe11aa585c43d0fc913f627e848295ef14c439345bd997616f46844a7d8a6229f2575c3f7078a11a4573cc1b07a12b5e2298e0a9597133c2f14ac185fa0e02389c4570a4d14b6157852b8e2604da187c30f1595128e229852b094614b253ec2b114f916f62eb85688473006c05383310b7908d611c823516a92ace5638237158113ee27d80ed1525)))) (q (q (ReplayFast.packedGroup 6 0xc2c6c2831b16f1053e33d872117f61c140a783f918a61c920a7c721087204bc0938bfb05da0bcc1788309079a294c2e9844d0b5104be1fa814f081605fc39281670cf60514097418389c60f8a0c0c0b7187505fe00c850309a21ba20b5c4d10031059e22a8417018601cc052414f829e105c00f841717f60bb401c86430cca09ac184850f160105665208c32829f1454227816707ea053c0ac4167824e0fd417682f305e210e40afc5a902b7174c1e64159882e195a0a7c14508161c620a6c2f10da61adc0428b9d0297314c38c41498702051e29083cc828b112407981b71be504be20b865c824702dc2f083e48243115423a411d85de0bc42268bbf0271042617782f107560e7a082c44901e617a42b780630552342207ec2ed01e103ce17982ef019a0f92078c3d3083e0f5a06dc081055a0ec421f83a1179e0b841428c990bf50356163816b03fa07ec14f825b04a5028e0518421090102ae10780aa816f0bc41798558816b0b1c61140af924a14c448d40a78182017a052c0bf0865028e15d83b11595028621b863881370a94365401d978a007204bc29b175d024e58d83db164d024620b8ab4803b14bc38980fa8017002c00e400d80160032044c00b14e101be00584fc80db002c24d40638016128a02fc00b05ed017600580f280ab002c3f0405180161c2a027c00b0e0d011600586f48077002c372403580161b7a013c00b01e100660058482802b002c00c4011899e2c0a005c011168a00ec31a8045002a002c02d80c280172d1401d869f008a009c0c2814b0016053c0a48c130b161afc0a98035040e1abc12886bd15a500ee0278c1b007600d2027c045023e305a01dc027042600ea022c0270292052c0228a6f0a1a2b42022cc1b0076009c1098b450296052437686bf02a6013c0c78191032607e40228a74809f009c0a5814914da069c0d581f91676011628884bf0dae29ca01dcb45004e1a7c31986a9041a14c434c8a830d5500de1dd8476806b2b440134031886e00be15186ca804f2b8401a8031005e2bfc0088631006a1a1c0188037004e00e622a8c82806f116c018403580620b0c5d6403180622d1434340318cc2052c16a8031006e00e434b80350c66082434081fb029a0b1c3414039806200d4319820915061a0201bc2a50cfd00d657f80318cc20abc16a8bad0cfe0a9460d8027059e0b2c34082090d06351a017c67f0d0e2ce4104863114b61a02016c16501962a82014c2a318d1009e34985310d2d00963028a77167a06645a740238c462e4c227813718e6345a00ec093012200640798d14800300741858b1100022cb419f8b29068629a4090801d06460c2c5888001165a0cec5918329163a0d0c534803900c5007600e8afc803f379c061401d804e2bb4017801f14d20c2c588801d0052183c2a48023155a00f4016800100622c8c1b68373014e12ac0124031874a009c576802f003e29a41858b11003a00a4307854900462ab401e8001165a18342dd8ceb1c0a182c5ed814b005a293452783bd09b62cc42468031163a2f8c0068044806310e466e839707260f146194025809e009419083e9157500a6017800109662cb2013c30b162200bc0008b2d090a310c00f8a6906162c4400e8001165a12142d68b23005a00a458e8355165200c456e8149004e00bc305860f013615243128c3515522ab2014c01f14d2009c0008b2d09220c2c588801d005e00b45268a4f061a17d41b780290c16183c5ff83e701362f6c2a48abb160e189466e804f023a03f4556402980022cb40178034803f2bf400f8aed006200a200fc001165a007c246861f1661007e017802d06162c440008b2d090a12bc01d8b23003e0d740a28b1c803f0c2c588802f00022cb400f8485095e00ec5918bb106fe18342dd830508722f0c01b8afd005a293c5948369079612ac0b08add02b2056c3468c0103ae075455d8aad183a0294028805b00be047c3a18b07044e04ba028c4ab0186379c02e8bb3185a0b1c37e403b8c162f6c016836306b22ca458e8c190d1a2aea00fc30b1622007c56e81af02b900be0008b2d00aa06140ae402d80022cb40168a69033a00bc57e860f0a92182c04d803b163a0c2c588802d14d200740008b2d00462ab46238bd1166212ac70f8aec807700ec1858b11005a29a40008b2d0bea143c594403b960e0c2c588802d14d200045968a4d149e00bc307803b163a15240d68abb0a9e144a017c30b16220004596848517f212c40178b1c807717d41f3402f80022cb42488146805b01b40168aed006e3044028803b163a00b4576868d035e2b7455d802f00022cb4247830b1622007c2428a4d149e17dc306860b0b762f6c6188cf502ce0dd41e284451802305434a406d80a20004596803b163a123c1858b11165217dc305868d17b62aaa028c001165a014402acadd033e2bf2028c001165a2bf40d481228077051c016c001165a00b40c98afc805b0004596830b1622121457e802d00aa2c72016cafd005a2ab4028803a805b0c2c5888001165a12140c1802d164617cc04b405180a22b740008b2d06162c446238b310c22182c04d8a8680770004596830b16222d1c67b80af16462bf40c18aac806b0c2c6768b1080030004014c16115b900060c3830b162200040da8a6900520d0401d4029800206cc5838afd00da15142c684d91666) (ReplayFast.packedGroup 6 0x68402a8721169a1b4c28a86e309d614c409141a985da0bcc17783cf0ba617642ef85c51b8e06a42dc867083530304176845b034206a427585b90da106a617685b90e29051606080fd05da0bcc177871d0cf20f3c22d81a10ba61ca436a85df088e13ac1f140ff81fa051407f871c834f069c0d48145886a05120d4c1a90b7e174c0d541ad875211a20d5c2ed05e60bc41e783890e1106a6224812705e60bc42d482ed05de290c5238c391495069e224812701fa0bb417982f10e3a1c441858439079e174c52185a8833f022c0cf41a1999e05640cfc087002906761e783b11c0106466aa85fa809f0b34027813c8307085c014415f99fe19d20adc2ed05e60bc421a815e81e703f4079865b02b610d432b415b81fa196c17782f302b6138c6e385e10baa0bb41e6865682b703f432d843d05da0bcc17782f10306371c2f0815b0cba14542ac830b14a9060e0c1819102b619720c8c0fd0cb610f428a82ed05e60bc432b83cd0ba616a41858a56830703f432d815b0cba14c4275865104e2193a0adc0fd0cb610f417982ef08b6190c0ad82cb0322193a0adc0fd0cb614a4264815b01fa196c1d4865482b70bbc178839d0b9611a20acc08b1989052e17982f1024e309a091c43d05e60bbc6e3814b0a720a3c657412185e60bc423581830bf60a2414385a881e70f640ac843d024603cc066815b0dc6031417982f10cea048421887210a2a14c40a28c2683070bcc178869b051e0a44613415b819a060a091c15901e6048c0ad8183980619d20adc15b01e6060c0ac41998466091a0c1c6e305de0bcc21e83e50bd2158c08682ed05ae0c2c579415b81e6056417782f3087a0f9429c85ff08d6051621b870882470bbc179843d07ca17a42b1856f024e051409b8291024610dc09b82a90dba043412d82e482b303cc07e871c81e703cc0ac843902b505661ec812102b1056e0ad80fd0e21056e079815b07b204820adc43502b30bb4179815a824303f417682ef149229140908a40829b2d7c1c141058a620b72079c0f3020904861a7841a820b0bb41798105086a04841e785d90b8a1c5417682f10711048621a843d05da0bcc22d83cd0baa17f423483a90ce1041607e872908b619e2079c0fd05e60bc40938449019a03cc2f485390ade04dc14885ed086a03fe21c871081fb03fc62980fd020a1c940a68ad7023b0b140c1410582b203f4082811d02421c540c9c2ed05e60bc40c9412182b2041409080fe83071424172415981fa04745fd83f5029a0fe46378704829b03f46298c6f0e4904861c5814d15ad03f607e8121088e1454082811d17f60bb417982f10612060c1fc81590ded060e07f8447023a0bb417982ef05e20f342e985d90bbe067c2e283e5024e0e040628e090ce103f60908183023a10e422380ff05de0bc46018c5101fa19c435a85d3010a133c5da83a28307047421c8bfb07f21bda090c51501fe0474629819d024210e4386412f8baa03c2090cc5301fe300c33b8127020a0bb417982f10b5617141c1870c820b0e94090847508aa11dc1fa811d0872107462982ed01e2174c2ef870d0ce203cc0824121874a314c5fd81210dfe060c097870483070b9c07f4121874a303c09083a70e2904861d28121025f11d422a843b08ee0fd407f811d05da0bcc1778271079e174c2ef819f07c6049c27586668243314c1d3870c820b322c32a40ff825e060c33480ff074a048207fc12f01fe1bcc62986e7020a19440c1866918be1b3408e8bfb0db20fe417982ef088e13ac1f185390c5236fc2f2853b05e20e7c26780790c121ac20c1c12f024e314c37380ff0de604745fd86d907f20bb4179818302b7067c0ad4183823a04bc0cc40ff825e06843348c0f074a047462986e717f61b641fc80ff010a1ac41678cb31892053626484e3029903fe629812f0dce06843348449181e0e9408e8bfb0db20fe417982ef05e20e7c5ce85cd0d9a14e40c180fe834304bc60783a5023a314c3738bfb0db20fe417782f108622f8406280791995067e17982f10a2a111c2d44105823a314c09786e717f61b641fc82ed05e604142f085d5079e066621c86dc820b314c09786e7020a1bcc223811d17f61b641fc82f305de03cc1f28669018a033c22a8198820b04bc082866903030b442ad4105823a314c09786e717f61b641fc8104823b04bc08e86e2829b0bcc17782f1088a0e7466483e282970bcc1778180823b04741738720823b04bc3718c030cea2fec08e8c8b074a328c138814d0df5047608e814b0cae033415e819d08ee09c41fa80f30da617a42d18ba90d8d04761d282bd023a0efc31e419d98a6111c2278c030ced0536160814c83330bd43664193887205220a7cca107223392091c2f305de048a097c14f18ee04bc0a7419181b2347c0db83e4825f04bc32a819107ea31920c8c3bf191204bc01c870d028a19c20a7c12f029e0fd420b840b0caa1c340a281670ce1061e2b3818682ff0f7c68b414f956a04bc31d812f17f61bdc09783af02fe19c2097c14f025e31ba0c3cd930c8505fe157811c829f053c22a812f08e5053e0a7817f032219d45fd86fb056204bc63281868323145417882f30322049c21c844f0b5216fc09782ed08ee0e941c0419197f619b41fc8c530ced063e2b38d92830f18f41da811d80fe04720bfc12f17f60bb41778c6518a6)) (q (ReplayFast.packedGroup 6 0x251c22d88a514322fbc03b853700e208044c5410f809209b408742379196085c47b41fb895214020d3c1a7124208444a341b5856206d2002c00503f508ce03f808110f906ce26481b283330abc13280cb026615ac2b48b930b0a167c2d78198836f0eac03f81b6846334cc2b5853b0895088e5c981f583ea21aa10dcd2b1181083e15882ab141107f615882af1181000e001866e83f7000c23f4005800600120fcc2af055a21f20facd9312c5075e22681d683c72f5c43e41d79a9a2f4c4bf41b986fa262a0dbc55519c906d615689aa836735840fa41b1842e026a0d7c44b0b9e3162051c3b1014506ae1328d308353085c1d8809a834f085c6eb419781960be20c3c4cf0752316a09fc4f10dd100b60cb877d0ed604fc3d2802d030e2a2c3cc878b033b097410e82a30556082416c85b10b2236ea0cbc02d18ae061e3dd802d0ed604fc3d2878b056214540b380190ea61ed425b87b1024e056c3be84d3030e1e6412e821d03260dd421c802d09c230941d28ac10f55064e15285bf0b8617242d285930b6e188416c418789a612dc016803502ea12b40b5c1ff184a29fa0adc209002104fe1388c610e7a1e646018c510ea603ec04c877d0196021454f402d8ed604fc3dd845b0ea600b43d282af054a03fc3c58799008a097467e8b710ef900b609f87bb0f72116c3a98443005904fe09f87b90a621e940ad816a830333fc5f78bf31699056e3dc813f0a621e940ad87b90f6205f622083a906ea0df404284cf173500b61628b6f18062f9439e87530eba06043be8099010a09c43cc80fb02fa00b20c0cc030ea62dbc39e84d519fa2c143c584e30f3235945e9416782ce2ad209fc13f0ea6061c3dc819303021eea0c9c13f0ea6061c3dc855b059a1df460187a5031e1daa0c3c13f0ea6116c3dd8187086a1ed20c3c13f0ea6061c3d2876b031e1df416687b107521a942648cd6831f0ac41528c5904122e3a0c3c13f02d7300c3a941698752053626786a4827f1dac0a687a5027e057c361877c82bf011467e415b98a21df20a6cc0d027d052e04c8aae827f1eec09f80950ef9050615e8515024e2e4c311823d0b4904fe3dd8aff0f161dac1538c510f4a084c3ae813f0f3209740fd816f003104fe22782bd04ea035412984c9053e148c5ea862d00f215b46724131886e1c7a090c3a508d103fe0b58b0481fb13dc00c405d83a2017205bc0f30031000e07e80030e3a0bb417982f10e2203fc1c4852107a9010e1358af08007000c0ad8043024203fc09f8407080604c42208515029605040068675024e02dc0c7414b82961bea09fc1310cae1004329813f0c8600340a0814b8a62067209fc657086a110428a812d024e02dc0c341318262100c0a541318cae0ffc38c41218006056c0218441027e04c40af83f7088233fc0908531029a1c320afc44102d214c4090819702bd05a6220814d0e1104fe001815b088204fc18482ed1482064a09fc1a702d1010e0ad8003008604fa0cec2ed05de0064185831316fd04fe09f819d02831b8c2018650827f31441388beb027e100c36386d30d4e1a3c65386b6827f192c326864f0c8e329c322404380060fd40d48141027e0484053827b00ae010c0b44141835206ac0a086368357000c1fa82ed05de029c185805701d6049413e827b0d12057437186c10d4210040a986d9062a2d220d4c15b033b14c4176830b1625056e00182ed05de0674390840107ee1c14392815b034f0c4c00c419d800605a40ce819f81121b6a0cec43f08b604c60988197824e064e18582ed05e60bc45218b1308c611942d48c330ba61c2417682f3086a0f520b4c2ed05de056e1858b08829b0bb41788437076e0e0c542846c82970fdc32c413f8c7e0fdc31e41318cee0fdc33a41218dce0fdc37140e9999a03040cf402788b2067c013813e8007000c09880e90242053433b814b0e19053607481210262000c220851505da1c64185815b14ae2944298850f1ad61b9a090c00302620484006814d0cea110428a82ed05e610d433283cd02b6177414382950b3208b412d82ea829b052c09384410a2a056c384414b824e110428a82ed05e60bc421b85a90b7e0e22091ca8508cd04860018131024204c436e83a902461b8a0a0c27b02890486298844101d2053429884410a2a050436380ff0296048433a825d01ee1b4a0a0c2ed05e605020a6c2ed05e61c640a0c43514ca1f92098c0e901fa1c8c098814d0cb603f4364826b04c20504377414d8262051e12d81458032104427b8d70828309c436a413185da0c2c580850f1619003622c8131058600340a0402780ea009a084c2ab0d35000e074800281b7132410880da8007042438a81090e1a0c2c0014123886e0bb4178838105da0bcc0a3400388fa0bb4001847b05de13cc36d80890c3e13645be8b7916b22dec277850f0c322db42ba8237032e05a2084c0fd05da0bcc178801901fe04241e685d90b8a0e041d4872301e61ca2084c7190e4203ce26886da81d303f407980e90c8203fc07e871105e60bbc0918bb50bbe111408483e500f201fc04080c50cf22e8c35d41238ba603f417682f3079e1c72074c0f3024603a421e82ed05e603fc0ce8708824703cc074843d05da0bc41db8437029903a631d83a9032618f206fc0df01d2017a079c0f3034e01d406080ff028a06a433a845b033e) (q (ReplayFast.packedGroup 6 0x11a2064c34f0192042c22181371bb6285c20186ce826f0d3c064810b026e05f450e843708860df45c985fb1a0a11a209bc10b05720d3c06484ff1bb604dc4f28197142d04de279845705e5042e1a780c9114210dc05b8cbd1146100c23485fd0bfe17542af8301113e0c2c00c840d097e0c4c27b83f106de031408540c98f9220ac064817d1065032622b87c909e60bca063c0c7029a02dc0648dcb026e0abc221846d0bfa181c2e085d50b6e1c9c4ba896d0d4a13244b789171ab6085c5a982890d4625aa09bc2af0886200c21b846d0bf6181c5c985b7026e03143fd82a3046e33643fe825b04d218743eb817300310326063814d016e0d3c43c87c3110210dc158844108da181c2db872710e1031e0a687ff069e21d405b898f057a32f44c3843708da17ec5c98137018e03242fe85d50b82340c2f18493051e1ab44c4840307a20f1c21b808309960014638414d816e0d3c0a68201012a08ca0a6c24302d202dc1a782cf029a22f4201846f0c0e16dc1aa886e848702dc1a782ff04850c0645182fd07ad0bfe21b88a1012a2872121c0b704860d3c65e866308d9001618082ff0009090e1a780b7197a11b42fd862318b222a20b4c0b7069e090c0b4843706c61f2a0b4c2cf0f9605a43e94363812a2102121c0b7069e090a1b0c82b17a627921afc23908d90d761be889085e30ae4178435b886e0c7621a883a85070a946b14013886e0ab421f835b00260a940e58209050636bc1a942838f1e0a0c135831d08d1004e156876f002624cc108846904d60a8c18ec31d0c0d0d6e1ab8aef0aa10d662348cc306a50d56156835486af1d041a987f886ab08246ad435384162f5a1a8c2a5167d0d3e013801e869b0fb462c424390561ffc3e48187106507ae0f58242804f116403980a5004d0d2e15381de867f37b44c7433b87521e8219bc2b7066d09362678772832f100c0cb424b985a093412583f0865f0c4c25d832e866f0aec3b943338aba157c2ea85ff190211a2197c4f7095909ee21f8c6280c3018413d432b86160da2194cbb917da0fc2193c50f05d50c8e22186b315b50c86402840110010c762db82d881db1a7425f80ec860b0d2c19f8a8c85ef101c17c42f58b32181a179c375010a33ea178c085051d0bbe4f389e505fa278a176c07f010221d2172c2ab055a1dca170c79307661e5216bc2b105562272168c43f06ea0ea41cf42cf810a373a165c21116e90b0662e84c10d390a7e1088bcc8233104408c8a9283af0edc0eb429b85360a7c194832a853f2c641a18a6285372c24587833714c10a561be87748523021465f428f88863732144c2b10ee22bdc39840ed89f62eec0764287856217ec3038d110b6e0412142cbcb0e3d0a0e3a084030f6d09ee185836e84ab0ac457b425397122a043808b7684a30ee41db8a2c849f101c2018a30847f099413589ba846f0a8c32f401581d60052100c43504010646221819108d908ce21a84371161086e2078d58840310dc51a40e182ca090a00ac0e1002907f618a836a83eb0ea43d94187857202140c3419f89e6067c54941dd8576061a091c1230255075e221853f15b506ce0188c61003d069e26984e082d701cc6a841338012030a05ec84900c7100c51e4043801e02f461b403180c600c40168019096e010c0d3821909a608dc0b78d9d02d61414256404382ce00b40998043082e2fbc23b8bfb1b0a136c18d8afb15ea0e6c553404383ae010c41e81b70f9d010e0fe81dd0366010c0db89d0836707f40fa81b3125d0776459886b111622e41ba83ab04d610e41c38c951a25075e0eb884882672cdc0994063806200b450c8167143e229421c8c8d00fe16fc5c98d2b19ca0aa40318a268267315c02281330dd21f3c3fa880709922c0a0ebc1fd0436277c0d9cb93054609ac692413383f208cc2298a8b033204cc15182d90b5e16c45c9859103ae2b8c44c4133833225c44458133136d0666132826b136d0546166855a82670ab40658199026615ac5c984e30b0a16bc0d98526806300c4512802d146e0eac0a888bf055e113403f8961042e2c820a8c9dd03ba26a44b0821708b628fc15882a3003228ec21c8c8d0b9216dc2c082d902a209ac42341dd87560844156808103ba28fc22d88bf089a2c820eecdb512c1054625b81dd05f6054448881e382de33c2054c21716cd00c6018802d040214c405481e3047e085c0af81fd16ce230211fc15f12c5078e1d881a7046607e411f81e308862c820f1c8b310fa078c29e81bc847f07e44b1892110d624bc07f837d054636b449d4223886e1004102c2fd08d22a141c240a9805a116c51c8963076e085c152801913be04ac2e485570b022f5c05481df05f626ac03c81c912260b342698204840300b450c8201114a110c095807f0b7e2e4c5da8d9314ba368451389e909922c12100ca19005a251c1db845b144e33441008bef00ee333c0388db51896262c16682a08403287c21b8ddf08d217f42e085d5168500c6100823f056200b40188223086e25542e888b284470ec428d82e104a217ec10b8222806300b41d8824f034e00c411e809a84a3026c018423f840200b411f802d003208f4269824f04a238344604251808a37ea127c01909a60b3466b423f834e2bfa11ec435086e28ca018c955006224ba100c201144e00b450c80a104732bbc2fe4201805a) (ReplayFast.packedGroup 6 0xccc02541c9801a031c17b829d143a14546ed8a17137e250c20182a70732279415b826101fa0874450842d059a072462582a0873300341cbc38f003d06ae0d5801e87230e445e6439385620aac4ff43918d3609941cb41ab801a0a740d5430184de09ac46f41ab818e0e4c00686f907360e4400c84d3072a0d8c35181ab060211041cc84350d3506ae1cd88b713fe110c0d5436384d60d8a1cdc2b1055e22da1ccc9f90c2a22c21cbc795042e24da1cac2a5054624aa1c9c01f05ee031c0068393001a031c17b8443071e0d845c985fb1566285a1c9c6f911410d8e13289b2851b03f44ff424f82a6076a0fac1f505fd031e063801e840b098408641219aba17f2082c2a505461d82063c0c708b2050c00640c7801a048406382f70f9204142988204820b048406382f70f9210dc00681050e561f041db82170136081614e87d2825f0a942368bcf0bfa0a342bc8d86820b003414e8121018e0bdc082800c80830104571410587521f4c22087c9086e11b430385b70f820a94082838f17e9031e006829d003e04840638443086e00341d488450032134c3518363049e04ba063c3930a62110c09082f7018e20b400684370032134c35188291bf20812097c469025e17f21c9c01f05ee110c0908437001a0e4c41982af075211b4147860700f216dc3fc8d5b04261f9c1b3801887270ea400682bd086e178c14784c90d4601e40ff8bbb07362c7a1c5c7570a621d32054c2af01510d9e2698d7486431d8c298876e8243048400f4279876e2e5a090c00d053a08e419082f7086e0034090838f0032134c25b86a309c20e9421f83670a6209e423443679122228c4428863113e098410e82a705fa08b463883578b8e165a090c00d086e110c1ab85310032134c25b86a309c2093c09043578886003421b801909a612dc35184e11bf2048219dc3bd09a60d5a190c321065505de0bb81fe86430c841c88367001a0a7430385b705ae1c9c1c582a5111e220c132810486430c8417b833b00190c861c882f706ce17f42c8889110c622141308320872300341c7c01909a612dc0ba81ff071b02c4270438b90de095442f436788860bdc21b800d06ce0abc00c84d3096e1a8c27083a508da373c2fd85fd0c0e01e45c985c10b6e07fc5e9872702ea26c44da836d85fa31c21b3c29d088610dc00c84d3096e1a8c2708df9074a37fc23585fb0bfa2e4c31185c10baa0d9c563817513ce2d4c4f1436794462d4c50a433b853a32f40984321843a0a9c11642f798a20032101c3a905f103f622180c880c30acc0b28d7880831654009c5c50255003600982030082004c0068803134211044cd896d0806300c13888791c0e25ea006c013008200344058975134e100c60182711102260c2218e06801b004c020844101fa0ea40068805003212dc27b822300c22002006c013003212dc27b800d00c3103418984c500c10036009800d00820ea42208437064211a42fd85fd172617042ea8367153a09c419d8b5312f103f600980fd00820db4190801905ee136c17584f70a1e000428e8b2687070854669853d05f50d661db843f06b10e06655812a86ff110c34243798fe224dc4a980c912550da61b4856706f90bde00c80c305d612dc27b80090a1e2fcc2708bbd07e10b0e1538261043a072c21641e787660bda030c06107e1010600f801305d20afc16182eb17d6030c1b6850f0a0a003c00480bb008202741f88bbd03cd0dce1d983b70ec90db6206806c86d30aec28a8d56869f057457c42798fa6101c45740fd80260d3c1b483f504e203f454780410032057425b8af881fb130413c80fd0a250da61b2801286cf21dc3e18b5310f50d961938b2a86430c8420384031325093e1278839080221121b1c83905fa21121abc4b909c10d3e206806d003d0cee43d8a9d12f901b61de86a3061601b219ac80b06fa1f4a195c43f02610c062038de285ff0ec419d425184a23782082c2b102090b4621e82d08497092c020427b875209ea179c3f7161504de15b813685af0abc16b42d1886a2baa167c2af17210a261fb851e84871104335414d87fe380a09bc0cf175104462248ad4802704440098137029a090c23084650a620eb441a8a2d0e0613fc45589ef1c0e2722121c111002604dc0a683ad087e20d44c8824311560df45c985fb156628aa121c9910e0628b40c7894c826f004c1d2813683eb14c40f9c3b103e907c61d8873883d70ea41d68a0c832f0ae40938a9d0196087413085670ad2353c2a6859f03d505a60f9839103e105360098111074a0eb45068137881a12fc00c830b198104461d480128193100c70340c7875220aa009c0c7019214c4009834f016e22044d0880b088610dc4d3840308d217f42ff85c10baa157c00c830b096e25d45a9826b13320444206831306690326009834f130e1ffc43a8443086e03244c782bd1312100c17c8469018a032c2fe89770b82175400c8b53130a10341898572819313fc4bb82b501960be420189888027031c1a780c90a6202dc0a681370a6205a412784bf080628d41fa837d010a15ac29d82d1061a0cac1de8012826f02dc0a68201026d05a62988845040204dc2008839097e0fd4420837d010a15ac2a9853b05a20c3419583bd06ad053645b87d3086e22f4201810b055a181c2db888f10de09ac1518b50826f110c367410b887e))))) (q (q (q (ReplayFast.packedGroup 6 0x2d42009c3c500260f42031c5d51975012e2758b348093012422d804a8093012c0af800d03ce012401883ff087a10dc17f84690bf618045c9855300c621d43a6835310c5018e03182948093314402581e7009200340d983ff087a10dc107827101f6080c1628be501320ffc21e85fb0bfe2ed42cd855f01c20474438810f109d0476362808109922a8c08e84d681c31d2c3a487470e860874070420f809200340d9843704e20ea41ff843d08d20be42fd82b91726366c6ee4049801a06cc16280cf019a012426a8be5160a220c428874b10c20ea41c14049819a033c1ff843d058a10dc5f2827110e621443a583a90cfa0122101c27908d1079e006804b181a079c07f8c0d04ce0ffc21b8019008a093c26885290552080a0f3c437114a083c07d89e901960ad40f38a11077a0ea455b4267819e0334448423f87521b3a107c4f5160a33f426488a506fe262a025c04b003d06ae06784eb1749012e107804b180610dc00680c31bbe2fcc5ab80430552099c11f8a270356288a133c437138606ac4e0423f8a2a10dc11f812b0b7e170c2cd85d7026e0ada11fc94713d2287c161898a841f012c00f808f8592023c0f841ab9976004e00985d88097007c107800d086e06ac1ff823f049e012c4e389ed01fa288a127c8911146221406782051ada32ea11fc00d041e06ac21b838f047e012c511898f057216f211fc8a310c6221443a82a71976072c0a685d9074a15f40da8dc9049e214a0d5cdf7144e22944e18ddf1c0e27a41c781aa841f003413881b907fe006425b80fb18a22fac17581330a1e05ec55c834f019e033442841b984e22fac6288019096e04cc0bd834f10ae238448680fd11d506d6260827509c2187c6ce40c99bee230451e8a090192277a0d6c437035904364c7833f1971012e1ff8437019a0af41014017801a005c086804a8287132405a410d88b60432098c86b1a1a24ea086c0f5086e043408485fb172637cc00c80ff09e2134429482a90e4e220c141885e821b057c0fc8727125e0d544b84109887a2c5207ac43f04cd03be6858bc88157027c00f406385da03d2024c0490155012e00b845b01de043400b8437087a0ffc23585ff0abe17ec5c980ff02be018c084804a81df043400b800d114a110c21b83a9026203bc2fd8c8f172606e2086cc0d002d0426067820481c30acc070410587520bc2031c35d12ed012e442804b12d1017622186630261005e006805d05aa0414031809f076e00c468386070b6e005c11f832f0502363c10b893e802f043402e8063001a0b5404f8031076e341c30385b7002e10dc08881050212050c135800b11c9050e02e810500c6003416a809f006210dc1db81111a0e181c2db8109021a005c1408217051104264378109111d043602e800d05aa018c04f8031076e341c30385b7020a0a4c4ba8925021309ac10b828080c7041402e800d036a0b5421b823f065e018c018879d087a0ffc084406380c60cbc11f8437028610f41ff869b08d60b5c2ff855f16ae03140864143841e282416e85af0b6a2e4c2f78d0d1182050c21d813080c70cbc11f84371536018c21e83ff0d350cbe15282a31265018e54d823f1412258c4ef89ab043a0a9403182370396109a0dac00d00ba041421b81b5087a0ffc18ec23908d50a4e15683550e4e24ca0dac02d12c6277c21f826b071e018e1528437036a018c34d42898016233a00bc26f002d041602e81050142181c2db8255001a0b5404f8031086e0edc0d8814d1259041602e8437001a0a2414983ff14fa13ac18e87831a1e181c2db82b118d6132453e84e308821d8408283551ab61a6c3b8821304b602d43ac431d886e0ffc68785fd0baa006425b82f7054a32ec49642f7856231ac2648a7d09c6110422f869b04b6144c351841a85270a2401682930806275a149c2b1088210dc68786070b6e24bc1aa82a512e21a6c1c781988513110412a82678b6a17bc098422b8546084c114c1530455026e149822880bb026c00f400b84ea002c5ea805d1b2d038613380e081df229434589e8811f023c077413d92fe2f4c43e40ef859203bc09e425187520d320acc3a9020f13ac144409b886e003404d8c5119a2041c1ff846b0bf6188c0e4825081df0564077805e84a30ffc628843704a222a46ff838f13d909466288437018e313c1c78890820f314408388a503932fcc5ab410798a210dc22f838f13d206ec6ff409b886e00340838cd1013607241ff846b0bf617f431185d504a232ec5114251886e313c12882b79976279a128c2c903e3010c06141c988be06ec513898b057610dc70a8c6a8137334421b809b03920ffc063846b14f221d2083c437001a0ba46018beb04e20aa407d8abd02ba2b7c0838b61019e214443081531105041e1b2827117d6300c2038403020e22b453584bf1a5a0d3c48641c9914a06ae0be898a818f0af45b0409b9152263c513804b85722d82006c00d018e0bdc025882b013614c414e88408137003414e80c700960c7406382f7009620ac0d587f10e72210410b81f1013506ae063804b063a0034063804b1082110417b882b0fe20a9437c8019071e1f2c26984b7103e0a1c5e384e08097031c00681ab053a07242988959040228d44ea826b00960e4c4ff8ae301fa164445b85b10df2344c3d9404b88060064269838f02ea1ecc1978251145a) (ReplayFast.packedGroup 6 0x5840e38c071896233415084cf05a62f9c0748960838302e401981b9854605840dc81c7027e2b8c117815311d905e66038c3c82a30a8c098c131141504fe0e582090b2a15f40ef40df8182068205cc0330107037c053801904ee00d40bc406f81fe070449182a513021ae469b845b10fe26946dc8973014e10e410e8375045a00842c785950b8a04fc1c48997010601bc4d440838b362e4c1ba8439024e03646e283c502a2091c04180b90a2e14642768004838303fc0f3893d08b621b44ae8931014e0a8c10e825d010a08b42c78595172617146e2813f0381079e07f8209054a34dc0b081b9037a15e467041c192c22544037c06f043506e60e38c6c836b14541e285a71b7d06b61588b9e834f09dc06f812482e309f402c80df02e20494283825682db015c0b64199972608ea03fc08100fe1f0a078c52101e105be2ed857e82a3111465b413f88720dd41d38ac081c311141ba83a716b900ce01980e1003e010e1938c6480670384021813f02a21fc401987df1056315c42082b10e72085c0cb8810806704fc019415182de1fbc09f873702a208543ed803380320584019415182de04fc39b8c57106605440db87c882df04fc0b787eb0546315c3fc82b10e5e054400c87c102c200cc3ea82191afd05be09f81a702a200640b0803302de085c0cc416f806612dc15881ad036a1f140cb87be8067134c25b816f06ce309401981c0836b12dc0db81ad85620a94399872b035a0b6412d82691a3a1cb20d6c2a50b5e16c45c985790b22339403c83670e5a09a411441a7827e315c3a0821718ae20640a880190fa612dc157819702c21f9c1d5816f06ce070403c844d06f50666109872c832f0bec13485791695033606683188327087461f413f877e319400c850b034d010e0708043027e20ac401813d10821ce40c981670f95064e3f88209054a072c69982990ace2e4c2bc85af1b1202641138810827f04f409f87ff0e621fa4398880b036e059c3e1413f827a04fc3f788331b6a1cda09fc167027a04fc3fc87c104621cba09fc13d0396082409f81931a021f4a0c9c1bd0aee2e4c6998334827f082409e874100221caa09ec019023b134409f404381c200e40708c85077e00641858bfb18ca030c6448161096e143c099804306360b4c0da8c110536297c3ee40e181c23144070811d18061f4208ec7f71012038440b812704e2209460683691095038608e882501c220c441f87f7027a205c12e81c90e7e36542d885c11086053621c8c8c827b205c08e8825043a20c412e87f70fa204f44258515024e0aac070883f003e006425b84d310861384351819308720e941b68836827b057c070411d872e03864048831107e038408e88250fee067440b413184ba087404c8c450b61047607f884b0fee023c6da873e81c320c43e8811d104a1fdc40b837d04ba038208ec7d1106203fc425815b0fed043e5d5822e821336f42d840fd97062e2c1a08a98819b29fc063c4a5177607fa031c017001603fc22d800d018e042403183ff087e057c08780fd110e26fc495896d019a099407040fd802e031c005845b087e03fc006810907fe018c087815f04c203f4450887910ce02642b0820481fb005c063800b08b610fc07f800d02120ffc031810f04c2057c066837901fa2e4c50b899b0b5e0262087c9e5112a0d8c296410988b622cc4fd89d101fa28ca066cdf306c1031e606800a8093002c22d80490016005c00680fb181a031c1ff8063159a143c5648363114227946ed8dfe818f27ec4e8826113f622cc4e88a190196110c15182ce80c7033c0668894809303fc005c0490402002a024c00b086a005c0068049047a300c4e78ddb04aa14c42da8a890bde27e4683808f00970ec43d74049801610d420f8017001a273c11e823307fe033433982bd0a6a2e4c27585af13f209541388dda8017012400b8959001a28e40258c03143a275451a826b197617642ee857d0b6e1664115809915c6242c4d0800b13fd012e0068017009228e445b804b143a37cc06385668097012400b88b713aa28d4138828c8093018c2988017001a012c0248c03137e285c65d814d0ba6166c09b89e5011e0bfa025c0630a62005c08483ff009609c44508a17057a16f2025c04b110e22c444a8cbb026e168c2ee404b819a19cc15e810f139e012c4d9410f8ad2167c2b385d5197604dc4fc41098a62005c00681b91431018e0318017001a28e408485fd018f175465d8a3480c7018c1588441002e003400c84b7072a031c1ff82f70d360e4412d830102e63672063c017001a06cc519840305ed018e00b800d00c6012408485fb0bfa188c2ea8c4f018e300c4f240c7801a005c02482711976285a031c10f018e018a087c515143227444598c5105d225544ce82bf054e065c4fd40639142221c5448271112901266018a18802f0124006801708b603fc0af8019008a1344293843b00c60ea4087411184d60a8c16c410f87fe10dc5b440638366066403181ad080e100c3518a2e80c717ec3038b930b6e04c404c813c802f005c03180490a6210dc006810f087a0ffc5b5410f886e06cc4ef8a3d011e100c21f83a9141211a4064c2f515c5018e00b80490a6210dc0068df701920ea41ff8469022217f403188bc819306cc4b189df019209ac1c789ab0412026464385b081c32e5404cc2a5055a)) (q (ReplayFast.packedGroup 6 0x8ee4a981d70ed108c668f8b9506a9078615a84a701b20784511422d928a0fdc4a3422b800a0e12037c4d500de37ea114ca1907ee285a113c5651295088e647886e83230ec40c841f181b20b3a029cbb303e2014a025c46f0096388a102c1f30762313c1704203909214c441741078fa614c43e440bd820e02f20ffc7cd07ee1f3a0edc049001a076c0dc41fd855e0ad440d41f189520fc20f3c3f7107501fe03f831e83b7207c253884083ab02243d641c184162fda036c2bb00da2b0a0b2c2bb099e05920dcc0491079068e04a883281cf0124417405b8372016c073805510e20abc298897501fe25bc6e5896d12ce0ea405b897101ef0fdc04540e781ce25a463081b881cf245c152805510e206e40b080e70ee225bc6e580a700ae03dc4b883f717fa084c0e388d081ef1044075812504fa092c0cd88d081cf0a9402a8871042e2d8c4b640e1856a022e06c82f881130ecc11140878eea14c43c040619c1a1dea02ac08700aa018402dcc6112d1015603081c100aa016a030cc03010e203c00b89be80b7068c6308087124e021c0d189c7038226fc03089c3099e016c4de80e1010626ba02dc05b097e0ef4351808906e101860e08087199a01e4267827b0b12039c20880f7199a26bc04580610652071446e41c183aa07040438c610f0907560e08cff010e116c49389c71b6a26fa0e0c0ef034506260ae81888347021c60181a2807b00f466241a38016203a0b2c20b039610fc04083b117ee327c2c384210221043e1fb83fd141d041e1ff83f71089021e0b2810f0346041c4ba805588622f840438054820f14c40b2896d0346043c07489710752020c4b7810712cd06e603187fa82cb116c0b2853113aa24cc0d5c1bd192204aa0b2c1a3021e03a421f81ab13aa277c0418161086e276c49989bb038e0fdc0b288e4835710fc62c86270c5a15e42ea85ef035610dc1d48467037a24bc1fb892c835727444e7843507ee2e9a0d1c45b021e0034005881910222054298808f10260564406417b84122f320b4c99d13460bf44ca416583960824156826302ca0d442d785b50b0617bc0b4846682ef116c005415b8bde11a2099c20d04c606b2087c10f0ee2043c3b0845b0f1e14c4361410f821e245c22d897512da372c1db81b0821f043c16a81330a6204c4018845b13aa276c09bc3b705a104ce1088afe82632fbc66641118bde042a087c063021e14c40778818821f1ccc3fd8211055a0b540068811006210dc1db843d179e0a943f5410b8762042a07cc21d056636cc61540cf877a360205dc0bb0197032c18280fc81970ce41a28347152102ee38d8a968167081443640a5814a31346df40b180ae0ef420781fc814b111c0d5409d899e0382037c019095207fa013cc4b185100460e58d86801f003c63080111292040c037895680230044013406d97320182013c00f18c22714081806f13a5007613481a28023009c036800f18c227ac046801d002101b6013800f18c2040c03789fd001e318404681b90381009e041800e803b003c6308161038e329c47c401183ce2632007c01d00660044013893d180621b40658c5101862fac4918133001e02ec466817b02ca02740428aa0804f00740138033002231440b082eb17d6143c099850d04b605ec0368c13014a25cc6e988e2814b0a9c10e822d0b2e176c57c8230804f00740088c5102c22fac17581330a1a23b40bd8af8803b004400c8033003a2524498893d12ae2574151826b043a10e4116858f0b2e2e4c2ed8cbb12c2009c079886d153a259200ec01d0392007400c84d30d4600cc00880a5138a26e444689d9139a34ec13280cb089a101429540a58022007400c84d3026603e4351815f061600cc0b082a7014a27ac4538a1b145228845098261043a0ad406585150872101417e842d157e075456240a5803a006425b84d309c21a8c1858033002209ac05980b106ce031c13f817714ce240a00ec0330022007422d8027018601cc052843b019e27144b989d313b204444ee40cf821e27ac5148a25019e089a087c2a7021e04c4571858f027e166c09b89a88263260450189fd140e04460de843902de32ea087c2a7026226b200ec0330032004400e89c5137225cc44682650132032c2d78b930406360c07989e0803b004400e82d303e1007600c84b70066011407984d1003a34fc29482a90d46106c289813304b60c6c2568163021e28940dd830f1425043e153810f043a32a4571410f9302226c1048110802309c41c780111292271411488f902a62634103883104da072c1538c9703b50046114808f00660044137826b11c5004607f8d8b002224c449188cd10da0a8c1068d468023362c115810f11c625cc44682130021043e152815b0426043a0adc8d902b62162115c915042608aa118c909121e240c2028b5484570cbc48a896513c2043e16c8153021d08a60b082750982348400c422789d604dc2d085e7174a2882107c0d90492347a102c15310b1080e4dc8d1f13b904461018b930b5e0b64088861a840734246a58a0681c336fc2e780e082ef05740d1406f806601bc046c019014e134c046817681730bf45a0406f806601bc05c81e793020706491816112e6071c65688d880df00cc05c81c1126226e403789e102c2071c47181bd099e15dc2c18060838302e4019806f038224f412e821d12ca) (q (ReplayFast.packedGroup 6 0x5d400c403f805e000c0538057007e104407581a7033e049412d804b008e018415180b080c324b40308928808f0e544a9893712b2253421a84011c2100fe01f83a9005e00fc21b844306bd00fe0538161005e0abc2218003072a24ac4a98955086a0fdc071869b126e09a40b888c6805f10fc001804f10ce00fc3a283b710be0a8c21b846d0c0e16dc11b82cb10c2217413b8223056200bc68181310d4900fe027800310ce00fc4358411009e21a403a80a700c2005402b88650096049201fc04f10be21a405382f300c2015c30388650b6e106411b81a710c1000e0018047007e10dc1528443028a096c1428cd8808f00fc08280d1009e213401f800301b6051c14085b50bde16cc2a980df033e05842088077000e03b442682d700a6026c1db80ad0142011c0cd885a81bf037c01f410584fa051207ac26904ba214204dc2a5109a1d0c0a9826905b616c42bc85910136076206fc1150289036e21b804f029e1d22068c003007e077415280a700ae01d400a8411024a096c058c0f519b10196220815880c310dc1d982fd080201842fe8467084a108c0a440618b821754215404b8a0a086a001c03f02c2018400182a5004b0c2c208844308be00640a284b709ee096c13e82cf19b203142da8a930bde0c4c5dd83170782012c03280cb004a23f2001c41108860a941858075014e005402b819f024a096c13b82cf19b216bc001808d01622cac0aa84010251000e3118021054a27544d985f90486050412084e909ce034418a8bbb039a073c567800315c9018601f804f00c21d3c06d823301bd036e14e86db01b621e206fc74f035222da030c04f110e00fc053805701d60a94208812504b609f413b8855112a084c0a9821d0212071201fc0df035e04bc03080310616057c58986c302d2106401f4061886e0584089815f02720554082806082ab2b7c0a986c3038e235209cc437078a0fdc57382f2822710dc0af8112825f037c0d7812f006227440b08adf014e054c48386c302da2672097c2af08860a941858161025e01340af815505be00a42d78b9302ae04e43d7807d1b95055e5e683f701fe27e20aac2171bb10136081809f16262b7c053815702aa054c010805714d601342a185bb060e0c0c19e82d0825f273c21a83f70522057c02d40df809e08cc0d780df025e0744445412f887a013c11981dd02be374413c812e83bb05840278adf0d8602340e3884f02a6016a06fc887116622c417986070b6e0d5411b80df10f1074645983a906ea0e1c2e185c90b26160457181bd1132323c43e41c5855637f2098c131109900fe0538057077a0dac01f870e822f0abc1528355022e1c5a0d8c515024e1a441794117822e16ba0d7c04f08be06b6060817f88ba01cc6b7416f84e62322064c2af054a356c70780c90b5d0566158869a829f085c152843f076206c45e7888f055a0aac02d8c8f1105050e12f8da6826710dc0eb405980b2370a098c4e30285035665084c901a904a64c880951459045e5c9862302fe360a089c10500b5038e12e81f081bf323c44a40dd887e31e2064cb930c46053a036ccff13c9013e22d806d17de33340d98ccf019201540278cff01c6037406f81af0252254a06fc91f1312085c06f40dd8ed203743bd40e392be269c502819d1445037e15181ad014625f206ec7a3033a1e5a064c06d00a30b3402880c100ee074461e404f809e01b45f78ccd036603741d883c507ee110421a80c8809f01b45f78ccd0366333c02780dd078a0fdc21a8159066e313c1268ac2809f01b459281b3078a0fdc06e8441086a0c2c02883d1009e174c2ea80c5022e044c31185df0bfa0f94233830d074a0dac102404f8182013a06ec06d01ba04c40d940dd80da0f141fb843d086a07cc064cae708cd01b606480dd00da31844a2406d8192037407180df19fe058451189e7099e01b40e388f481c7017c630898881bb032406f805f01d210fc06e80e318c2251a071c43507ee038c67f894b04a2250a06ec0c901ba04cc06f805f01d233fc0b08a2713d2385403681c711ed04ce02f80e918c2262a06ec4350192037c21f83f701ba04cc67f89ed04a22792099c3c507ee10d421f8cff0266313c0acc6270baa0f42099c31d1439037606480df00be037467f897681bb032402f8c61131e05644c340c981be017c02a80e905462a6c06480dd12be247c4ad89531272316427581dd043a09740d6862903ca35ca06ec05f01d2037412789a281bb037c02f805501ba072c104805f01be0154151819d02de281206eca9b0546269c4be8c4f09d606b410e825d0c52084c2cf88d5048a058c0e240c980be015415180df01d203740648963124224ec62c825d0c5e16dc5ee820d02c2071c46540c9886a037c02f83f701c610fc06f813300be032402a4133927e094449b40c982c20a8c06489590266071c46340c98752032423342558b222b8a071c925123a056448c40dd81ba038c127c1cb0412017c06f8055054603a40ce8a0902df3164313857903bd038e02f805501d2037c02f897f04ba05840e388d704260a2a06ec3f7078a037421a83d102de06f206ec43f078a0fdc21a80df00be01541858019014e12dc02b83d1019e17742ea85990bfa2b8c23383ad12f1017e5ab80e301ba017a125cd0b00a9092662782e3046d091e10481ad84ba06b20f0c1e113cd) (ReplayFast.packedGroup 6 0x17a036c0150016016402281070136004c2988841011e01044134013802a002c02283d908be20ac21b882d0376004a022c01500b20f6422f8045035a017629880c100aa068402e89830082268202ec5310616029c02b8161038e008402e8959121627fc1048c9c80bb058402088ef13ee24fc502820702a602e2022c01507b2117c0d68ddb00b201144c3898902560fdc1e28c7e808b03040d0805900aa029c02b8161061600540e38021021e07ac022806d05de279c0788384808b376c02e80451296329c47d405d9286329c4794045821e004c04e8a0e802b016421e801501fe011c02281fd00ba022c03c881300c62042045c049013e1ff407b880480f303fc023808b00f1025600c84b709a2138203cc43d103e018c410405d808e0f64024845f0376206c02e80e0808b116c00a804700b203fc3e287c90f821f0c0ce87c6802b0c2c02c80a700ae011400a406387ee017a022c0ff008a00840318001012a347c045856700f2016c2bc82d1037a24b204ac095075202b4168897c815b10f41ba83a900be02141ed83df026902564fc89ef075a0b42045cae31b1a347a031c063087a261c4c280891311018e0878ddb00c607ac07089e480c7043c21e805e802b016422d816101fe071c6e48063002a016c44381ab10bd0056045801510e63274427408b90ce0104430406f86ae2b8a00ac0f5054604fc5718015045d018e442886311223274429406189e2315202fc437047d01761d480471055016602c8cfd09aa01bc00c849d0719016602e85310016016462883d9011a041c42082af071e10dc1d48827017a022a02ec00b00b231441ec845f011a0e3c00c8107037603ec40d833b01b2033420d830f1051016602f81c88037006c0308003005e3144606805900b620440c3881880b3006c0018c51181a0184006802f00ba201c02c81871091017600d82eb04b60ba415f800318a23034030802f17d6057402e81ef0ffa1fb457487d880bb202c3fc8ae9176d006e0018063005e017400d87fe80bb000c017806310560174030406380c6006e0af801a80c7000c030800d005e018c403805d00b1018e001801b00c200bc07f806300b61fac118880c80c7000c030801b01fe110c01782a300c6038c40f406380c2110c15180e3003600bc00180ff00ba1ff200dc003005e025400d8833000600bc0308443001a212440c82a301c60e3c413401b8036000c017806100c6129c056881a8037000c00d806103b602b61c7809480370254001800d005e006c056881480370184001800d005e0a8c05687f5086e032419582130bf6006c3f1862301aa208a056c061075210dc15e85150886049c2368d0306ea17ec2d48b9307c211c204ac061000600bc0568061000600bc04a81a30ffd02560308003001a00bc0588095100d02c60018061005e02c404a8802816301842218003005e10dc058811703621fca058c43700c2110c001802f03622012056c84100ba202a030c061000602b401780b10f8603140af87d2818b000c056802f01621f0c3e287c9001a1f3c124838f0f8d02c60568003005e1f24017800d0f9e1f2c21b87c505460ab421e87c103fe05ea056c0ad16ae000c5f940ad88b602b2030c003180600bc00681ff0f9608e403040ad800600bc04d8003001a00bc04780c5019602c440380ad105d02c6017843f009202c409140cb805e0ea4062c8031056207c0ce87f081630034017845f03760fdc05e82a3100a1fcc1238820815b1fd40ce8822813f0ea4401409b80aa1f1203cc3a9075a2722011c4bb004501d60c2818880c700340734061886e037202cc00d03710136081817680970fd4065404986b600ca023c10300c500fe02d89728017040c005402f8206012200dc531050d000e6308002802b054c42840038006013c00a8863128610dc00d876303ae246c0af8226804312fc0674015802a10dc001801b004200c41858019028a10fc25b80f304fa09dc011802f0766022423689c111ea279c2fe8591004900be3cf89e3142a26f4478802505ea0282011c4f708220c4c08c836e8043006c00a84370006013c21e802102721e8c1db81d708da26242fd815f1446008c0f04021886e1d34451812105e5006e0b0809f0616029c0108057003229ac56f8b13091612dc00d8489165e0d0c0d2854a802b013c00188a1002a1e8401789e51bb600fc27f8565143900fe0018a19009e22843d08ddb142e08a417984290bf6261c0af8a1d00470af4011402f802a000c02788a10f420ad46ed8190804b0a9c0a98142802b000c4df8161142e01d40538057004a104400a8059024a23cc0258153141a100456c402580060c2c0b089bf009a2862001c03f005e110c00180610546009421b8047006200640a284f704b60b3c66c80c50b6a2a4c2f7831306e611b2023c061054600bc22180e3004a10dc01f8003008e106403c8769047624e45b1821902de247a03cc02f0886009421b812707ee0bcc1e285fb0bfa175452c8b1705a1011e151844301c610dc1b9846d1b9e17ec3038079172616dc2388cd9018a096c1348047047624e44648d97123d011e1b982d0804b00fc023803100c20a8c0b08025005d011e001802f08860184151803f0ece2e1c48e815f12b20abc0718937004617ec1798952804709dc023802280c300fc017800312561d8421b8e0c808f)))) (q (q (ReplayFast.packedGroup 6 0x1f4a017c01500560104005872a8057005c009802f0886049c0d980410092011428a82bd009a015c40188050c920edc05083f7078a00642f18d03051e0be42fe8c270916131c272802b00f6034c2e0822a80af004c01780490266079c214404d802600bc0248045057a005c0d9873b0e621ccc17983f70de217f466d872f03d207b42bc834a808b004c01780151082202c0998740802b004c01780150026010400d80ee8083004c00140158026006c0af80130006005200bc0130006003200ac01300fe052a009c041002a004c0228055002e14c4028804d1031005e0208015008a015400b8013009a01444074045808a005c00a888f0a622212020c15f002a016c0098015008a01043a48017016e217c4448057110e0164018404580ba011402f80a9002a011400b830b0032002c221812d0026117c4df880f138202244de8de70119017e00b8015126614c4493405d808a005c00a80130f0a14c43c74045808a005c00a801302be02dc02d83b100622b6c2b5855300ae0c8c1fb89cf06a624b202bc437086a273a022c443002e0054009815f016e016c3c4878700c600c200bc045181a002c00a801718061f1200bc017008a005467f8887194a016c606888f1b6a217a00bc045002a004c00b8cff0e910116606800b002a318400b800d1032204440a82bd076e10dc40983f705f20364138880c802f00540098733002e1e1a020c015049500d625e827d02e600d404282570236070a00ac041008a0054005806d001a015c2988841017a017a02bc00d1056377c02f4041808a010400a801300ae0144009832100ba14c44ac886f0702354a02ec30b0032250c043805e80af005402080450026014402e830b0032117c21f80790a62085c041808b0112379c0468057115d022e02b88bc81070e6c5b388b680f3005402280410026014402e8083087e0c2c00c816108be01e4045808f011236146f38be306ce02341e084c311e1023e45183811b25022e00c88a1057a2d9c6c28be3042a0d9c47940798026288c50e805f1bd20fdc011803080bb004c6fa805d0f5e0c2c00c845f1bce022c2988079011b008c0bf408b8106004c6fa838b08be1ea43d0851517b202241e1879f004605aa041c01303e9018613b80351a35017e21b812b150a042a022cc5100830184022801500260104057805f0a6237ac4d3800b1342202c09b80310582051454d827d032e236a02fc01500c201040228013131e110400c830b1312002c4c387ff076e02244c2802305a200c2020c061002a020c00580410fde14c43fc4041802a020c00c84b7008a022c2988deb0402256402f8085008224fa045c01500c2020c1858019008a252c6ed894308820edc70d8087928a08b420080231281020e0228013041602045f78aa680bf0fd402f406180c200540058045002631840068803100a04dc0d9406197d600540058045002631840068049036601841db808305a21fca041c3b7087a117c153820b0396077c2bd857f0b2617bc23481f707ee09c4012882080c3002c3f8884110760fdc0b2405f8dc2330c0854045802a004c02f800b01060184036805d17de0c846678ccd008a00c40ce82ff05a1020e009818080bf00540098df50016017c0368019096e0174041808505a6379c0bc408584ee00d42894083801601b4009841900f214c43d080890f3d01e60ea87b280db004c39b85310e810186009808680bf0054005801318c21cc4395873902fa1d0202ec0130f4614c43db404580261e742988790802b303400a4021843a0ad4107401588b6008400980b702be03fc0188ddb05fe0054022874d0f221e8c1fb80e0802b0bfc6ed887513120fdc00a404585fe00c46ed8045002a08b429b8228808b376c45188a100b2218a010c45b0042004c05b815f01fe00c421f82e50f5e01143bc87470ee61dec1d480f6808b0b9402e80451bb23754104805f07ee1da2022c7af00522e5c022405d8e961e5c0318794808b0a8c12e802905b21d4402285b480af0abc5b3402188b6004c05b803101fe057c02b8dcb004221cc054891880430ec4155802101b200a417c821707ee247a010c25d1ba221ec01083f7022216d202bc013016e00c407f82ad04220ec402b8b670466225c430889500b30fdc1ac40578422097401085b30aa62d6a022c3f702b5009e151826904320b62010c2a31af5004e010801318c20032009c0270042004c630800b1092318441e8c030f9e31440be8806804f3034010c0270042023400640218042009c0058013011a080a013c045001a008402282c101d20b4c01340458026008422f800b040606b40098021008a002c02e8202808b004c010800b0406004c04189c302c2071c022402182be004c01080ff016e015c02388230fea201c02c825d1029016604c85af1726116c1be87ce80af20bc00b8a188043008402a805b002603fc05b89d1125e26dc4e181f9111604ac10481cb010a0a940cc85be8043004c07f801902c20c2c07981c7014e10fc02b8021008a01644fd8a01011227ca02cc2a30032018415480f3047a097457185970b2217bc2d882d9012a0e942348df1041a084c4904045928e27a44c58ca711ed005621e84690bf62e4c68f89e500be25da009c3d908be004c6068c03035a030c05f816a8027016421e83d9002a002c0368045002614c44058841017a) (q (ReplayFast.packedGroup 5 0x111c3c689c50422009c4e94013800a0044001878d1372223415980d9089201f409d856b0aa6000c3c6893106a6274a008c271000600140088ba10026138c4e282ad002900460028003111a1e344e28d270ace15e4108801112610056001878d13c2111c04084cf0a4a18ac2c281c11261004e6678017007a2fc2002c0050122000c00a8013000a269467f898d133e2fbc21c8ccf191a01bc4c04015800a02440098005002a006c0018211000a0f640608bef00e6333c1e484330876007401389fd033a255a013c003099e36d4680837512ba24f414b843903690076001815112c9006e22d8004802b116c0018cff1452286c6da89488027000c002801301221dfa009c0050122000c0028cff0f4e000c00c81610eda006c0094005803a000c0138015000a21fc6a4801902c2248c10b8183032e260401a88d8804f000c00a800505aa00343bf4015802a007600282d5001b2cdc603800c802b000c0028015003a36dc0018211055a349c0148567172615e42d78161004e00640158035037a24f2015c003037a233200ec003003a21b445a81bd0afe171c0a688ba803b000c10882ad1a4e00a42b58b930aa616bc0b080270032007450580351229007600180ff13fa0d4c49e4015800600143aa8127002a1ef428a801902c21db400d879b01b213ac12e80f88037000c3b68277006a00743af401580061db407f8013833a1e6a002cc610009002e10a8c9c800b002c28d800500ee01c4006c417003212dc042800c800b000c22385150dd6229c50d87a7131a288409382bd00fa0f1421c807700d62524153820b039631040ef8221043e15dc2bd8b930b0616a42eb813b03820ddc1ea80d7099a0012006cc4b16e5002e630800b166e1ea45118a1d12960eac1ba8439054e0e1c648810c8017000c50d87a7131a28844a483ab06ea10e4153820b03963352001c047008202ac009801b0082002c0018041001a300c395400d8082000c00a87410026129c138873480070104001800b801a00b2001c0410e6e1cec00980150e821ccc124873505620a8c001843507ee019453e8c6b04b609a427184c9016a1cb2001c0150016000c0158041001a201a015c02b1806004c00d800300821cc4402802b00aa000c3ff82a3002a202c15884350882004c1fb87e91799000e0238002802f039425a40038006004c051802b1806000c01580130036004c027872f031e1cda001c0470056015400a80130036005c10081b3087a01141518003005d01160158c03002600540018832805f0ab400a80130e8202f414f402b8026006c0158015005e004c001800b0f8500be009802f0146005401580410016) (ReplayFast.packedGroup 4 0xcf41928a94802b2a441988b7a801f0f14007401387f609ac610400f86ea10e417e83a70291000e0018032801b000c4fa400b8006003a002c001036610440028161000206cc2088145003203b4185827d023e04542868d850046014c1e0800b0019004610b81b6801b000c0c58902801702ec025800b01fa0cf45c2400b86922e02002c45108e50006005800d082e11dc0488b37000a0f64008801917de136c63380c11b0a031c0fd810100020f740c68092801b105401b400b80060014005878d002a26e465289c5003201444988161111a00746368d991b29002e0028ca50006002c0068005002e01440b0801b003212dc00e801310da226c42c884d0166324c012401380060ac4009893d11da085c0cb401d896e078a00dc0030eaa1e6c06c84eb062209542ce4017800a00561ec8011858e00642698175096e13e40308085012e12b420c8a7e8017000c3d38005002227ac4a4801917de0d9c00588f88027000c27581930042096c6368163037d0046001800504ee058400c8175096e13e401a808504ae23e408d8194801b0014006800500a2000c002815f0f7a362c46180111416060c4b240118006057c3de896502c2085c00c8035032e2452006c00302be28a2002cc61000a02440068005800a00fc6308003000a0044009845b13c2))) (q (ReplayFast.packedGroup 3 0x5c12b823511d2239c00788ea800f136c64484131812143c281803b082e132400c861f0612367408e80750006003400a80690072005c12b8067000e00240e9822505420bac169400d9202234c47f8905118a0294104800b04e223c2005c00d0026278c0088039190a002c4494013801a010c008c01113c6003417389f70f2624d462889791b6a27ba008c0111126004c005c00b13ed004e09e800c8023059c006400b801a00440968c8b0015004600683bf13de1e4c0088934801726c4449881d001a32244f8801313e5001600d80030016001200dc00b0206007a00bc54f04b2005600a825315020cb200ac253002a) (q (ReplayFast.packedGroup 1 0x142c2704003800a136c23b84d9000e136c64484130a1e140c20b84c90032187c1848d9d023a01d40018009120223fc48280a500162fcc12b400987ea) (ReplayFast.packedGroup 0 0x2800318ee314c63080010061000e00f8005077e11dc00283bf0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19677 : (runProg 6 (evenMask 217) (s19677,get4 s19677 0) p19677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h16 h39 h62 h78 h80 h88 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u128 := (R u126 (R u124 (R u120 Z3301 120) 124) 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u122 := (R (R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126) u128 128)
  have u118 := (R (R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126) u128 128)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u54 := (R u118 Z2734 118)
  have u117 := (R u126 (R u120 (R u118 Z2762 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2774 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2775 118) 120) 126)
  have u58 := (R u122 Z2946 122)
  have u121 := (R u126 (R u124 (R u122 Z2973 122) 124) 126)
  have u106 := (R u126 (R u124 (R u122 Z2984 122) 124) 126)
  have u90 := (R u126 (R u124 (R u122 Z2985 122) 124) 126)
  have good : Claims4 f s19677 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4969,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1198 u88 88),(R Z5687 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2253,Z3761⟩,⟨⟨(R u39 Z310 39),Z5234,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u29 Z1468 29),(R Z6817 u128 128),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2513 113),Z4258⟩,⟨⟨Z564,Z5376,Z564,Z564⟩,⟨Z1730,(R (R Z7434 u16 16) u80 80),Z1730,Z1730⟩,(R Z3051 u121 121),Z4568⟩,⟨⟨Z986,Z5527,Z986,Z986⟩,⟨(R Z1945 u54 54),Z7741,(R Z1945 u54 54),(R Z1945 u54 54)⟩,Z3534,Z4825⟩⟩,⟨⟨⟨Z88,(R Z4995 u106 106),Z88,Z88⟩,⟨(R u29 Z1261 29),(R Z5733 u106 106),(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u45 Z2299 45),Z3875⟩,⟨⟨Z359,(R Z5259 u102 102),Z359,Z359⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),Z7055,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,(R u113 Z2605 113),(R Z4327 u86 86)⟩,⟨⟨(R u74 Z606 74),(R Z5425 u86 86),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R Z1817 u103 103),(R (R Z7462 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3234,(R Z4671 u106 106)⟩,⟨⟨Z1003,(R Z5558 u102 102),Z1003,Z1003⟩,(R u39 Z2001 39),Z3578,(R Z4850 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5028 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1380,(R (R Z6309 u16 16) u80 80),Z1380,Z1380⟩,(R u45 Z2385 45),Z4031⟩,⟨⟨(R u78 (R u74 Z486 74) 78),Z5302,(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,⟨(R u93 Z1581 93),(R Z7320 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u124 (R u120 Z2672 120) 124),(R Z4427 u90 90)⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z5454 u86 86),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1833,(R Z7502 u88 88),Z1833,Z1833⟩,Z3351,Z4750⟩,⟨⟨(R Z1038 u88 88),(R (R Z5601 u90 90) u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R (R Z2078 u102 102) u103 103),Z3672,(R Z4922 u86 86)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z5210 u86 86),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1416,(R (R Z6783 u16 16) u80 80),Z1416,Z1416⟩,Z2443,Z4190⟩,⟨⟨Z542,(R Z5346 u90 90),Z542,Z542⟩,⟨(R Z1631 u16 16),(R (R (R Z7411 u16 16) u80 80) u88 88),(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z4526 u106 106)⟩,⟨⟨(R (R (R (R Z934 u66 66) u86 86) u90 90) u114 114),(R Z5494 u86 86),(R (R (R (R Z934 u66 66) u86 86) u90 90) u114 114),(R (R (R (R Z934 u66 66) u86 86) u90 90) u114 114)⟩,⟨Z1861,(R Z7622 u128 128),Z1861,Z1861⟩,Z3437,(R (R Z4800 u86 86) u90 90)⟩,⟨⟨(R (R Z1121 u6 6) u54 54),(R Z5646 u90 90),(R (R Z1121 u6 6) u54 54),(R (R Z1121 u6 6) u54 54)⟩,Z2205,Z3718,(R Z4945 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4974,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1203,Z5697,Z1203,Z1203⟩,(R Z2267 u60 60),Z3773⟩,⟨⟨Z329,(R (R Z5240 u90 90) u106 106),Z329,Z329⟩,⟨(R u29 Z1472 29),Z6833,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u49 Z2532 49),Z4271⟩,⟨⟨Z585,(R Z5385 u102 102),Z585,Z585⟩,⟨(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R Z7444 u16 16) u80 80),(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R (R Z1762 u66 66) u106 106) u114 114)⟩,(R u124 Z3088 124),(R (R Z4595 u102 102) u106 106)⟩,⟨⟨Z991,(R Z5535 u106 106),Z991,Z991⟩,⟨(R (R Z1949 u6 6) u54 54),Z7770,(R (R Z1949 u6 6) u54 54),(R (R Z1949 u6 6) u54 54)⟩,Z3543,(R (R Z4831 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5002,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1328 u10 10),Z5746,(R Z1328 u10 10),(R Z1328 u10 10)⟩,(R u45 Z2305 45),Z3883⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z5267,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1553,(R (R Z7075 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2616 113),(R Z4350 u86 86)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5433 u86 86) u90 90),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1821,(R (R Z7472 u16 16) u80 80),Z1821,Z1821⟩,(R (R Z3259 u125 125) u128 128),Z4707⟩,⟨⟨Z1007,Z5572,Z1007,Z1007⟩,(R u39 Z2032 39),Z3594,Z4858⟩⟩,⟨⟨⟨Z158,Z5046,Z158,Z158⟩,⟨Z1386,(R (R Z6321 u16 16) u80 80),Z1386,Z1386⟩,(R u45 Z2395 45),Z4065⟩,⟨⟨Z517,(R (R Z5320 u86 86) u106 106),Z517,Z517⟩,⟨(R u93 Z1591 93),(R Z7352 u128 128),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2787,(R Z4451 u90 90)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5459 u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,Z7522,Z1837,Z1837⟩,Z3357,(R Z4771 u90 90)⟩,⟨⟨Z1042,(R (R Z5608 u90 90) u102 102),Z1042,Z1042⟩,(R (R Z2133 u106 106) u121 121),Z3679,Z4926⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z5215 u86 86) u106 106),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1424,(R (R Z6791 u16 16) u80 80),Z1424,Z1424⟩,(R Z2457 u16 16),Z4211⟩,⟨⟨Z546,(R Z5356 u106 106),Z546,Z546⟩,⟨(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R (R Z7417 u16 16) u80 80),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128)⟩,Z3017,Z4532⟩,⟨⟨Z960,(R Z5510 u90 90),Z960,Z960⟩,⟨Z1865,(R Z7645 u88 88),Z1865,Z1865⟩,Z3463,(R (R Z4806 u86 86) u106 106)⟩,⟨⟨Z1158,Z5657,Z1158,Z1158⟩,Z2224,Z3724,(R Z4952 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4982 u90 90) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1209,Z5711,Z1209,Z1209⟩,(R u124 Z2278 124),Z3800⟩,⟨⟨Z340,Z5247,Z340,Z340⟩,⟨(R u29 Z1476 29),Z6842,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2579 49),Z4292⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z5403,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨Z1789,(R (R Z7451 u16 16) u80 80),Z1789,Z1789⟩,(R u124 Z3098 124),(R Z4603 u102 102)⟩,⟨⟨Z995,(R Z5542 u102 102),Z995,Z995⟩,(R u39 Z1987 39),Z3564,Z4838⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5007,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1360,(R Z5773 u106 106),Z1360,Z1360⟩,(R u109 Z2318 109),Z3986⟩,⟨⟨(R u70 Z383 70),(R (R Z5278 u102 102) u106 106),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u29 Z1557 29),Z7131,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R Z2652 u60 60),Z4379⟩,⟨⟨Z742,(R (R Z5438 u86 86) u90 90),Z742,Z742⟩,⟨Z1825,(R (R Z7484 u16 16) u80 80),Z1825,Z1825⟩,Z3274,Z4737⟩,⟨⟨Z1019,(R Z5588 u90 90),Z1019,Z1019⟩,(R u39 Z2039 39),Z3615,(R Z4870 u102 102)⟩⟩,⟨⟨⟨Z165,Z5196,Z165,Z165⟩,⟨Z1407,Z6541,Z1407,Z1407⟩,(R u109 Z2409 109),Z4079⟩,⟨⟨Z524,(R Z5327 u90 90),Z524,Z524⟩,⟨(R u93 Z1595 93),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u120 Z2818 120),(R Z4479 u102 102)⟩,⟨⟨Z883,(R Z5468 u86 86),Z883,Z883⟩,⟨Z1847,(R Z7567 u88 88),Z1847,Z1847⟩,Z3393,(R Z4777 u106 106)⟩,⟨⟨(R u93 Z1082 93),(R (R Z5619 u90 90) u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R (R Z2159 u10 10) u58 58),Z3688,Z4932⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z5222 u90 90),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u124 Z1446 124),Z6795,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R Z2461 u16 16),(R Z4219 u102 102)⟩,⟨⟨Z551,Z5363,Z551,Z551⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u124 Z3030 124),Z4536⟩,⟨⟨Z970,(R Z5515 u90 90),Z970,Z970⟩,⟨Z1869,Z7691,Z1869,Z1869⟩,Z3489,(R Z4813 u90 90)⟩,⟨⟨Z1169,(R Z5665 u106 106),Z1169,Z1169⟩,Z2239,Z3737,(R (R Z4957 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4990 u90 90),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1218,(R Z5719 u102 102),Z1218,Z1218⟩,(R u124 Z2288 124),Z3857⟩,⟨⟨(R Z350 u103 103),Z5252,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1483 29),Z6857,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2591 49),(R Z4314 u86 86)⟩,⟨⟨Z599,(R Z5419 u86 86),Z599,Z599⟩,⟨(R Z1812 u103 103),(R (R Z7455 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u45 (R u29 Z3125 29) 45),(R Z4651 u106 106)⟩,⟨⟨Z999,Z5550,Z999,Z999⟩,(R u39 Z1995 39),Z3570,Z4843⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5020,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1370,(R Z5806 u102 102),Z1370,Z1370⟩,(R u45 Z2334 45),Z4008⟩,⟨⟨(R Z429 u10 10),(R Z5292 u106 106),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u29 Z1567 29),(R (R Z7300 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u120 Z2660 120),Z4401⟩,⟨⟨(R Z748 u16 16),(R (R Z5447 u86 86) u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1829,Z7494,Z1829,Z1829⟩,Z3333,(R Z4742 u102 102)⟩,⟨⟨Z1031,(R Z5593 u90 90),Z1031,Z1031⟩,Z2048,Z3620,Z4889⟩⟩,⟨⟨⟨Z184,Z5203,Z184,Z184⟩,⟨Z1411,(R Z6651 u128 128),Z1411,Z1411⟩,(R u109 Z2421 109),Z4099⟩,⟨⟨Z531,Z5335,Z531,Z531⟩,⟨(R Z1627 u16 16),(R (R Z7404 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u120 (R u118 Z2867 118) 120),Z4515⟩,⟨⟨Z906,(R (R Z5480 u86 86) u102 102),Z906,Z906⟩,⟨Z1851,Z7588,Z1851,Z1851⟩,Z3401,(R Z4786 u90 90)⟩,⟨⟨(R Z1116 u6 6),(R (R Z5633 u90 90) u106 106),(R Z1116 u6 6),(R Z1116 u6 6)⟩,Z2189,Z3712,Z4940⟩⟩,⟨⟨⟨Z300,(R Z5226 u102 102),Z300,Z300⟩,⟨(R u124 Z1457 124),(R Z6806 u88 88),(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u49 Z2490 49),Z4235⟩,⟨⟨Z559,Z5368,Z559,Z559⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u124 Z3034 124),(R Z4556 u102 102)⟩,⟨⟨Z982,Z5522,Z982,Z982⟩,⟨(R u45 Z1880 45),Z7734,(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z3528,(R Z4817 u102 102)⟩,⟨⟨Z1193,(R (R Z5673 u102 102) u106 106),Z1193,Z1193⟩,Z2244,Z3756,(R Z4965 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4970 u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1199 u88 88),(R Z5688 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2255,Z3762⟩,⟨⟨(R u39 Z315 39),(R Z5235 u90 90),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u29 Z1469 29),(R Z6823 u88 88),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R (R (R (R u113 Z2521 113) u114 114) u117 117) u121 121),(R Z4262 u90 90)⟩,⟨⟨Z565,Z5377,Z565,Z565⟩,⟨Z1735,(R (R Z7435 u16 16) u80 80),Z1735,Z1735⟩,(R u124 (R u122 Z3081 122) 124),Z4572⟩,⟨⟨Z988,Z5531,Z988,Z988⟩,⟨(R Z1946 u6 6),Z7742,(R Z1946 u6 6),(R Z1946 u6 6)⟩,Z3536,(R Z4826 u90 90)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4996,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1292 93),(R Z5737 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2302 45),Z3880⟩,⟨⟨Z360,(R Z5261 u106 106),Z360,Z360⟩,⟨(R u29 Z1501 29),Z7061,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2612 113),(R Z4328 u86 86)⟩,⟨⟨Z611,(R Z5426 u86 86),Z611,Z611⟩,⟨Z1818,(R (R Z7466 u16 16) u80 80),Z1818,Z1818⟩,Z3235,Z4675⟩,⟨⟨Z1004,(R Z5566 u106 106),Z1004,Z1004⟩,(R u39 Z2003 39),Z3579,(R Z4852 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5037 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1381,(R (R Z6311 u16 16) u80 80),Z1381,Z1381⟩,(R u45 Z2386 45),Z4055⟩,⟨⟨(R (R (R u74 (R Z509 u66 66) 74) u90 90) u106 106),Z5306,(R (R (R u74 (R Z509 u66 66) 74) u90 90) u106 106),(R (R (R u74 (R Z509 u66 66) 74) u90 90) u106 106)⟩,⟨(R u93 Z1582 93),(R Z7332 u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u120 Z2673 120),(R Z4428 u90 90)⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z5455 u86 86) u102 102),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1834,(R Z7506 u88 88),Z1834,Z1834⟩,Z3352,Z4768⟩,⟨⟨Z1039,(R Z5602 u90 90),Z1039,Z1039⟩,Z2083,Z3674,Z4923⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z5211 u86 86),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1418,(R (R Z6784 u16 16) u80 80),Z1418,Z1418⟩,Z2447,(R Z4194 u86 86)⟩,⟨⟨Z543,(R Z5347 u90 90),Z543,Z543⟩,⟨(R Z1632 u16 16),(R (R Z7412 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,Z2999,(R Z4527 u106 106)⟩,⟨⟨Z936,(R Z5498 u86 86),Z936,Z936⟩,⟨Z1862,(R Z7637 u88 88),Z1862,Z1862⟩,Z3439,(R Z4802 u86 86)⟩,⟨⟨Z1148,Z5653,Z1148,Z1148⟩,Z2210,Z3719,Z4946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4978,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1204,Z5701,Z1204,Z1204⟩,(R u124 Z2274 124),Z3793⟩,⟨⟨Z331,(R Z5241 u90 90),Z331,Z331⟩,⟨(R u29 Z1473 29),Z6839,(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2575,Z4272⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R Z5389 u102 102),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨(R (R (R (R Z1763 u66 66) u102 102) u106 106) u114 114),(R (R Z7445 u16 16) u80 80),(R (R (R (R Z1763 u66 66) u102 102) u106 106) u114 114),(R (R (R (R Z1763 u66 66) u102 102) u106 106) u114 114)⟩,(R u124 (R u122 Z3092 122) 124),(R (R Z4596 u102 102) u106 106)⟩,⟨⟨Z992,Z5536,Z992,Z992⟩,⟨(R (R Z1950 u6 6) u54 54),Z7797,(R (R Z1950 u6 6) u54 54),(R (R Z1950 u6 6) u54 54)⟩,Z3545,(R Z4832 u90 90)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5003 u102 102),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1329 u58 58),(R (R Z5754 u102 102) u106 106),(R Z1329 u58 58),(R Z1329 u58 58)⟩,(R u45 Z2306 45),Z3884⟩,⟨⟨(R Z378 u16 16),(R Z5268 u102 102),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z7078 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2617 113),(R Z4366 u86 86)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z5434 u86 86) u90 90) u102 102),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1822,(R (R (R Z7473 u16 16) u80 80) u128 128),Z1822,Z1822⟩,(R (R Z3260 u125 125) u128 128),Z4734⟩,⟨⟨Z1008,Z5576,Z1008,Z1008⟩,(R u39 Z2034 39),Z3595,Z4862⟩⟩,⟨⟨⟨Z159,Z5050,Z159,Z159⟩,⟨Z1394,(R (R Z6323 u16 16) u80 80),Z1394,Z1394⟩,(R u45 (R u39 Z2396 39) 45),Z4067⟩,⟨⟨Z518,(R Z5321 u86 86),Z518,Z518⟩,⟨(R u93 Z1592 93),Z7363,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u39 Z2801 39),Z4470⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5463 u86 86),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1838,Z7524,Z1838,Z1838⟩,Z3359,Z4772⟩,⟨⟨(R u29 Z1044 29),(R Z5611 u90 90),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2138,Z3680,(R Z4928 u102 102)⟩⟩,⟨⟨⟨Z194,(R Z5216 u86 86),Z194,Z194⟩,⟨Z1425,(R (R (R Z6792 u16 16) u80 80) u128 128),Z1425,Z1425⟩,(R Z2458 u16 16),Z4212⟩,⟨⟨Z547,Z5357,Z547,Z547⟩,⟨(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),(R (R Z7419 u16 16) u80 80),(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128)⟩,Z3018,Z4533⟩,⟨⟨Z967,(R Z5511 u90 90),Z967,Z967⟩,⟨Z1866,(R Z7660 u88 88),Z1866,Z1866⟩,Z3464,(R Z4807 u86 86)⟩,⟨⟨Z1161,Z5658,Z1161,Z1161⟩,Z2236,Z3729,(R (R Z4953 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4984 u90 90) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1212,Z5712,Z1212,Z1212⟩,(R u124 Z2285 124),Z3823⟩,⟨⟨Z343,Z5248,Z343,Z343⟩,⟨(R u29 Z1477 29),Z6848,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2586 49),Z4294⟩,⟨⟨(R u74 Z593 74),Z5407,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1799,(R (R (R Z7452 u16 16) u80 80) u128 128),Z1799,Z1799⟩,(R (R u124 Z3103 124) u128 128),(R Z4604 u102 102)⟩,⟨⟨Z996,(R Z5544 u106 106),Z996,Z996⟩,(R u39 Z1989 39),Z3566,Z4839⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5011,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1362,(R (R Z5796 u102 102) u106 106),Z1362,Z1362⟩,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R Z3990 u86 86)⟩,⟨⟨(R u70 Z392 70),(R Z5279 u102 102),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u29 Z1564 29),Z7145,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R Z2653 u56 56) u60 60),Z4384⟩,⟨⟨(R Z745 u16 16),(R (R Z5442 u86 86) u90 90),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1826,(R (R (R Z7488 u16 16) u80 80) u128 128),Z1826,Z1826⟩,Z3319,(R Z4738 u90 90)⟩,⟨⟨Z1024,(R (R Z5589 u90 90) u102 102),Z1024,Z1024⟩,Z2041,Z3617,(R Z4875 u102 102)⟩⟩,⟨⟨⟨Z166,Z5197,Z166,Z166⟩,⟨Z1408,Z6543,Z1408,Z1408⟩,(R u109 Z2411 109),Z4083⟩,⟨⟨Z525,Z5330,Z525,Z525⟩,⟨Z1604,(R (R Z7400 u16 16) u80 80),Z1604,Z1604⟩,(R u120 Z2820 120),(R Z4487 u106 106)⟩,⟨⟨Z894,(R (R (R Z5474 u86 86) u102 102) u106 106),Z894,Z894⟩,⟨Z1848,(R Z7572 u88 88),Z1848,Z1848⟩,Z3395,Z4778⟩,⟨⟨(R (R Z1091 u86 86) u117 117),(R (R Z5620 u90 90) u102 102),(R (R Z1091 u86 86) u117 117),(R (R Z1091 u86 86) u117 117)⟩,(R (R Z2160 u10 10) u58 58),Z3707,Z4936⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z5223,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1447,Z6799,Z1447,Z1447⟩,(R (R (R Z2484 u80 80) u110 110) u128 128),(R Z4220 u102 102)⟩,⟨⟨Z555,(R Z5364 u102 102),Z555,Z555⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u124 Z3031 124),Z4551⟩,⟨⟨Z971,(R Z5516 u90 90),Z971,Z971⟩,⟨Z1870,Z7699,Z1870,Z1870⟩,Z3498,Z4814⟩,⟨⟨Z1170,Z5666,Z1170,Z1170⟩,Z2240,Z3738,(R (R Z4959 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4991,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1226 u56 56),(R Z5720 u102 102),(R Z1226 u56 56),(R Z1226 u56 56)⟩,(R Z2290 u106 106),Z3861⟩,⟨⟨(R Z351 u103 103),Z5253,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1489 93),Z6863,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2602 113),(R (R Z4318 u86 86) u90 90)⟩,⟨⟨Z600,(R Z5420 u86 86),Z600,Z600⟩,⟨(R Z1813 u103 103),(R (R Z7457 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z3211,(R Z4652 u106 106)⟩,⟨⟨Z1000,(R (R Z5552 u102 102) u106 106),Z1000,Z1000⟩,(R u39 Z1996 39),Z3572,Z4844⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5022 u102 102) u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1374,(R Z5838 u106 106),Z1374,Z1374⟩,Z2382,(R Z4015 u102 102)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5293 u106 106),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u29 Z1568 29),(R (R Z7305 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u124 Z2662 124),Z4403⟩,⟨⟨Z750,(R Z5448 u86 86),Z750,Z750⟩,⟨Z1830,Z7495,Z1830,Z1830⟩,Z3335,(R Z4744 u106 106)⟩,⟨⟨Z1035,(R Z5597 u90 90),Z1035,Z1035⟩,(R u120 Z2073 120),Z3633,Z4893⟩⟩,⟨⟨⟨Z185,Z5207,Z185,Z185⟩,⟨Z1413,(R (R Z6779 u16 16) u80 80),Z1413,Z1413⟩,(R u109 Z2424 109),Z4103⟩,⟨⟨Z536,Z5339,Z536,Z536⟩,⟨Z1628,(R (R Z7405 u16 16) u80 80),Z1628,Z1628⟩,(R u120 (R u118 Z2869 118) 120),Z4516⟩,⟨⟨Z907,(R (R Z5488 u86 86) u106 106),Z907,Z907⟩,⟨Z1852,Z7589,Z1852,Z1852⟩,Z3422,Z4789⟩,⟨⟨(R Z1117 u54 54),(R (R Z5637 u90 90) u106 106),(R Z1117 u54 54),(R Z1117 u54 54)⟩,Z2197,Z3713,Z4941⟩⟩,⟨⟨⟨Z302,(R Z5228 u106 106),Z302,Z302⟩,⟨(R u124 Z1458 124),Z6807,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u49 Z2497 49),Z4251⟩,⟨⟨Z561,Z5372,Z561,Z561⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u124 Z3035 124),(R Z4563 u106 106)⟩,⟨⟨Z983,(R Z5523 u102 102),Z983,Z983⟩,⟨(R u45 (R u39 Z1886 39) 45),Z7735,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,Z3530,(R Z4819 u106 106)⟩,⟨⟨(R Z1195 u88 88),(R Z5674 u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2246,Z3758,(R Z4966 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4972 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1200,(R Z5692 u106 106),Z1200,Z1200⟩,Z2257,Z3763⟩,⟨⟨(R u39 Z320 39),(R Z5236 u90 90),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1470 29),Z6829,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2525 49),Z4266⟩,⟨⟨Z573,Z5381,Z573,Z573⟩,⟨Z1736,(R (R Z7438 u16 16) u80 80),Z1736,Z1736⟩,(R u124 (R u122 Z3082 122) 124),Z4587⟩,⟨⟨Z989,Z5532,Z989,Z989⟩,⟨(R (R Z1947 u6 6) u54 54),Z7748,(R (R Z1947 u6 6) u54 54),(R (R Z1947 u6 6) u54 54)⟩,Z3540,(R Z4827 u90 90)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4997,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1304 u90 90) u121 121),Z5738,(R (R Z1304 u90 90) u121 121),(R (R Z1304 u90 90) u121 121)⟩,(R u45 Z2303 45),Z3881⟩,⟨⟨Z363,Z5262,Z363,Z363⟩,⟨(R u29 Z1502 29),(R (R Z7069 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2613 113),(R Z4332 u86 86)⟩,⟨⟨(R Z616 u80 80),(R Z5430 u86 86),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1819,(R (R Z7468 u16 16) u80 80),Z1819,Z1819⟩,Z3237,Z4691⟩,⟨⟨Z1005,(R Z5567 u106 106),Z1005,Z1005⟩,Z2030,Z3589,Z4853⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5041 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1382,(R (R Z6313 u16 16) u80 80),Z1382,Z1382⟩,(R u45 (R u39 Z2393 39) 45),Z4059⟩,⟨⟨Z512,(R Z5317 u86 86),Z512,Z512⟩,⟨(R u93 Z1583 93),(R Z7333 u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u124 Z2674 124),(R Z4432 u90 90)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5457 u86 86) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1835,(R (R Z7511 u88 88) u128 128),Z1835,Z1835⟩,Z3353,(R Z4769 u86 86)⟩,⟨⟨(R Z1040 u88 88),(R Z5603 u90 90),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u45 Z2084 45),Z3675,(R Z4924 u90 90)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z5212 u86 86),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1419,(R (R Z6786 u16 16) u80 80),Z1419,Z1419⟩,Z2452,(R Z4203 u90 90)⟩,⟨⟨Z544,(R Z5351 u90 90),Z544,Z544⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R Z7413 u16 16) u80 80),(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,Z3011,(R Z4528 u106 106)⟩,⟨⟨Z941,(R Z5502 u86 86),Z941,Z941⟩,⟨Z1863,(R Z7641 u88 88),Z1863,Z1863⟩,Z3460,(R Z4803 u86 86)⟩,⟨⟨Z1154,(R Z5654 u102 102),Z1154,Z1154⟩,Z2211,Z3721,Z4947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4979 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1206,(R Z5708 u102 102),Z1206,Z1206⟩,(R u124 Z2276 124),Z3794⟩,⟨⟨Z332,(R Z5242 u90 90),Z332,Z332⟩,⟨(R u29 Z1474 29),Z6840,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2576 49),Z4276⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R Z5397 u106 106),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨Z1765,(R (R Z7446 u16 16) u80 80),Z1765,Z1765⟩,(R u124 (R u122 Z3093 122) 124),(R Z4599 u102 102)⟩,⟨⟨Z993,Z5537,Z993,Z993⟩,⟨(R u39 Z1983 39),Z7799,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z3547,(R Z4833 u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5005 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1330 u10 10) u58 58),(R Z5760 u102 102),(R (R Z1330 u10 10) u58 58),(R (R Z1330 u10 10) u58 58)⟩,(R u45 Z2308 45),Z3885⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z5271,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z7080 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2626,Z4377⟩,⟨⟨Z724,(R (R (R Z5436 u86 86) u90 90) u106 106),Z724,Z724⟩,⟨Z1823,(R (R Z7477 u16 16) u80 80),Z1823,Z1823⟩,(R (R Z3261 u125 125) u128 128),Z4735⟩,⟨⟨Z1009,Z5580,Z1009,Z1009⟩,(R u39 Z2035 39),Z3613,Z4867⟩⟩,⟨⟨⟨Z162,(R Z5193 u86 86),Z162,Z162⟩,⟨Z1395,(R (R Z6341 u16 16) u80 80),Z1395,Z1395⟩,(R u45 (R u39 Z2397 39) 45),(R Z4071 u90 90)⟩,⟨⟨Z519,(R Z5322 u86 86),Z519,Z519⟩,⟨(R u93 Z1593 93),(R Z7382 u128 128),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2805,Z4471⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5464 u86 86) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1845,Z7532,Z1845,Z1845⟩,Z3366,Z4773⟩,⟨⟨(R u29 Z1050 29),(R Z5612 u90 90),(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R Z2157 u58 58),Z3683,(R Z4930 u106 106)⟩⟩,⟨⟨⟨(R Z218 u6 6),(R Z5217 u86 86),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1427,Z6793,Z1427,Z1427⟩,(R Z2459 u16 16),Z4215⟩,⟨⟨Z548,Z5358,Z548,Z548⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7421 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3019,Z4534⟩,⟨⟨Z968,(R (R Z5512 u90 90) u102 102),Z968,Z968⟩,⟨Z1867,Z7688,Z1867,Z1867⟩,Z3465,(R Z4808 u86 86)⟩,⟨⟨Z1164,Z5662,Z1164,Z1164⟩,Z2237,Z3733,(R Z4954 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4985 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1213,Z5716,Z1213,Z1213⟩,Z2286,Z3830⟩,⟨⟨(R Z348 u103 103),(R Z5249 u102 102),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1478 29),Z6850,(R u29 Z1478 29),(R u29 Z1478 29)⟩,(R u49 Z2587 49),Z4296⟩,⟨⟨(R u74 Z594 74),Z5411,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1800,(R (R Z7453 u16 16) u80 80),Z1800,Z1800⟩,(R u45 (R u29 Z3121 29) 45),(R Z4619 u102 102)⟩,⟨⟨Z997,Z5545,Z997,Z997⟩,(R u39 Z1990 39),Z3568,(R Z4840 u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5012 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1368,(R (R Z5801 u102 102) u106 106),Z1368,Z1368⟩,(R u45 Z2330 45),Z4006⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z5280 u102 102),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u29 Z1565 29),(R (R Z7298 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R (R Z2654 u56 56) u60 60),(R Z4387 u102 102)⟩,⟨⟨(R Z746 u16 16),(R Z5444 u86 86),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1827,(R Z7489 u88 88),Z1827,Z1827⟩,Z3320,Z4739⟩,⟨⟨Z1025,(R (R Z5591 u90 90) u106 106),Z1025,Z1025⟩,Z2043,Z3618,(R Z4883 u106 106)⟩⟩,⟨⟨⟨Z167,(R Z5199 u102 102),Z167,Z167⟩,⟨Z1409,Z6561,Z1409,Z1409⟩,(R u109 Z2412 109),(R Z4087 u102 102)⟩,⟨⟨Z528,(R Z5333 u106 106),Z528,Z528⟩,⟨Z1606,(R (R Z7401 u16 16) u80 80),Z1606,Z1606⟩,(R u120 Z2822 120),Z4495⟩,⟨⟨Z900,(R (R Z5475 u86 86) u102 102),Z900,Z900⟩,⟨Z1849,(R Z7576 u88 88),Z1849,Z1849⟩,Z3397,Z4779⟩,⟨⟨Z1096,(R (R Z5624 u90 90) u102 102),Z1096,Z1096⟩,(R (R Z2161 u10 10) u58 58),Z3708,(R Z4937 u86 86)⟩⟩,⟨⟨⟨(R u78 (R u70 Z275 70) 78),Z5224,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u124 Z1448 124),Z6800,(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R (R (R Z2485 u80 80) u110 110) u128 128),(R Z4227 u106 106)⟩,⟨⟨Z556,(R Z5366 u106 106),Z556,Z556⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u124 Z3032 124),Z4552⟩,⟨⟨Z980,(R Z5520 u90 90),Z980,Z980⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7705,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z3506,Z4815⟩,⟨⟨Z1172,Z5667,Z1172,Z1172⟩,Z2242,Z3739,(R Z4960 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4992,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1255 29),(R Z5724 u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2297 45),Z3866⟩,⟨⟨(R Z352 u103 103),Z5257,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1490 93),(R Z6873 u128 128),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2603 113),(R Z4322 u86 86)⟩,⟨⟨Z601,(R (R Z5422 u86 86) u102 102),Z601,Z601⟩,⟨(R Z1814 u103 103),(R (R Z7459 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z3216,(R Z4655 u106 106)⟩,⟨⟨Z1001,(R Z5553 u102 102),Z1001,Z1001⟩,(R u39 Z1998 39),Z3574,Z4848⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5023 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1376,(R Z5842 u106 106),Z1376,Z1376⟩,(R u45 Z2383 45),(R Z4023 u106 106)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z5297 u106 106),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u29 Z1569 29),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u124 Z2663 124),(R Z4422 u90 90)⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z5449 u86 86),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1831,(R Z7500 u128 128),Z1831,Z1831⟩,Z3337,Z4745⟩,⟨⟨(R Z1036 u88 88),(R Z5598 u90 90),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u120 Z2075 120),Z3642,Z4897⟩⟩,⟨⟨⟨Z186,(R Z5208 u86 86),Z186,Z186⟩,⟨Z1414,(R (R Z6780 u16 16) u80 80),Z1414,Z1414⟩,(R Z2433 u103 103),Z4119⟩,⟨⟨Z539,(R Z5341 u90 90),Z539,Z539⟩,⟨(R Z1629 u16 16),(R (R Z7409 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u120 Z2872 120),(R Z4519 u102 102)⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),(R (R Z5489 u86 86) u106 106),(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨Z1853,Z7590,Z1853,Z1853⟩,Z3433,Z4793⟩,⟨⟨(R (R Z1118 u6 6) u54 54),(R Z5638 u90 90),(R (R Z1118 u6 6) u54 54),(R (R Z1118 u6 6) u54 54)⟩,Z2198,Z3715,Z4942⟩⟩,⟨⟨⟨Z308,Z5229,Z308,Z308⟩,⟨(R u124 Z1459 124),Z6811,(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u49 Z2502 49),Z4252⟩,⟨⟨Z562,(R Z5373 u102 102),Z562,Z562⟩,⟨Z1723,(R (R (R Z7432 u16 16) u80 80) u88 88),Z1723,Z1723⟩,Z3042,(R Z4564 u106 106)⟩,⟨⟨Z984,(R Z5525 u106 106),Z984,Z984⟩,⟨(R (R (R Z1920 u102 102) u103 103) u117 117),Z7739,(R (R (R Z1920 u102 102) u103 103) u117 117),(R (R (R Z1920 u102 102) u103 103) u117 117)⟩,Z3531,Z4820⟩,⟨⟨(R Z1196 u88 88),(R Z5675 u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2247,Z3759,Z4967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4973,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1202,Z5693,Z1202,Z1202⟩,Z2260,Z3764⟩,⟨⟨Z328,(R (R Z5238 u90 90) u102 102),Z328,Z328⟩,⟨(R u29 Z1471 29),Z6830,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u49 Z2526 49),Z4270⟩,⟨⟨Z574,(R Z5384 u102 102),Z574,Z574⟩,⟨Z1737,(R (R Z7442 u16 16) u80 80),Z1737,Z1737⟩,(R u124 Z3086 124),Z4588⟩,⟨⟨Z990,(R Z5533 u102 102),Z990,Z990⟩,⟨(R (R Z1948 u6 6) u54 54),Z7750,(R (R Z1948 u6 6) u54 54),(R (R Z1948 u6 6) u54 54)⟩,Z3542,(R (R Z4829 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5001,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1309,Z5742,Z1309,Z1309⟩,(R u45 Z2304 45),Z3882⟩,⟨⟨Z372,Z5263,Z372,Z372⟩,⟨(R u29 Z1505 29),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2614 113),(R (R Z4343 u86 86) u106 106)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5432 u86 86) u90 90),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1820,(R (R Z7470 u16 16) u80 80),Z1820,Z1820⟩,(R (R Z3258 u125 125) u128 128),Z4692⟩,⟨⟨Z1006,(R Z5571 u106 106),Z1006,Z1006⟩,(R u39 Z2031 39),Z3591,Z4854⟩⟩,⟨⟨⟨Z141,Z5042,Z141,Z141⟩,⟨Z1383,(R (R Z6315 u16 16) u80 80),Z1383,Z1383⟩,(R u45 Z2394 45),(R Z4063 u86 86)⟩,⟨⟨Z513,(R (R Z5318 u86 86) u102 102),Z513,Z513⟩,⟨(R u93 Z1590 93),(R Z7341 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2693 49),(R (R Z4443 u90 90) u106 106)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5458 u86 86),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1836,Z7516,Z1836,Z1836⟩,Z3355,Z4770⟩,⟨⟨(R Z1041 u88 88),(R Z5607 u90 90),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u45 Z2089 45),Z3677,Z4925⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z5213 u86 86) u102 102),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1421,(R (R Z6787 u16 16) u80 80),Z1421,Z1421⟩,Z2456,Z4207⟩,⟨⟨Z545,(R Z5354 u102 102),Z545,Z545⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z7415 u16 16) u80 80),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,Z3012,Z4531⟩,⟨⟨Z959,(R Z5509 u90 90),Z959,Z959⟩,⟨Z1864,(R Z7644 u88 88),Z1864,Z1864⟩,Z3462,(R (R Z4804 u86 86) u102 102)⟩,⟨⟨Z1155,(R Z5656 u106 106),Z1155,Z1155⟩,Z2212,Z3722,Z4951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4980 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1207,(R Z5710 u106 106),Z1207,Z1207⟩,Z2277,Z3799⟩,⟨⟨Z334,(R Z5246 u90 90),Z334,Z334⟩,⟨(R u29 Z1475 29),Z6841,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2578 49),(R Z4287 u106 106)⟩,⟨⟨(R Z590 u16 16),(R Z5398 u106 106),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u39 Z1770 39),(R (R Z7447 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u124 (R u122 Z3094 122) 124),(R Z4602 u102 102)⟩,⟨⟨Z994,Z5541,Z994,Z994⟩,(R u39 Z1984 39),Z3563,(R Z4837 u90 90)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5006,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1333 u10 10) u58 58),(R Z5768 u106 106),(R (R Z1333 u10 10) u58 58),(R (R Z1333 u10 10) u58 58)⟩,(R u45 Z2312 45),Z3886⟩,⟨⟨(R u70 Z380 70),Z5276,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u29 Z1556 29),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R Z2651 u56 56),Z4378⟩,⟨⟨Z741,(R (R Z5437 u86 86) u90 90),Z741,Z741⟩,⟨Z1824,(R (R (R Z7478 u16 16) u80 80) u128 128),Z1824,Z1824⟩,(R Z3263 u125 125),(R Z4736 u86 86)⟩,⟨⟨Z1018,(R Z5587 u90 90),Z1018,Z1018⟩,(R u39 Z2037 39),Z3614,(R (R Z4869 u102 102) u106 106)⟩⟩,⟨⟨⟨Z164,Z5194,Z164,Z164⟩,⟨Z1400,(R (R Z6343 u16 16) u80 80),Z1400,Z1400⟩,(R u45 Z2398 45),Z4075⟩,⟨⟨Z522,(R Z5326 u86 86),Z522,Z522⟩,⟨(R u93 Z1594 93),(R (R Z7398 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u39 Z2807 39),Z4476⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5467 u86 86),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1846,(R Z7556 u128 128),Z1846,Z1846⟩,Z3370,(R Z4775 u102 102)⟩,⟨⟨(R u29 Z1051 29),(R (R (R Z5618 u90 90) u102 102) u106 106),(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R Z2158 u10 10),Z3684,Z4931⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z5221 u86 86),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1430,(R Z6794 u88 88),Z1430,Z1430⟩,(R Z2460 u16 16),Z4216⟩,⟨⟨Z550,Z5362,Z550,Z550⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z3020 u60 60),Z4535⟩,⟨⟨Z969,(R (R Z5514 u90 90) u106 106),Z969,Z969⟩,⟨Z1868,Z7690,Z1868,Z1868⟩,Z3467,(R Z4812 u86 86)⟩,⟨⟨Z1167,(R Z5663 u102 102),Z1167,Z1167⟩,Z2238,Z3735,(R Z4955 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4986 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1215,(R (R Z5718 u102 102) u106 106),Z1215,Z1215⟩,(R u124 Z2287 124),Z3854⟩,⟨⟨(R Z349 u103 103),(R Z5251 u106 106),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1480 29),Z6856,(R u29 Z1480 29),(R u29 Z1480 29)⟩,(R u49 Z2588 49),Z4310⟩,⟨⟨(R u74 Z595 74),(R (R Z5418 u86 86) u90 90),(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1811,(R (R Z7454 u16 16) u80 80),Z1811,Z1811⟩,(R u45 (R u29 Z3124 29) 45),(R Z4620 u102 102)⟩,⟨⟨Z998,Z5546,Z998,Z998⟩,(R u39 Z1994 39),Z3569,(R Z4842 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5016,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1369,(R Z5802 u102 102),Z1369,Z1369⟩,(R u45 Z2331 45),Z4007⟩,⟨⟨Z406,(R Z5284 u102 102),Z406,Z406⟩,⟨(R u29 Z1566 29),(R (R Z7299 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u124 (R u120 Z2659 120) 124),(R Z4395 u106 106)⟩,⟨⟨(R Z747 u16 16),(R (R Z5445 u86 86) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1828,Z7490,Z1828,Z1828⟩,Z3325,Z4740⟩,⟨⟨Z1029,(R Z5592 u90 90),Z1029,Z1029⟩,Z2045,Z3619,(R Z4888 u106 106)⟩⟩,⟨⟨⟨Z172,Z5202,Z172,Z172⟩,⟨Z1410,(R Z6565 u128 128),Z1410,Z1410⟩,(R u109 Z2420 109),(R Z4095 u106 106)⟩,⟨⟨Z530,Z5334,Z530,Z530⟩,⟨Z1624,(R (R Z7403 u16 16) u80 80),Z1624,Z1624⟩,(R (R Z2839 u103 103) u117 117),Z4514⟩,⟨⟨Z901,(R (R Z5476 u86 86) u102 102),Z901,Z901⟩,⟨Z1850,Z7582,Z1850,Z1850⟩,Z3399,Z4783⟩,⟨⟨Z1106,(R (R Z5632 u90 90) u106 106),Z1106,Z1106⟩,(R (R Z2162 u10 10) u58 58),Z3710,Z4938⟩⟩,⟨⟨⟨(R (R (R u70 (R Z296 u66 66) 70) u86 86) u102 102),Z5225,(R (R (R u70 (R Z296 u66 66) 70) u86 86) u102 102),(R (R (R u70 (R Z296 u66 66) 70) u86 86) u102 102)⟩,⟨(R u124 Z1449 124),(R Z6805 u128 128),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R (R (R Z2487 u80 80) u110 110) u128 128),Z4231⟩,⟨⟨Z557,Z5367,Z557,Z557⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u124 Z3033 124),(R Z4555 u102 102)⟩,⟨⟨Z981,Z5521,Z981,Z981⟩,⟨(R u45 Z1879 45),Z7733,(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z3527,Z4816⟩,⟨⟨Z1192,Z5671,Z1192,Z1192⟩,Z2243,Z3741,(R Z4961 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4993 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1260 29),(R Z5732 u106 106),(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u45 Z2298 45),Z3868⟩,⟨⟨Z353,Z5258,Z353,Z353⟩,⟨(R u93 Z1493 93),(R (R Z7053 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2604 113),(R Z4326 u86 86)⟩,⟨⟨(R u74 Z605 74),(R (R Z5424 u86 86) u106 106),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1815,(R (R (R Z7460 u16 16) u80 80) u128 128),Z1815,Z1815⟩,Z3232,(R Z4656 u106 106)⟩,⟨⟨Z1002,(R Z5554 u102 102),Z1002,Z1002⟩,(R u39 Z1999 39),Z3575,Z4849⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5024 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1377,Z5856,Z1377,Z1377⟩,(R u45 (R u39 Z2384 39) 45),Z4027⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5298,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u93 Z1580 93),Z7310,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u124 (R u120 Z2671 120) 124),(R Z4426 u90 90)⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z5453 u86 86),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1832,(R Z7501 u88 88),Z1832,Z1832⟩,Z3339,Z4746⟩,⟨⟨(R Z1037 u88 88),(R (R Z5599 u90 90) u102 102),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u120 Z2076 120),Z3671,Z4921⟩⟩,⟨⟨⟨Z187,(R (R Z5209 u86 86) u90 90),Z187,Z187⟩,⟨Z1415,(R (R Z6782 u16 16) u80 80),Z1415,Z1415⟩,Z2435,Z4120⟩,⟨⟨Z541,(R (R Z5343 u90 90) u102 102),Z541,Z541⟩,⟨(R Z1630 u16 16),(R (R (R Z7410 u16 16) u80 80) u128 128),(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u120 (R u118 Z2878 118) 120),(R Z4520 u102 102)⟩,⟨⟨(R (R (R Z933 u66 66) u90 90) u114 114),(R (R Z5493 u86 86) u106 106),(R (R (R Z933 u66 66) u90 90) u114 114),(R (R (R Z933 u66 66) u90 90) u114 114)⟩,⟨Z1854,Z7605,Z1854,Z1854⟩,Z3434,Z4794⟩,⟨⟨(R (R Z1119 u6 6) u54 54),(R Z5642 u90 90),(R (R Z1119 u6 6) u54 54),(R (R Z1119 u6 6) u54 54)⟩,Z2199,Z3716,(R Z4943 u102 102)⟩⟩,⟨⟨⟨(R u39 Z309 39),Z5230,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R Z1460 u90 90),Z6812,(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u49 Z2505 49),(R Z4254 u86 86)⟩,⟨⟨Z563,(R Z5375 u106 106),Z563,Z563⟩,⟨Z1729,(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),Z1729,Z1729⟩,Z3044,Z4567⟩,⟨⟨Z985,Z5526,Z985,Z985⟩,⟨Z1925,(R Z7740 u128 128),Z1925,Z1925⟩,Z3533,Z4821⟩,⟨⟨(R Z1197 u88 88),(R Z5679 u102 102),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2249,Z3760,Z4968⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19677 ok19677)
