import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s17922 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659958689846) (lf 57349) (lf 57349)) (lf 65424767508519) (lf 12987084341976450695248) (lf 7084234350616960499728)) (node (node (lf 25840603766799) (lf 8560117987306438590472) (lf 25840603766799) (lf 25840603766799)) (lf 11806492703664705601592) (lf 132507192090799) (lf 8855148807692109463576)) (node (node (lf 100615985488007) (lf 130854232637496) (lf 100615985488007) (lf 100615985488007)) (lf 128107668971721) (lf 70927023611969) (lf 100066161770526)) (node (lf 1053937981860438154) (lf 103367511432038939215151174) (lf 3522881) (lf 139653010145376))) (node (node (node (lf 4764852231) (lf 131954281152576) (lf 4764852231) (lf 4764852231)) (lf 9076653869361651826838) (lf 7449944167) (lf 109960827043856)) (node (node (lf 783713206178758790) (lf 9076842994153359736840) (lf 783713206178758790) (lf 783713206178758790)) (lf 13691846853) (lf 62129454063665) (lf 8855220865286147522584)) (node (node (lf 1261056277933662216) (lf 135253889826896) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 12249052440094493458500) (lf 3244303) (lf 9371864810638310735902)) (node (lf 61026049777679) (lf 6510288921) (lf 3391829) (lf 7527172396562072010796))) (node (node (node (lf 9739988966106397196292) (lf 131955086458956) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 94905178124558540946620442) (lf 16577781927) (lf 7527055287578597376016)) (node (node (lf 1204243) (lf 108861718052886) (lf 1204243) (lf 1204243)) (lf 1646665) (lf 69826975162455) (lf 131951596797976)) (node (node (lf 10551960965571011592206) (lf 7969876242132420296752) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 62128917192777) (lf 3162407) (lf 139649520484396)) (node (lf 26941189365777) (lf 778323) (lf 3408225) (lf 7896026214343152943150))) (node (node (node (lf 1171595) (lf 7674521149379438624776) (lf 1171595) (lf 1171595)) (lf 8523341871) (lf 16040943819) (lf 9371810759746200797200)) (node (node (lf 47830836371475) (lf 1048612) (lf 47830836371475) (lf 47830836371475)) (lf 57729259970569) (lf 1908921) (lf 6420241643651337650206)) (node (node (lf 100617059360903) (lf 8560226106682844512324) (lf 100617059360903) (lf 100617059360903)) (lf 712787) (lf 3506485) (lf 117660629778496)) (node (lf 864788446912544912) (lf 8523604055) (lf 3375473) (lf 131953073193006)))) (node (node (node (node (lf 1204363) (lf 9371909859828724056118) (lf 1204363) (lf 1204363)) (lf 93694038668630720082395158) (lf 15101313240) (lf 9371630615761105649680)) (node (node (lf 87420906365067) (lf 8560172030501967134728) (lf 87420906365067) (lf 87420906365067)) (lf 106115624272048) (lf 140203773485231) (lf 131951596797976)) (node (node (lf 7895918115861830975622) (lf 118760409858116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8560262142083443769540) (lf 3293443) (lf 7379562407478526738462)) (node (lf 11068316686594672508964) (lf 122610110881991) (lf 3162439) (lf 8855220876281263800364))) (node (node (node (lf 9597689991) (lf 9372026958916594040896) (lf 9597689991) (lf 9597689991)) (lf 3825655833) (lf 7449927751) (lf 139647641436176)) (node (node (lf 44533509398543) (lf 96766553096206) (lf 44533509398543) (lf 44533509398543)) (lf 1468220762355195910) (lf 16175194321) (lf 7379562404179991855128)) (node (node (lf 101715094462601) (lf 135254426697816) (lf 101715094462601) (lf 101715094462601)) (lf 14027432139) (lf 3408153) (lf 139648580960286)) (node (lf 97318524477583) (lf 15101272279) (lf 3539285) (lf 7896125292435443646508))) (node (node (node (lf 9740205143287027277828) (lf 9372026965513663807564) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 12752142506) (lf 1621353597059760200) (lf 9371729694952907980816)) (node (node (lf 12013723795) (lf 135249997512726) (lf 12013723795) (lf 12013723795)) (lf 40136939708425) (lf 17114783927) (lf 8855446045267516456984)) (node (node (lf 104464276177038) (lf 972874285125926960) (lf 104464276177038) (lf 104464276177038)) (lf 123709085556937) (lf 3375405) (lf 117659421818926)) (node (lf 62125695688721) (lf 614427) (lf 3514795) (lf 105564793733166))) (node (node (node (lf 13624270987) (lf 108860778528776) (lf 13624270987) (lf 13624270987)) (lf 12953575583) (lf 1925293) (lf 9371846788543219826704)) (node (node (lf 84023517546404981246148614) (lf 130853024677926) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 57730333745161) (lf 1007723) (lf 8855211861385427648542)) (node (node (lf 126456052433063) (lf 972885280242204740) (lf 126456052433063) (lf 126456052433063)) (lf 1531274456747098180) (lf 3506487) (lf 117661166649416)) (node (lf 1080969475564863632) (lf 17114603743) (lf 3449251) (lf 9372026949020989390894)))) (node (node (node (node (lf 4630814725) (lf 9371846814931498893376) (lf 4630814725) (lf 4630814725)) (lf 135802505339063) (lf 1594336947366314084) (lf 6715326490739862650896)) (node (node (lf 96217938927759) (lf 7969885227341442498568) (lf 96217938927759) (lf 96217938927759)) (lf 5167980613) (lf 1144046262788374702) (lf 94568200896536)) (node (node (lf 7896026205551422750854) (lf 114362497499206) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8560262142083443769480) (lf 3178761) (lf 8265006123018195828766)) (node (lf 1417387) (lf 9076770979996205891734) (lf 3293511) (lf 7896026213243641315372))) (node (node (node (lf 10134610055) (lf 9371864833728054919240) (lf 10134610055) (lf 10134610055)) (lf 106115288719513) (lf 16040927463) (lf 7379472327789397770256)) (node (node (lf 11879456911) (lf 135249460641806) (lf 11879456911) (lf 11879456911)) (lf 118210990497927) (lf 16175145137) (lf 8855301930079440338968)) (node (node (lf 119309428007049) (lf 15570305128) (lf 119309428007049) (lf 119309428007049)) (lf 1679557) (lf 3408159) (lf 95669054717996)) (node (lf 131403384938639) (lf 15101272265) (lf 3277145) (lf 139649520484396))) (node (node (node (lf 83572548509830) (lf 139654083887216) (lf 83572548509830) (lf 83572548509830)) (lf 1564735) (lf 15638257865) (lf 100065222246416)) (node (node (lf 17044108140563) (lf 7969786155846221561878) (lf 17044108140563) (lf 17044108140563)) (lf 57730333745223) (lf 140204310192311) (lf 100066161770526)) (node (node (lf 999903581552427150) (lf 8560172056890246201400) (lf 999903581552427150) (lf 999903581552427150)) (lf 123709085524113) (lf 3506477) (lf 112162400469046)) (node (lf 62126769446929) (lf 14899888330) (lf 3539301) (lf 9371810776238875213870))) (node (node (node (lf 1679499) (lf 130851011411976) (lf 1679499) (lf 1679499)) (lf 17114325175) (lf 131957100478636) (lf 117657408552976)) (node (node (lf 87421443301511) (lf 107763951239216) (lf 87421443301511) (lf 87421443301511)) (lf 119311039013063) (lf 115457138711704186097745982) (lf 7379481342685233922078)) (node (node (lf 1400875) (lf 8560226107782356140102) (lf 1400875) (lf 1400875)) (lf 186923151409220) (lf 3391803) (lf 117661435084876)) (node (lf 12282388627) (lf 17114587295) (lf 3359103) (lf 7896071254737473241142)))) (node (node (node (node (lf 2617319431) (lf 8855355995265201438784) (lf 2617319431) (lf 2617319431)) (lf 7010591510958326464662) (lf 7047258149) (lf 9371657637358869921808)) (node (node (lf 711647915559436422) (lf 8560226073697495678984) (lf 711647915559436422) (lf 711647915559436422)) (lf 6778560517) (lf 62129856913457) (lf 7379481339386699038744)) (node (node (lf 48932092846103) (lf 135253218738246) (lf 48932092846103) (lf 48932092846103)) (lf 128656552321162) (lf 3293449) (lf 9371846796239801221150)) (node (lf 61026184060967) (lf 6510288983) (lf 3490125) (lf 7896071249239915102252))) (node (node (node (lf 13355901063) (lf 8855401035659521736776) (lf 13355901063) (lf 13355901063)) (lf 105565532897432) (lf 16577847527) (lf 9371720687753653223440)) (node (node (lf 14026940553) (lf 9076590795872761413646) (lf 14026940553) (lf 14026940553)) (lf 117661167575174) (lf 7718199347) (lf 112160387203096)) (node (node (lf 1302559) (lf 6789194543922755797030) (lf 1302559) (lf 1302559)) (lf 44535388905489) (lf 3522847) (lf 1409068)) (node (lf 8781505959783715618958) (lf 1008925627905540248) (lf 3490139) (lf 7084369475098456277038))) (node (node (node (lf 109961364504713) (lf 118755846742104) (lf 109961364504713) (lf 109961364504713)) (lf 8523358271) (lf 13355992209000575352874) (lf 7527136352371890192400)) (node (node (lf 47830836387863) (lf 8560172038198548529174) (lf 47830836387863) (lf 47830836387863)) (lf 57729796874309) (lf 2023641) (lf 1294366)) (node (node (lf 1315106069726666756) (lf 7969885260326791331908) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 1008921229187940496) (lf 3375413) (lf 139650191573046)) (node (lf 132503030849681) (lf 1826911) (lf 3342697) (lf 7896125293534955274286))) (node (node (node (lf 112161729937546) (lf 7305703361494888349704) (lf 112161729937546) (lf 112161729937546)) (lf 9371810785588483047582) (lf 69826438324271) (lf 9372026932528314974224)) (node (node (lf 118207768879239) (lf 127555160834096) (lf 118207768879239) (lf 118207768879239)) (lf 119310502125705) (lf 140204243140798) (lf 8855220868584682405918)) (node (node (lf 10994736874783114616842) (lf 972891877311971408) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 48934106488855) (lf 3375425) (lf 1835104)) (node (lf 169328817668146) (lf 70925010280529) (lf 3506559) (lf 112162400469046))))) (node (node (node (node (node (lf 1161938600137375748) (lf 131953610063926) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 65424767508503) (lf 12987084341976450662480) (lf 7526956208386795044880)) (node (node (lf 25840603750411) (lf 7305793433487435923464) (lf 25840603750411) (lf 25840603750411)) (lf 11806492703664705601584) (lf 140203907735783) (lf 9371657641756916432920)) (node (node (lf 118208171532423) (lf 135252279214136) (lf 118208171532423) (lf 118208171532423)) (lf 119311039013001) (lf 70926084087873) (lf 7896026205547059920926)) (node (lf 1417261) (lf 103366625961301253300994070) (lf 3547567) (lf 139654083887216))) (node (node (node (lf 2617434119) (lf 139650862661696) (lf 2617434119) (lf 2617434119)) (lf 9076653868811560468630) (lf 7047274567) (lf 112159850332176)) (node (node (lf 1187857) (lf 1044909888931430408) (lf 1187857) (lf 1187857)) (lf 1638597) (lf 13577380161132323012656) (lf 9371729699350954491928)) (node (node (lf 10268893321) (lf 13959692368) (lf 10268893321) (lf 10268893321)) (lf 1495239061920104516) (lf 3293455) (lf 117658348077086)) (node (lf 91276186993368266130636814) (lf 5973286937) (lf 3424597) (lf 109962706092076))) (node (node (node (lf 9740205138888510980100) (lf 139651667968076) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1564851) (lf 15503777959) (lf 95667175669776)) (node (node (lf 1237139) (lf 114359276273686) (lf 1237139) (lf 1237139)) (lf 44535120453701) (lf 69826975031351) (lf 139648178307096)) (node (node (lf 10551960982613777399830) (lf 7969885249331675054128) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 53331750363153) (lf 3309863) (lf 105564793733166)) (node (lf 62125695688749) (lf 778315) (lf 3440993) (lf 9371765740242601426990))) (node (node (node (lf 1400971) (lf 8559964864919107715080) (lf 1400971) (lf 1400971)) (lf 8523341855) (lf 16040943787) (lf 7527172381168909221904)) (node (node (lf 30238650327047) (lf 96768163708966) (lf 30238650327047) (lf 30238650327047)) (lf 57730333810761) (lf 1777849) (lf 7527046288075924013086)) (node (node (lf 127005875364007) (lf 9076734940747651481668) (lf 127005875364007) (lf 127005875364007)) (lf 14430134419) (lf 3522869) (lf 131954281152576)) (node (lf 1080961229026328720) (lf 6376054815) (lf 3457393) (lf 139649654702126)))) (node (node (node (node (lf 9799024774) (lf 9372026953419035902006) (lf 9799024774) (lf 9799024774)) (lf 93696104730989123407855638) (lf 15101313232) (lf 86871082516496)) (node (node (lf 96216999387275) (lf 9076680864566774104072) (lf 96216999387275) (lf 96216999387275)) (lf 12953567416) (lf 140203773452463) (lf 139648178307096)) (node (node (lf 7896026205551489900690) (lf 127556503011396) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 7969930299079227113608) (lf 3449251) (lf 7527136360068471586846)) (node (lf 1351112876781576234) (lf 119311441649815) (lf 3211591) (lf 7084369473998944649260))) (node (node (node (lf 10134560903) (lf 112163608428616) (lf 10134560903) (lf 10134560903)) (lf 35737953558553) (lf 7449927719) (lf 6420241635954756255760)) (node (node (lf 44533509398537) (lf 114358739402766) (lf 44533509398537) (lf 44533509398537)) (lf 1468229558448218118) (lf 16175194289) (lf 7527136356769936703512)) (node (node (lf 119307280507017) (lf 14496563288) (lf 119307280507017) (lf 119307280507017)) (lf 1679563) (lf 3424537) (lf 8855401012569777553438)) (node (lf 131403519221927) (lf 14564384969) (lf 3359063) (lf 9371864818334892130348))) (node (node (node (lf 84122371432583) (lf 123159664394326) (lf 84122371432583) (lf 84122371432583)) (lf 532541) (lf 1621357445551800392) (lf 7084369458605781860368)) (node (node (lf 1253523) (lf 10067378198) (lf 1253523) (lf 1253523)) (lf 48933703852103) (lf 16577781975) (lf 9372026936926361485336)) (node (node (lf 122056462221454) (lf 1071953476928258096) (lf 122056462221454) (lf 122056462221454)) (lf 132506252353741) (lf 3391789) (lf 123156980039726)) (node (lf 35737416605713) (lf 104576584825608356753915930) (lf 3539297) (lf 7896071250339426730030))) (node (node (node (lf 1187979) (lf 114358336749576) (lf 1187979) (lf 1187979)) (lf 17114341567) (lf 1974477) (lf 112159850332176)) (node (node (lf 87421443301523) (lf 135251071254566) (lf 87421443301523) (lf 87421443301523)) (lf 114912455614661) (lf 2089087) (lf 9371720695450234617886)) (node (node (lf 126455515504774) (lf 9076843027138708570180) (lf 126455515504774) (lf 126455515504774)) (lf 1531274456747098180) (lf 3522871) (lf 123158724870216)) (node (lf 450611) (lf 15101321375) (lf 3187075) (lf 7379562420672666271798)))) (node (node (node (node (lf 1105927) (lf 112163071557696) (lf 1105927) (lf 1105927)) (lf 101717107859607) (lf 1925351) (lf 7084261372214724771856)) (node (node (lf 96217938911371) (lf 8560181037701221892104) (lf 96217938911371) (lf 96217938911371)) (lf 6778626117) (lf 1144046262788341934) (lf 8855211858086892765208)) (node (node (lf 1253401) (lf 118760544075846) (lf 1253401) (lf 1253401)) (lf 8560262142083443753096) (lf 3211529) (lf 8855301933377975222302)) (node (lf 1450157) (lf 9076798002144061472918) (lf 3342663) (lf 9371765739143089799212))) (node (node (node (lf 11208351879) (lf 117661166649416) (lf 11208351879) (lf 11208351879)) (lf 12953526455) (lf 16577798375) (lf 7527046280379342618640)) (node (node (lf 14026940559) (lf 9530507278) (lf 14026940559) (lf 14026940559)) (lf 127007083520135) (lf 16174948529) (lf 9371810764144247308312)) (node (node (lf 972878684850667656) (lf 135255903092846) (lf 972878684850667656) (lf 972878684850667656)) (lf 1712209) (lf 3440927) (lf 105564659515436)) (node (lf 7010555477762724118670) (lf 123709622395033) (lf 3359067) (lf 8855401020266358947884))) (node (node (node (lf 900803498022609030) (lf 9372026971011221946454) (lf 900803498022609030) (lf 900803498022609030)) (lf 4362592311) (lf 16175145161) (lf 8855256889685120040976)) (node (node (lf 30238247673875) (lf 9076590800270807924758) (lf 30238247673875) (lf 30238247673875)) (lf 48933166964745) (lf 135805189939383) (lf 105563719991326)) (node (node (lf 3020201989) (lf 8560226100085774745656) (lf 3020201989) (lf 3020201989)) (lf 132505178546321) (lf 3522861) (lf 1490998)) (node (lf 106114751783085) (lf 794717) (lf 3178857) (lf 7896107279136445759534))) (node (node (node (lf 1417361) (lf 135249057988616) (lf 1417361) (lf 1417361)) (lf 12819226783) (lf 1957999) (lf 123154966773776)) (node (node (lf 100615985504407) (lf 108863462883376) (lf 100615985504407) (lf 100615985504407)) (lf 128107132035271) (lf 115457101795695841518534718) (lf 7527055295275178770462)) (node (node (lf 3154485291) (lf 8560262136579375169606) (lf 3154485291) (lf 3154485291)) (lf 186923151458372) (lf 3506491) (lf 123158993305676)) (node (lf 12215279762) (lf 1144037465621446814) (lf 3383707) (lf 9371810780636921724982)))) (node (node (node (node (lf 4764803079) (lf 9371864829330008408128) (lf 4764803079) (lf 4764803079)) (lf 9076653869361651925158) (lf 6778560549) (lf 94567664025616)) (node (node (lf 783705509597364358) (lf 9076734907762302648328) (lf 783705509597364358) (lf 783705509597364358)) (lf 11953940561512800755716) (lf 70926084202577) (lf 7527055291976643887128)) (node (node (lf 48932092846089) (lf 118761215164496) (lf 48932092846089) (lf 48932092846089)) (lf 1679437) (lf 3326217) (lf 112160789856286)) (node (lf 61026184060943) (lf 5973401625) (lf 3539277) (lf 8265006130714777223212))) (node (node (node (lf 13356032135) (lf 9372026963314640552008) (lf 13356032135) (lf 13356032135)) (lf 516157) (lf 16040911047) (lf 6715398548333900709904)) (node (node (lf 14027202705) (lf 792711608333107214) (lf 14027202705) (lf 14027202705)) (lf 126457260597382) (lf 2023543) (lf 8855355973274968883224)) (node (node (lf 34636696838159) (lf 9076590809066900946982) (lf 34636696838159) (lf 34636696838159)) (lf 62128917192781) (lf 3178789) (lf 117659287601196)) (node (lf 8781505959233624260750) (lf 778333) (lf 3539291) (lf 7379517380278345973806))) (node (node (node (lf 1138699) (lf 78074452492296) (lf 1138699) (lf 1138699)) (lf 4228309023) (lf 1958123) (lf 105562780467216)) (node (node (lf 30238247673863) (lf 8560226081394077073430) (lf 30238247673863) (lf 30238247673863)) (lf 44535120437257) (lf 2023609) (lf 117658348077086)) (node (node (lf 1368103) (lf 8560181070686570725444) (lf 1368103) (lf 1368103)) (lf 1080978823225868432) (lf 3391797) (lf 109964048269376)) (node (lf 106114751766673) (lf 6510338135) (lf 3391851) (lf 8855355985369596788782))) (node (node (node (lf 1171471) (lf 7969786148149640167432) (lf 1171471) (lf 1171471)) (lf 1581121) (lf 69826438291503) (lf 6420178589958019465240)) (node (node (lf 118209782161559) (lf 130853695766576) (lf 118209782161559) (lf 118209782161559)) (lf 128106595147913) (lf 140203706269886) (lf 9371729702649489375262)) (node (node (lf 11745468587) (lf 9076843033735778336848) (lf 11745468587) (lf 11745468587)) (lf 65426915254295) (lf 3408193) (lf 1966192)) (node (lf 169328817668132) (lf 106390194929471084095537232) (lf 3539327) (lf 7896125297933001785398))))) (node (node (node (node (node (lf 1138823) (lf 139650191573046) (lf 1138823) (lf 1138823)) (lf 65424633258007) (lf 12987084341976316444752) (lf 83572547584016)) (node (node (lf 25840603750407) (lf 7674728314962298044424) (lf 25840603750407) (lf 25840603750407)) (lf 11806492703664705568816) (lf 132507192058031) (lf 109961363914776)) (node (node (lf 118209782210711) (lf 108864805060676) (lf 118209782210711) (lf 118209782210711)) (lf 128107132035209) (lf 3195139) (lf 8855256897381701435422)) (node (lf 26941055131685) (lf 103367511432038939215151126) (lf 3178821) (lf 95669054717996))) (node (node (node (lf 4764917767) (lf 8855401031261475225664) (lf 4764917767) (lf 4764917767)) (lf 1515577) (lf 7047274535) (lf 1179664)) (node (node (lf 26939175854089) (lf 6493929531958414721038) (lf 26939175854089) (lf 26939175854089)) (lf 1671365) (lf 13577380161131920359472) (lf 7527091320773662916632)) (node (node (lf 12416393367) (lf 127557845188696) (lf 12416393367) (lf 12416393367)) (lf 1495245659191222346) (lf 3457297) (lf 123155906297886)) (node (lf 91277957943850287122169870) (lf 53332287234073) (lf 3473749) (lf 7896107278036934131756))) (node (node (node (lf 9740205143286557491204) (lf 8855401037858544992332) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1564843) (lf 9076870068535266164902) (lf 7895990169053459496976)) (node (node (lf 1466515) (lf 118757322850326) (lf 1466515) (lf 1466515)) (lf 48933166964805) (lf 17114783975) (lf 8855401009271242670104)) (node (node (lf 10551960982613777399822) (lf 7969930285327948841008) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 62128917192721) (lf 3326247) (lf 109962840309806)) (node (lf 35737416622097) (lf 680011) (lf 3473761) (lf 7379562416274619760686))) (node (node (node (lf 1663115) (lf 96766150443016) (lf 1663115) (lf 1663115)) (lf 12953575607) (lf 1974507) (lf 109960827043856)) (node (node (lf 47830836371463) (lf 114360350015526) (lf 47830836371463) (lf 47830836371463)) (lf 48933703852041) (lf 135255501242552) (lf 94568603549726)) (node (node (lf 127005338427527) (lf 936856483223175236) (lf 127005338427527) (lf 127005338427527)) (lf 14363025554) (lf 3359031) (lf 112163608428616)) (node (lf 8855301943827497320592) (lf 8523603999) (lf 3482023) (lf 8855401021365870575662)))) (node (node (node (node (lf 2483101701) (lf 7527172407557188288576) (lf 2483101701) (lf 2483101701)) (lf 101717107957911) (lf 15101264080) (lf 6346391609265000529936)) (node (node (lf 87420906365063) (lf 882780302345797640) (lf 87420906365063) (lf 87420906365063)) (lf 12953567408) (lf 1144046262788374758) (lf 6420241640352802766872)) (node (node (lf 7896026202252887867526) (lf 135253084520516) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8560226109437932765320) (lf 3482023) (lf 105563719991326)) (node (lf 11879686315) (lf 135804116066455) (lf 3227975) (lf 7527091331768779194412))) (node (node (node (lf 11208302727) (lf 7896125307828606435400) (lf 11208302727) (lf 11208302727)) (lf 4362543129) (lf 7986798631) (lf 6715389541134645952528)) (node (node (lf 1225023082331250702) (lf 118756785979406) (lf 1225023082331250702) (lf 1225023082331250702)) (lf 12027736550504451858438) (lf 132507192074449) (lf 105563317338136)) (node (node (lf 12416393353) (lf 130857453863016) (lf 12416393353) (lf 12416393353)) (lf 14027432133) (lf 3490073) (lf 9371909846634584522782)) (node (lf 131403384971407) (lf 119311441666201) (lf 3424599) (lf 117659287601196))) (node (node (node (lf 110511187370119) (lf 131955757547606) (lf 110511187370119) (lf 110511187370119)) (lf 4362575917) (lf 1621357445551784008) (lf 7379517363785671557136)) (node (node (lf 1245330) (lf 6494001593950499291158) (lf 1245330) (lf 1245330)) (lf 57729796874311) (lf 16577781943) (lf 94568603549726)) (node (node (lf 122058542669974) (lf 1107982273947287600) (lf 122058542669974) (lf 122058542669974)) (lf 123709085556881) (lf 3440941) (lf 139649654702126)) (node (lf 62126769446957) (lf 1827027) (lf 3195235) (lf 8265006131814288850990))) (node (node (node (lf 13758505099) (lf 118756383326216) (lf 13758505099) (lf 13758505099)) (lf 12819292335) (lf 1974445) (lf 8855355968876922372112)) (node (node (lf 100615582834835) (lf 11141120038) (lf 100615582834835) (lf 100615582834835)) (lf 128106595147973) (lf 70927023792239) (lf 6715398556030482104350)) (node (node (lf 126456052375686) (lf 1044942874280263748) (lf 126456052375686) (lf 126456052375686)) (lf 186923151458386) (lf 3277113) (lf 131954818023496)) (node (lf 417811) (lf 17114587351) (lf 3219847) (lf 7527136373262611120182)))) (node (node (node (node (lf 1006706695) (lf 7896125303430559924288) (lf 1006706695) (lf 1006706695)) (lf 135802102669463) (lf 1917158) (lf 86871082516496)) (node (node (lf 96217938911367) (lf 891787501600555016) (lf 96217938911367) (lf 96217938911367)) (lf 5167947781) (lf 1974385) (lf 6715398552731947221016)) (node (node (lf 31337759301641) (lf 127556637229126) (lf 31337759301641) (lf 31337759301641)) (lf 7181279307) (lf 3227913) (lf 9371810767442782191646)) (node (lf 1433647) (lf 9076798001593970114710) (lf 3391821) (lf 7527136367765052981292))) (node (node (node (lf 13355835527) (lf 131954818023496) (lf 13355835527) (lf 13355835527)) (lf 12416639129) (lf 15638257863) (lf 94567664025616)) (node (node (lf 114908697059465) (lf 6494001589552452780046) (lf 114908697059465) (lf 114908697059465)) (lf 127008023044231) (lf 132506789224625) (lf 8855337958876459368472)) (node (node (lf 253979) (lf 15972958318) (lf 253979) (lf 253979)) (lf 53331750395977) (lf 3473695) (lf 109962706092076)) (node (lf 8781442908838841073806) (lf 15101272217) (lf 3391835) (lf 9371909854331165917228))) (node (node (node (lf 109960827576454) (lf 16509747227) (lf 109960827576454) (lf 109960827576454)) (lf 4362592303) (lf 131957033582792) (lf 9371765723749927010320)) (node (node (lf 17044108140551) (lf 792716006379618326) (lf 17044108140551) (lf 17044108140551)) (lf 57729259986953) (lf 1144050110474928310) (lf 109961766567966)) (node (node (lf 6778363941) (lf 936849886153408568) (lf 6778363941) (lf 6778363941)) (lf 132506252353681) (lf 3359023) (lf 117659958689846)) (node (lf 106114751783057) (lf 6510321741) (lf 3211625) (lf 9371846805035894243374))) (node (node (node (lf 1679505) (lf 9127854088) (lf 1679505) (lf 1679505)) (lf 17114325167) (lf 69826572574827) (lf 131951059927056)) (node (node (lf 118208171548823) (lf 114361021104176) (lf 118208171548823) (lf 118208171548823)) (lf 114912455614601) (lf 140204243271902) (lf 95668115193886)) (node (node (lf 3020251147) (lf 1044943973791891526) (lf 3020251147) (lf 3020251147)) (lf 1761367) (lf 3522875) (lf 139651667968076)) (node (lf 3825623077) (lf 1843297) (lf 3408255) (lf 109963377180726)))) (node (node (node (node (lf 1543626759) (lf 117660629778496) (lf 1543626759) (lf 1543626759)) (lf 9076653869361651925142) (lf 1603338648727093284) (lf 95667175669776)) (node (node (lf 783713206245908618) (lf 936823497874341896) (lf 783713206245908618) (lf 783713206245908618)) (lf 13691846853) (lf 62129856716849) (lf 95667712540696)) (node (node (lf 1261056275853262856) (lf 127557308317776) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 44535388921925) (lf 3522827) (lf 7896125284738862252062)) (node (lf 61026049810471) (lf 53332287348761) (lf 3244369) (lf 8855301941074556616748))) (node (node (node (lf 1122313) (lf 117661435084876) (lf 1122313) (lf 1122313)) (lf 516139) (lf 16040911015) (lf 7084333429808762830864)) (node (node (lf 114910844559497) (lf 936826796409225230) (lf 114910844559497) (lf 114910844559497)) (lf 1035945575462789254) (lf 69826975260759) (lf 9371864807339775852568)) (node (node (lf 52228882882575) (lf 9076626843361478115376) (lf 52228882882575) (lf 52228882882575)) (lf 53331750395921) (lf 3195173) (lf 123156845821996)) (node (lf 1450033) (lf 761939) (lf 3318163) (lf 7527091332868290822190))) (node (node (node (lf 2885804043) (lf 82472499068936) (lf 2885804043) (lf 2885804043)) (lf 8523341879) (lf 1925323) (lf 8265006115321614434320)) (node (node (lf 47832447000599) (lf 13959299108) (lf 47832447000599) (lf 47832447000599)) (lf 57730333745221) (lf 16577798329) (lf 131951999451166)) (node (node (lf 1324114368627269638) (lf 891820486949388356) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 1080987069898653840) (lf 3424565) (lf 112163071557696)) (node (lf 132504104607917) (lf 8523620447) (lf 3162479) (lf 9371864819434403758126))) (node (node (node (lf 17043571204107) (lf 7231952413996934955016) (lf 17043571204107) (lf 17043571204107)) (lf 70922862534705) (lf 13503521126143666995246) (lf 7526983234382605828120)) (node (node (lf 100615985488019) (lf 135251742343216) (lf 100615985488019) (lf 100615985488019)) (lf 128107132035269) (lf 70927023743073) (lf 7084369466302363254814)) (node (node (lf 11745452171) (lf 1044949471350030416) (lf 11745452171) (lf 11745452171)) (lf 65426781003799) (lf 3473729) (lf 131955757547606)) (node (lf 1499191) (lf 12986944728738600517712) (lf 5829855753602429288464) (lf 8855355989767643299894))))) (node (node (node (node (node (lf 1204359) (lf 8855401025763917086774) (lf 1204359) (lf 1204359)) (lf 65424633159703) (lf 123710025179345) (lf 8855121781696298680336)) (node (node (lf 9961448974183116652550) (lf 7969876220142187741192) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 11806492703664571351088) (lf 140203907735727) (lf 1245208)) (node (node (lf 6715326495144419672198) (lf 114362363281476) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 128107668906121) (lf 3219847) (lf 9371765731446508404766)) (node (lf 33538393350181) (lf 119311441748167) (lf 3195205) (lf 7895990184446622285868))) (node (node (node (lf 4765048839) (lf 9371909865326282195008) (lf 4765048839) (lf 4765048839)) (lf 4362543159) (lf 7986864231) (lf 131951059927056)) (node (node (lf 44531361898505) (lf 91268994875406) (lf 44531361898505) (lf 44531361898505)) (lf 1630279) (lf 16175194345) (lf 100065759117336)) (node (node (lf 14563877015) (lf 130856380121176) (lf 14563877015) (lf 14563877015)) (lf 1495245659191222340) (lf 3162391) (lf 131951999451166)) (node (lf 97318524510351) (lf 12691792317210438467608) (lf 3490133) (lf 112161729380396))) (node (node (node (lf 9740205143287027277830) (lf 9371909871923351961676) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 1466539) (lf 13282160193960349040712) (lf 8855220860888101011472)) (node (node (lf 1728659) (lf 130851950936086) (lf 1728659) (lf 1728659)) (lf 57729259987013) (lf 17114783959) (lf 9371909843336049639448)) (node (node (lf 86441664369572064459407374) (lf 9076770958549554233392) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 12396716473473078722576) (lf 3309867) (lf 112161863598126)) (node (lf 62126769446959) (lf 679963) (lf 3490145) (lf 7527136368864564609070))) (node (node (node (lf 11476787339) (lf 107761266884616) (lf 11476787339) (lf 11476787339)) (lf 12953575599) (lf 1925325) (lf 8855337954478412857360)) (node (node (lf 47832447049751) (lf 118758396592166) (lf 47832447049751) (lf 47832447049751)) (lf 57729796874249) (lf 1040507) (lf 7895981169550786134046)) (node (node (lf 100067236438150) (lf 8560262135479863541828) (lf 100067236438150) (lf 100067236438150)) (lf 5973368901) (lf 3424567) (lf 1638472)) (node (lf 1080969475564880016) (lf 15101321431) (lf 3252619) (lf 9371909855430677545006)))) (node (node (node (node (lf 4630585349) (lf 109964048269376) (lf 4630585349) (lf 4630585349)) (lf 135802102669491) (lf 843877) (lf 6420178585559972954128)) (node (node (lf 96216999387271) (lf 7674737322161552801800) (lf 96216999387271) (lf 96216999387271)) (lf 12953518256) (lf 1080995317913796782) (lf 7527046284777389129752)) (node (node (lf 7896026205551489900678) (lf 13154385988) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 8560262138234951729288) (lf 3547567) (lf 7896071241543333707806)) (node (lf 11879686315) (lf 9076798002144061571222) (lf 3260743) (lf 100067101294636))) (node (node (node (lf 13355786375) (lf 8855355999663247949896) (lf 13355786375) (lf 13355786375)) (lf 1405158271937331224) (lf 6912794663) (lf 7084324422609508073488)) (node (node (lf 9731956873) (lf 130851414065166) (lf 9731956873) (lf 9731956873)) (lf 127008023060679) (lf 16175145169) (lf 7896071238244798824472)) (node (node (lf 14563877001) (lf 135255500439656) (lf 14563877001) (lf 14563877001)) (lf 1712333) (lf 3359007) (lf 9372026940224896368670)) (node (lf 131404458746023) (lf 14564384921) (lf 3490135) (lf 131952938975276))) (node (node (node (lf 110511187435657) (lf 139652339056726) (lf 110511187435657) (lf 110511187435657)) (lf 499757) (lf 16175145191) (lf 7527091316375616405520)) (node (node (lf 1237015) (lf 6789194535126662774806) (lf 1237015) (lf 1237015)) (lf 44535120453641) (lf 16577650871) (lf 95668115193886)) (node (node (lf 122058542669966) (lf 7674728341350577111096) (lf 122058542669966) (lf 122058542669966)) (lf 132506252353737) (lf 3457325) (lf 109963377180726)) (node (lf 62125695672337) (lf 1827019) (lf 3309923) (lf 8855301942174068244526))) (node (node (node (lf 1417355) (lf 127552476479496) (lf 1417355) (lf 1417355)) (lf 12819292319) (lf 1679533) (lf 9371864802941729341456)) (node (node (lf 118207768879251) (lf 101166881374256) (lf 118207768879251) (lf 118207768879251)) (lf 110514274869385) (lf 115457138711704186634616894) (lf 7084333437505344225310)) (node (node (lf 1035927981531652230) (lf 7969930297422576746566) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 186922882973764) (lf 3359035) (lf 139651399532616)) (node (lf 942131) (lf 14967038111) (lf 3416479) (lf 105565330604086)))) (node (node (node (node (lf 1543577607) (lf 8265060184905422045248) (lf 1543577607) (lf 1543577607)) (lf 100617327796375) (lf 7047258181) (lf 8855148803294062952464)) (node (node (lf 6420178585566483398790) (lf 7969930263337716285448) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 55530505150469) (lf 62129856913489) (lf 7084333434206809341976)) (node (node (lf 48929945346057) (lf 130855172161606) (lf 48929945346057) (lf 48929945346057)) (lf 5167996939) (lf 3260681) (lf 7527172388865490616350)) (node (lf 26941189316623) (lf 1777753) (lf 3457357) (lf 105564659515436))) (node (node (node (lf 11208417415) (lf 139651399532616) (lf 11208417415) (lf 11208417415)) (lf 12953526425) (lf 15638257831) (lf 8855211853688846254096)) (node (node (lf 11879456905) (lf 8781442890692871716878) (lf 11879456905) (lf 11879456905)) (lf 126458200129735) (lf 1085498367650955440) (lf 9371846792941266337816)) (node (node (lf 221195) (lf 16509829238) (lf 221195) (lf 221195)) (lf 62127843418185) (lf 3490079) (lf 112161729380396)) (node (lf 8781505959783715651726) (lf 14564270233) (lf 3440987) (lf 9372026947921477763116))) (node (node (node (lf 109961364447366) (lf 16509788278) (lf 109961364447366) (lf 109961364447366)) (lf 4362592287) (lf 1925227) (lf 7379562399781945344016)) (node (node (lf 30238650343447) (lf 7674728322658879438870) (lf 30238650343447) (lf 30238650343447)) (lf 48933703852101) (lf 2023657) (lf 112160789856286)) (node (node (lf 55528357404677) (lf 7674737355146901635140) (lf 55528357404677) (lf 55528357404677)) (lf 1080987069898653896) (lf 3457327) (lf 123157516910646)) (node (lf 132504104607919) (lf 761933) (lf 3309929) (lf 112161863598126))) (node (node (node (lf 1679533) (lf 7231916385199915925512) (lf 1679533) (lf 1679533)) (lf 17114325151) (lf 69826572574767) (lf 139647641436176)) (node (node (lf 100615582834823) (lf 118759067680816) (lf 100615582834823) (lf 100615582834823)) (lf 128107668906183) (lf 140204243271870) (lf 7895990176750040891422)) (node (node (lf 7181017131) (lf 8560262142076933308496) (lf 7181017131) (lf 7181017131)) (lf 65426915254343) (lf 3350935) (lf 1753174)) (node (lf 1387141674337452068) (lf 70925010329681) (lf 3441023) (lf 7896107283534492270646)))) (node (node (node (node (lf 2617368583) (lf 123158187999296) (lf 2617368583) (lf 2617368583)) (lf 9076626847213796245654) (lf 1892455) (lf 105562780467216)) (node (node (lf 783713206245908614) (lf 8560262102494514708488) (lf 783713206245908614) (lf 783713206245908614)) (lf 13691846853) (lf 70926084153425) (lf 7895990173451506008088)) (node (node (lf 1261056277933662230) (lf 130855843250256) (lf 1261056277933662230) (lf 1261056277933662230)) (lf 51132727140421) (lf 3211535) (lf 8855355976573503766558)) (node (lf 61026049810447) (lf 6510288969) (lf 3375445) (lf 9371810775139363586092))) (node (node (node (lf 40133852274697) (lf 123158993305676) (lf 40133852274697) (lf 40133852274697)) (lf 417835) (lf 16577781959) (lf 7379481334988652527632)) (node (node (lf 936845489248256136) (lf 96767089967126) (lf 936845489248256136) (lf 936845489248256136)) (lf 126458200121478) (lf 69826975260727) (lf 117657945423896)) (node (node (lf 10551816850382935736334) (lf 7305793455477668479024) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 62127843418129) (lf 3309861) (lf 131952938975276)) (node (lf 35737416622125) (lf 761931) (lf 3375457) (lf 100067235512366))) (node (node (node (lf 9814001136677396004875) (lf 7231799291609604079624) (lf 9814001136677396004875) (lf 9814001136677396004875)) (lf 4228243487) (lf 1925291) (lf 8855301925681393827856)) (node (node (lf 30238650327059) (lf 16509747236) (lf 30238650327059) (lf 30238650327059)) (lf 48933166948361) (lf 1908953) (lf 139648580960286)) (node (node (lf 1324114369164140550) (lf 7969930296323065118788) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 8855446076609772716176) (lf 3473717) (lf 1572928)) (node (lf 132504104607889) (lf 6510338079) (lf 3285391) (lf 117659421818926))) (node (node (node (lf 17043571204103) (lf 7674674271766769500168) (lf 17043571204103) (lf 17043571204103)) (lf 11806208975238779568176) (lf 140203907735787) (lf 86871619387416)) (node (node (lf 118208171532435) (lf 11812208688) (lf 118208171532435) (lf 118208171532435)) (lf 128106595131529) (lf 70927023743041) (lf 7527091324072197799966)) (node (lf 15772016811) (lf 65426780905495) (lf 3506497) (lf 139652339056726)) (node (lf 31339772698647) (lf 12987084341976450695256) (lf 6420151563962208682000) (lf 9371864823832450269238))))))
set_option maxRecDepth 524288 in
private def p17922 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe4e2158392948b106c14d49e9886a27a2521c42b02b91d3e10f81ff0e9d29062158019014e068402189cd02b927a617989e8947f128416684468bc70a6c2f18446947b00a405780610b2128ee01181ff02bd28e61c585e8946f00ac0284a3582460142519c02b00a928c6015812900a10bfe17f8054945f0bd402a49ef8022106422385d5132e266c14d81590636060c4f745d1884a17422a2c42f004e06642a24591885e009c248859102b916d60d885b48b6f00942db4a2d84620a22511c2490323064422f8a2294570ffc28485c0945300840d3819b0bd505fe0bf8414944f0d144264a2380c606024fec269051927960c989e493f310ec15f49c78ef21a1c1ce87768ba3179425085d0879b108c1558417079926d613b83f1029d264e20b84488be7174c10845ef81ba0ab22e4c269029111360ff85c8889700b40d5440f889a103c22545e9805e0ae22d3c02f0b4d179e13689928ba3271c2e845e5803e065c2edc42502b9174620b84468b9f10ec15e45c993a2150c4fc45bd804216f22a2c54513a1171e035800a8b7b274421781970a8916ee1f5814e8a8b164c2a2815c835706ac2dac43d02d516ce22182bc8b4f10d415e459d884a288a2c1c01913ed0efe4da83be827f04d409f4145826a05120a3c135028d050e09a8142828304d40a044f389ce13ca277c4e709dd13c627384f080bf160c02f456b8b0615aa2ccc5c90b8d165e2e485a68aef17242cc452d8b9214b228dc5770a35000e2de80028a4716f429145958bca165a292c5e50a4915762f4855c88b317bc22c45098bde1422120c5ef048115c62f785948a3b17cc28e45658be615922a3c5e70b3911662ed8458883b174420e44118b9e10421e5c5bb079514762d983ca8a1316d41e542418ae209020bcc54702f1017e28e805e8007142400149eb88760ada0d3c021034d04c609889ea93f3009c4fc49d1804e27424d4c2671351268e01b89a2933300cc4fe44d184e21342196c03b13310a8619682a08b7303ac00540898112002a2b9c3cb048215cc2dc4a25805e0aee21d82ba8ae717242b945458aee1512510c12f1441288e0cc8499139128860168056943f271c2244a1d907e052250dc369143317042d0c5ef0b41063e22f818e942f108c15545b786f20ab22d6c3cb0b5a17a42db42138426265250ac035057d284e20b84210932111a2ecc5d90a35284621a802f057526b61ee89ac941f04bc02b456f8be615bc1204a0d84d60a32505c45b094e11c2504c51b0aee164c1544a07825e014a502c43505f60aea501c4cf043d2806091805693ff133c1c845eb810e14842c645278bd6149a4fec1a90bbd16460ca809a8a87150c2c849fb86620a820d3c4290555063e0d3818f00ce06022f6c4a7139517362f685cd0821012603080b10135011e22d84708003011c00080489397116c247410d824a04322c3c9cb0b0d27e6217815e934710dc4d149f7832e05724fac1ab0bbd27ce13b83f1029927c62eb8448831b063412445438b7a150a4f6c51b0aee164c15543cd8892270c2e94393833205721c8c391079a0e4a4cec03b1339146610389ec844316f428c412b825600ac02b421f843e090c11049ef815e2762290c5e70a4127b6212802302bd27ae183805893d300d415d4995807626524f3c27109f12796028810f800a01e2085c10f000e042a4d0c4c91341278e12b83df137127861a789df876210322a7c5e50a9d154e2c185528423108c22441a582e60692107c211041e092241fc26f04e605ba084c0c302110cfe1a2833f107d17662bb85d893bb030c06649db80c2026a4ecc06100f10c9e133832693af17ec2bac2410b0615d24eac20b0bee159e2f4856693a7018404c49c5803627124e8c42f0555273e21e8414939b1244288453d808614f44e5c5ed0a252726223815d138f12442e949c58556162602185890bd614422d1c5e90b45270e2f585889383053413b8273013d26fe1f8827709f502b619e80ac937326e41ff44d187da134427c49bd826a096c06b8142937710044dcc283136f171c2e4857e936b09ac1f484f9136710e44d8c45b08290efe1f489b0864f05ec0e981b686470c8c1df8326936309ac27d4385870a142c29945078012001c1f780988a0b000c2838504935f118418c438d80720e324d6c40109e226ae20285be9353074c144452b8bd214aa1c6c38d087e0afa4d3c41902b12696221816a9347084c0b649a184e213da2efc43702d50436061810c8adb177c2b645dd8bd617724cdc5ed0a7916c621a82ba8a73177c2d8450f8a72100428785ca8a5f266c297499f88e606da4cec4430575041e0618106933717cc2df4999888605ba2b1c50f0ac5265e2f68586932b110c0b645ab8be616aa2f8c5c10a9717bc2a545af8b9216ba285c50b0b5915a62d785c90ad1178e2c385ed0ba9178625185f10be61782286c50d0bc5264e1118991848e06ea4c7c50d0a4a02b22adc5ef0ab526360f581f88a830d841c244938a7612462f58540813f12442098492813b0274002809e8b03143c2c0498b81ee04ca2abc5e50aad15562f985549313030c0054987826a074412b8283028a26162bc89838be614ba4c0c5f90a6f172429b44058be617c2143c283050b17c42f9857884770a1c11d8284880704d41ef825702850eee20283bb080525fe11582530509) (ReplayFast.packedGroup 6 0x74447f4b6186ba22aa105c22904152d7e1b181f289e70964279446387c2118a10cc0dd04312c9e0f8821c8377260c2028ae1152a01ec0dd45e7819e12ec23985e6837711cc0dd49d58a96062a0d6c46708290546137815080cf06b4033499f807e047210cc25d0986275453140f3957e03cc5938218870b07c41244247930610141c28247133d2d7626780fb140626945a14b5b84a60a024cfc263133d2bc612d8af08abb15742994b11800e0142432c0a710c912262448b1096b309340c54b5787ca098c0a14b0184c62c02570c26315c12d561db831291df07a44774b5384a609fa587c47300f606d2279cb0f09e1118e26184f2840b09741f284ef040a050a033c06708c515f62be8b50887310e422d89be96a309341414a5d8a660e8e295811e870b0f941318983080a29721b4c3e307360e12190c3a305220da41e283208793062c5298551079215dc1924b4f84d2053a0a8c3ef020a0542593cb2704392d3624184f69697064c47f4b4986ba23d221ccaef137e10e420a4b4784d20a2a5a2c44f09c90e161b083849653098c1f28b2915292d0e1d7839096830b1c447495f8522257a59fc40514c5238e47188a9034223ea4edc9db02912c9e2208b26967b0d941e84b3b87c6098c53180e71651260612f8980967316842944b37805a05b24c0c477163a260454a4b3589922bba599c3a3024115061cd8540953f0f944de432d953e0cb40b3803707212cc6129822b05012cbe04f89348afb15f45534b0f961e17ea596c99507212cae07c82b107212ca64c0814294bb13bc52e8142933f2a544cf8ae0964f00cc0b54b1d87ca2c722dcc0f10b71263e4c78534964b02744544b2384be0512049c09501252c36040825f16192c864c282828127024c005452d8a5a15fa0bfc17f04912c7e22984b6963b02040a24b1b95be26f258cc98504fd2c5e1978922962b0d744914b1383d223fa588c48b08292c3e2c08280961b0f8c0a2413f81ae04fa585c58105052bc607383e30285086e56d816304352b6e2668414890312042428414815b097c05649ad89ce26b22f0c4ff0bc1150e217854295a300645684ad385a62b4a51fc423147d174616c85d0879b0b1c1e64a7f84c229fa4fbc3db15e120fe01d883e89d3071456d42ab80360aaa0a0c3e30281116600f89f6826f13a422c405f826e017a277c3e509dd298e12e8a62835300cc0d44a4580222912584c2690b7516ce01d85b2960f09a455d4b0587aa0cec20044ef84c613ba531c3e114c5279e1f489e6960709340e5827e96030f944c184050286080c2774aff8a020f741ff4afd81ae100a1c2c38502852bee1f180d902852be61ce83ba95ef076c146432787be139c27e8401135a16fc2398983064e01ec0a24af587fe2bce4d584ee95e30e642a045e184b211dc0e385e095df0fc413b84f8843303cc137821895db09a45394aeb84ea121c27b4a3b898a105241fc443057e0fbc41f814c8bb700642ed45438b6e150c51d448d88b610ec2464ae98022106c0ac4ae7886a12bc179845495cb02940214acf882e0a6a2c1c42f0b0515ce22d843b0952123a09ec4b1159d04ee09d813d0ae52b8e25a80bd06b5124e249815885570b24155453d8836004429e815895c30f940a24adf930a0a024d2c03b134915f62a7857c95bb16fc1fe4ad995b22b6c31781c30cbd2b6e0df81c70c6d2b663158647039a18f256bc429138916262c4801b05592b5622d89ce95a7006c568c11b00892b3e21b8454959b12bc22a45878536161c0214acb87be2ada564c2570501050606c8140820703fc081800a958f05f40db4ac588ca1052561c26f07de04140a64ac187b60f744134abf84de03cc0a44abd87de03d40a54abb87de03d40a6410184de04040a44ab9855e0c2255bc145156b14bc1ff4ab387ba0f7c38a4ab192c222641648970955f12a40234aad85b60b64451496592ca2234173896c95570d841cd836c954f09340df8aa6955309d4122c4c703730fb427c41b5837209140da4aa782e6062a552c0f902652a8e1da8a7495430f9c2044a9f888205a254ec28f1537099c0f14a9984ce29ca54bc03302cd2a5613183e509e12a4e135828a9523099c0ea8288951f0cec2f0499f80f6267a546c32507860fea545c54f1511075e13381d7051915660f58229078f07e42ac85610ade165c1e3836c951305cc0e1818a950f15742a6423f8a96156c11f4a85876a1032208c3e7081508fe0c5823f03f10f061e0836c8007000c2084a8384b213ba516c26514592a060c98a6e94ff11dc2784a7d863a0da253dc3e9081129e603780cb001529de20284f094eb0d542064a73846e0a2a538c26b03260a32532c1d314c929be11b828e94db0d6c20645e18bc213c2535c43f056d29a61f383a90811299e0ea8a6584ce0a32531c4c309dd16be2d785f894c30c641e84a5f84660a3a52ec0cf0976087252dc26504660a2a292c039057108c61328231051502b604081c1028a02b429285348b4f0bec2d349898062262252cc0c503e5295e231824894ab00d415d45b5806616d2224c2210bae10942244a538ade15240c54a5187de053a527c0a5138929360c0824888c7118c0c04a4b801e01121c4c3d1018e0d921c3c389070e0f420d4c1a9009127c611089f09493046c0004a4788360a6c0ac831b0306276217ec2fd0541)) (q (ReplayFast.packedGroup 6 0xf8c06c84fa966700fc599437f86f2244c494837f118930be1d88946841707ac1054c2d84da05ec12481f1185701bc0054a15886a2852614c66506830d0c1a08674984f0d143d741b78d820cec35c41b3836e2b540d94c25868a1c9a441cbc91105308e20a8c0b08620c2256fcadf02852c8612b81c516422c8a610c3d5067a2ec260fc0d9073a2ad260ec2730122052260dc4c50917122c5d145bb84e616ea190c3d7064129ee1da8a7a983329f428e4c17873a0ffa584c3db180d2bee1b180ff071d29765d78c11161128662808ab689272aac2498afa9277140449d49b387320d841fe898994320db22ddc3eb0b7626240a644fb84ae29740a144f987d213e44d984fa92770964322436981b20da2249c5a30a65057e00680190926057a2c4c00d01560b3c2c448cd87d2027a0ffc20303fe24ea100c8d30402233260ac04d0015112620b80190892292a2c3c00f05b600642c34a4985be2922609c14d182301844c44c0f88d210524f3c4c913cd2b9600a8ae4981b00d415c4c0b88b610ec20a4c09924222c40538872980f0f4c1ff4b7f87be2dfc1fe4c0581662762601c45d00ca0c62600c193176d2ffe1f684c709e92ff60ec81b497f7127c2074bf98186048c06649c9844e2d6a4b4c01912d1007e0d0801f13912fde42787df08ee2132029c0b900a520d60e88345137501b6036800a90570c6c19a882b10692fd620d8011000504a609484e497a3072c5a8424784da091a5c9c34503a22e4a55bc24b156d2a0e4c1840508062f445414ab7845a0a024f1cab713c6066c53b4bf387de2f0a5f8c3e909e923a603d88e8976713f45d94bed89fa2fb25f7c3dd14fd2fb61308bb297d723ac49981a1116123a647488e2963f0d4c58f4bcf87ba2f3a5f4c1df13f92f9e1318afa97cb114c2724b7396e60a3a4ebc26113ad2f8e13584f6953b29cc11b8a9c92cf0b341738882914714044b3489584ba26b2446c88d114622525e1c0911785228e16388a297c309541414aad955a25925efc98f0289199e1358a728cc7199c19d866297bb0b544424bdb8b2a17124dbc9b7050109de13b82448a5f14bc1fe4bd988d611b403c424783d2091a5ebc291120d2f56164886e97a7098453b4bd1819e12ec1c84bcf867a10025e6c3dd1505250e01e830e91a323444a14a5184d229425e5c1df14dd2aee1398aba92832504164894292b3256416982e905be256a5e4c2c505a222225e3c2dd11252f16197819300f121961ef825b10c92f0e139814e96830b845a0494786a21032468c94706fe23425e0c0b900a12efe2098470977b005405382e7008528d600b8a348bdf12444e185ef02bd28d60068115008923de1f58408918323dc43680a511590de61bc88c106f624621bcc37906ee2322415c33b1055176621280ab09421762015c02b14692eee0ca85da977320dc23b883490f3005c08a8a4a8bb3111c2ec8878976f02c44ec4a4b85c2292a292c38b0a4928e617c8a38942f008450b4a838a022a0a5dac417058e08424e4c42513912bfe2808aff136e2d6a5d9c47713592ec612b83df13752ebe1f582690299280606b89bd045229724d5c02b1401186e30d88fe92d3003402148798032010a43bc39f12d120be43b82c510f11b261ef84fd080226ac27746678d92199c19a866c8d930d0c19e882e8d6b1b241cf86b495e70f74579466386820d143314bad8eda1a2401f862697570f4c1ed8ba9955628641fe4ba781ae096c55a421983d608625d2c1cd16a12e8e13a84f6974310d415b49d789ce05cc4eb8a7e95a7003456949ed804e27b2193c263064d04ee09a813a948f0044523423f849e08fa354c39f07421aa253bc3dd14ee0ffa5cfc3a1073e1a125cec6fd14c61c525cdc3dd07be0f6c3964b9987ba0f7c30c4b9784ae2bea31dc63b0c1d2c8e0408b22970709e412442bd80720af2432cb7f08010cc619882a490b721945c1885b015622aa5cac39f07321da2443c959110d2e3e1ee89ba910f221c5c7889e95e72bcc2004a7794ee16fa5c9c3bb136e08ea5c8c00900f1259e12c89ac92b325644b382c912e52e3e163889092b30b5417089588d9b1b4c366860a971b19bc19a86688c47188c5c286208c6718cc32c4af587420e64357464587ba2bd231dc63b15e219125c1c865014a02a4435496f92de25dc16a889696ff14bc0a148659152219447a4ab587be2ad40a1462386860cd431146cd83961b32319c641037e18ca399c1c10f95186e30d873291d3066c0cb88e88e671d0c5c187328c372dfc30d4b8b97161b840e2860c971706fc0e5860e97130f7c12b8b87880214bc0a24b85867a1d925c1c1c10c3d2ade1ef8257156d186e30d861c96ff072c0e287308d1b07140e5868c87030f6c1c043c982e60f2230dc1bf0c352bde1358af680cf019c4fe4aef83d62daa52bc0f702c2087a10ac35d1179063600481f114ad019e5778b4704ee0fc40a68215136a26fc5bf8249031a019a04bc009000e025a5c0c1f304912dfe06481f296fb032c0498abe96f7078c4fe4b7981f200a40994b77832627f2231c25d08c52c4658880cc963b098458e4b7584da091a5b9ca9b051507e612581f896e305d40c54b6389fe2d8a5b7c19303c92db61258282958f01e44ec8ac696d705cc127824096d300240664b6787e60f422f3c07b0bcd2d961138b1896c7) (ReplayFast.packedGroup 6 0xf6198890d08360b6c007885510ae28d428985110a2a0d844cb899b1386151c14d815906360c7c18e8183141624dc499849b007a029c0d3834707ee0fe42d68380807b0cc4486800f083605640c182db05360c6c50589331162266452388fd0146017a012c02106ea10dc01b8025057e2462012c0c30662009c01e82a7182222c4012830b024e0332013c021086e0cc4486802710e6003c04582c106020bcc494891906f2006c4d18037120605b408d81fd008a144428b89c30ada08bc49b827d11fa26644fa88b1034e24ca013c02106ea289418285a7125226ac1bc402189c20082012c921014e01ec198890d05b600f408c4021866224340108873004a009c074892118120b6c08cc621027a02fa074c025011710dc5664027804a00844398437133223f40138acd1241009e2da89330662243400782db01562b5c0134025804221cc4818331121a0b04012891905ee0bcc4ca8929124207f408d808b133223f40558a491822144446481330a4e005c60180e881170cc44868873023624846048a490a2e14e449b83f9074d0096010887300360b04198890d004a26642da88fd1266237c21482ad0b12162c4908997133602cc523402580420b04012802110e6006c1608903060224a415485930a362b4c46f402590e6006c198890d001e30245048042804300b42ef8195004a26ac061802b05820bec00580a30116246402d88b1004217ac1544025805a177c0ca8437166e09b446f8a251252240c464821d023207c4005805b032e0b0418282fb1242246401281ab00c222c20d5c331121a0aa42c5858d0b1e265c2908539148a021c19e83a6832f28944948331121a009c15382c507221da20aec211123104c660888b0818308842eb8bfb126d02d62118919015f109421088eb126600ec0d540a5893e24da013c99d1231008e4e88918801b003443980271232008c48682ef13f5008e0068873014a22c40578921016a008a057c0a5116200344398027123202bc4998a5505820bec4978425094227ba057c0a5116200344398027123210ac24e80c1015e27bc49782fb026103060138919001a21cc01782c105b216c44974023814a22c4008800d10e6009c48c89e9136e24bc49980c1134e14ec4cd84910baa008c50988c905ba28e449440c183060cbc4ec40a5804e24640068873005e029405180a9145e2482052c00d10e6009c48c802f014a24842e88a05125d02960068873032e01ec0138919037a056c17a89b7017206d431f832f05221902006c02712320034175890d05da24bc06082db124227a405288b081830bb449782eb121a106c0068019004e246405288b113d2248405580c10b0e14f4499831b0306282a052c0a502b90bb6175890d0836003400c802712320b84226859d0bb20654499857312410bae0068019004e2464176892f0832109417f83930bca24cc4588a5505820bac2ec892085ff124417f85bc85db009c48c82ed13f505760cb80271232106c0ae8ae903060f2c226892f141610bc499892105b62732226c019084a0b842ed84910b7910be0138ae712310f2e18d832f0b0e24820aec197003214ec29f849104420e4c0ae8ae51266107c16082df05b624a449089af070e0ada013c027079610bc48682c50863137c494442f804e0bfe16082a2804f0f2c01382ff10e5009e013844d1241009e1e5842f004e1514055893312d210c4288849102ba06542f6444d801a0f2c17e890d08361134288853b0b0a2b940ac8a451162060c18d8c04889b10bc01384910726057422c8933032a22c4256809f0166018404e8591006227ca1e5c92f083217bc1e58873001a17642268920879717bc1e585828bdf24bc1668583924224bc22682c1058e0a84486444d885e009c2268873001a16f424885830bb622c40ca80b300c2026c01888c90bde27b402245bd801a1064288853b0ba6010c0ac81cf088d113620c85f3092228f42f288b0879716f445882ff125e106451f8a3d0ba50bfe2de88b1005228f4057853b0b0a291c17f890c826328445198919079604c4494839106f21da21e5c8c9089a240a060c0ab1399017e00688b100c2215442b80330016304406080c706622324486801705b6010c29e8ad70a26061448c89970a0a291418b805f0b6228541eb82f7071e24a41ec8367079527364b489cd17a12ed62118bb50ba6270c01585b7119130fe08b8c11119126be0328329135d300e06080cc8afb06fc2be4bc985a62f225a0c2d9168108661148218815b0f7c0564bef89fa2fba5e8c01907252bee1f78afa944b0c1c5104a17859a285a195c32b180526de17a8a248afb09542be492d86861db61a2876c91d3095c5e848e384d60912457c9a5043d229e4db83fe8a332b840cd8a94833323a447188af0332229a011c023072624cc28c892c96cb095c5b28af097af0cdc5eb41f9844e07ac0fc4c3d810222ca61dc3d51873092c41a4c3787a610024c3c3df130d30d612683d3171f09645c74c078b822c125c7c501171d29861b28a60976712a425981b496bb0d145d94b0f849630824c7cc330102263a49ec23516b924e61ef89bc91a706fc13f48cf95c22c3c54a48b987ba13c245ac3a1180d080612a89b883ff22d40ff8201119d07fe10381ff127122d649e81ff11a5229645a88b9040e2292619c3df1645082e261820a9863))) (q (q (ReplayFast.packedGroup 6 0x4fe17d87df1002097c09f42fb81021f7a17bc1cb00bd0bc64e3891a85df0cf441e42ed88e62252175c3a107750ace20083dd109d0ab61158b1a8557094c38142a983961cea143c1cb0e650a0606b8b7e84fb16fc0524243898a2fc2117ca6f09662a1208cc11911ed088612c81c7050e29fa10bc0cb02ba01c42dc4213838e09544dd421185660c3a0feca3b15d505e604e88b281c7098c273813513061014102856e80bb0f942738257026a092c0f584f315922b7c23a857901c6260c2b78ae100ba021c291817883bb077452f41f586660ff208dc11b134106e6265841483632ffc21d89b117fd06be07c81ab80e2002a0d4cabd019602220c7c3ef0112063c0a541a7958a0ebc2658b44832f0fbc52882691825063e0358102830f09ac097418583ba27f20b5c48317fd03de1db8be4811b03b407b85c681130234044415f957e0404044415d84e6024c0a441598396006a09ec235048d04060468100827727f41348b7717b2063c0f18249018a024a098c501050104be0ef828c825b0dec277411b89062b1208cc3eb076a033419580a681d309d427c40c186de0ef41b940bd8fc2020439340b5840e057a057c0af12da0b244ba40af85c20b544ae40ab9306101428c40a98196171a053c0c707a102961ea8bce81170e8448d405f849a2e3a029c2431321012648b8377124d01160398075177d010e04881b4807b0ed447b403388ba1052016c34f0819009e1ea802584962e3a011c3eb06aa102a010c3eb0815007e4de898512fd006e1258b6480332594556897d05c2227200bc26116b900561ef8b2080230e644dc400f88b612da000c00106622434010892f05ba24a41708873025e00041608331121a008449782d912420b1c48c82e110e600bc0294001804224bc00a8921018200841988011002a21cc0008903121a24bc43c88c9001e24845de8130800300843b3833100220054186800111fa2434439800f125e006400b85d50bae265c1108acf00860c6c6008c08802f0084198800111fa00944868993125d00560088873002a246400d8022802b000447e8021125e02bc198890d004224bc20b8a1f002a22c401a800111fa00444398021125e06a40248bbb11d500563b382f1125200844978331121a105c4f8801110e600844978331121a00545258113022e2774464400d97220332000c00d11d600444398331121a003c00f85d704422b9445880330ece00840008921061a0c4c0558443002d000600688eb002221cc198890d001e007c2eb822115ca22c40198021125e174c4e1876700020d4c254893308420aac48c89d3182220fa000c00d11d600444398331121a003c00f85d704422b944588033004224bc2ea8997159e0c6c2e989c30ece009c49984210556246417889290002028c1ae806113a616ec04d4001803e0cc4486801110e6003c2eb822115ca22c461f8000804f10f40d889ca803f00344758021125e0cc44868a13126610f422d8027092a007c0d8848e803f0084497801f12521d9c01384a112420bc448c8423066224340088873001e293c45840278042103c49740178086005c15f838b1191007e010892f06622434509893300420cc40088767072e0c4c187800d11d610f401d82bf095215cc24681af0371004600f88fd002223ac006c00d11bd0046010892f0022108456a89328023007c47e8331121a00844978417002212642508933124226dc013815c80231d9c198890d004224bc20b84470ba6270c013892100220be448c8a17116227bc46f401186622434010892f0022105c22380271242178c18e85d507ae266c016801f11fa1d9c42b892906120d9c22188df15d22fe44f78187030a23244588a1d015200f4027812d0c16240c0fa813a807b110c06680c5132a2694136817e804f174c4e1876706060bd449489190b6e0112008c331121a004446f401f8ece00844978331121a007c499803d12420c0c05e89b7004d00f646f801f1266112c4758021125e1094255845b066224340088021125e0294198890d004224bc20b85e30636064c238401f8662243446f8011004224bc20b8421007a178c223831b0baa174c4cd89c30bba2ba40c180b713de043c45881a7003e2464475844302d6065423e8457082900f6010892f066224343b3849712420c0c05e82f5004f24a45da89188033006400b88eb04262322012c021016a24ba011c021125e0cc41e6890c80430084475802310e6237c00688fd004e04b401280b700b1009601088eb11be003447e802310e6009c09680250662243417d891913a2162c4cb8a45063602dc4f24027804a008c439802111d6240c01e8929004e0bec48c8543008b2fe44644027804223ac4818025004621cc4d58026807b00844758903004621cc01283070256009e3a788c8804b008c4398331121a0b0426f8929058a284448c4023808a237c01088eb00320cc44868025004e144c28889971336270c5748183007a248402f89e90045017e0c18331121a291418d849100422abc475893317d6290a01ec331121a291418d802111d6003447e800f141630044998a411161009e01088eb06622434012800f15a210c2012c331121a0b7c2184021886e00841ba802510e628940168b370b4e24a42ef826d06f2030c10b800b02fa0922012c8df004a23240138921004200f4022c4e11205) (ReplayFast.packedGroup 6 0x115e152830e889b096450c444b868a0cf4420444795622d045ee8956887b12cc1af443786860cf4418443188a21052217c34510a102be057888c885311dc42043e586862e1213ec24b1391024e07c83e481170f54421406180c2024c045882304ae0f7c03b846d04fa0ef645a83a784ae0e4e2e58581156d09f635e8c3b0d95022e045809300c20f4c236826307be09f445a85cb0b02286213ecc390d81052e1b180cc8117024c030807707a610a42df898315c201ec23683f50552022c1d58a0706be064c42d408b87ea0d74158808b0d59024e03b83f5075e024c13e819308da0cc4065806f0016052c1de835f123623d40e8839f10750cfe19e884284fb024c03b83f5103611b41988829019601bc0a5881106be2f5a0a5c00b075e0e4a049c3af00c201dc049819308da0cc4065806f00160ef41e983df07ea10045c485bf00f62a0c017835d10b5024e030807707a6064c2368331019601bc049800b077a03e413183df080226b42df84731306101457084ef00f612ec5a1803b036a1f22049c3df13022c8c40c898304f9018603080930e52052c1d381d1068a0cfa1d3c06101260e9a0a5c06101261c32081c3a11255024e1f7809300de040c0a582a9013510ae116814f8742229a0a6c46d104103fe148880e81270fbc139814f029a03fc049442987ba02941ff83a10d550ac619e881280c310a403082b10e2a07445a542b180c20f4c1a2849507ba0ac412c8c3885630ebc03b82b0875b0eb4595442980c20e9e23686dc80c30e04030439396560dbe2658c0e85630cc4065806f00160e4c59583a7182a0ac41b743938e160fd4384835f07250f96077800a877b0ccc33183ad182a0ac418543a7875a002c60a8aa487270e7c4af436f89ba0c3a1b3c0cb00de002c07c81b1898e06c45a142fb97de1b02030c3af157a0bec5bc80cb00c10c1e1d78abd01ea2d0c57d803500c3018400542fb957a2b0c54b80f507de11b44e08c0f019601bc26d84e1088a00d400542f187be143c61940e9813a22aa028c01500a2032c0748a6f0cce0d941788bd9096601945428b6685e3014400a81e794de064c54e405180a2025e235846d0019014600a8671019a0aa4198809717220cbc0288b7309c6138420683130ef2079c178409781d2005452d810b055203343388a650326025c14784db074e059c36d87490eaa020445242ef86562d9a154c00701990a1e51d848317c508fe3be84fd0efd08461d086c683fb0e8436241e7868a0d0c41c40c58012031452640e9802a2bb400a80e900e204ee09d80cd01861722074c00d16ee0052013c45104210056013846b103a0054013846d0ce20e4c1988ac5089e0464236867101d2079c1da840d13c2043c25982b911f223cc47882c71065079e35f83070f5a08b4581813f847e15ea074ca7b01d204fa013c84d103a005401380e90ce2074442784ff16962c4a013c671002a046417d809d103a074401381e709fe213a0f3c1d114f604fe35f82ff13ce08b4125827f0af215ec4c1855b027e07e4381402783ce22ea00ac84b002a11ac013405f890e11941b74027804e00543388465103a140402f828703fa213a143c2ef08da0a1c17d82ff0e460f7c5ef421d87aa0e7c14883fd17b60c8a02fc439109d009e013846b0029009e40e8367043a19c41e682ef0552017c0134367802a11b43388367158a104c242884f06df28ec5d1436785de0a1c49184b311fd0d1e1d089b8804f009c3d4421d88da005600a884a840b092c12c82830af21014277898316ae15ec2ad8204842b09b411a8a570439005600a821506030ef441284fd104d085610a884c85670d1458b42158ce20054180881d068a0dbc10a82b3067f0f4c01242b38f6a09341a342158ce20acc00a8215060220741a2836f067e213c10b8c350dcd0cfe3388301068a0dbc1ae81e911e908161278405152a109c4c184bf1602081406f831b83ee0c0e0a9815500050c0610a82b30ce20e042378301104a0c0c1f24301842a11bc159881d0ce207441c0824b067d087610e81f10015085600a8671042a07941b38300842b213400a867100ee0c6a00ac671144e19c440e80150a060854212c40f0849085621c872b06ce263c3f24015842a0054212c27508322efc244817f0847268452c4419983606b200ac671042a207421c80150f5a0bec391824d130d00563d9872b0fca093400a4215842a103e60d8c0e842b10e4338846f05f6027410a42b3909619c451386bf0ce2103c40e8419077a0dbc1e982b28833103c006867106de0cbc0d68a2711ea131424581e4878709341a283d508462c141e183250b3616042a98418884709342e085cb0a96160420cc18b047a2e92207c6710606103a20bc5031099103e3bc8671144e11bc0c98b4887cb1cac587884485670acc2e58581045a08ea1e6c3d510790f2e0f880cc877b140c280885287271cec0e5876086ef110426a436f86ee0dba143c28707250e9e3a481c90ef90e4e3c381c50f310e06065815d00de16e2181c30310390dde0e581cf10490dbe3cc81d10f650d9e1b387cb03a21f921b3c1c5039220921a7c3b508110d1e1e98bb0867f1c8c610883c863f08dc4d4431d87be1c8a17dc2fb0e450c6e1ae833f013e2fdc48f430784b2095c39642ab84ae0aaa181c1d10ef90c0604f8bf711f50bfe12b82550ded)) (q (ReplayFast.packedGroup 6 0xabc562422b89a2127c39388030456035c27d4241836e127c36141378756007c19d80a701aa0ccc1208245026e0f54393824b0fc2214423e83a113c509161d58333026e06da120c3d506761344120849f0e4e200c1d08ba68483127c0db4209867e19da0fdc22d0496229a0c7c813066a203a0c4c25f026a2a7c06b81eb045214c42998b290482159c0c740d59026007c19a80d50666203c1d5813788a62b141988ab882430cec41040d5803e020e410833b1025007e00f80d50a06140404180a7026e1bec3ee86a30fd20f7c1ea83a107fa17042e185710b4214ac5628331089e0c8411687d502420eac1578942826f007c06a85030106029c268824504a20f4c09b86f5093e062209bc49f0d410356041801f014e1f1c34b86ef07be0f5406a87d109fa098c3e783a116fe0ff406780d70b821ee42b885a1158a0c843e283ab055e27fa06ac4d10f72096c14040d187422dfa041c01f014e020c281850101a2067c06a83a1033d0356068872901aa022c1ef83fd0b96160412a846d026e1ec20cfc5010d850356365884907aa0f7c12a83a116fe143c1fe80d50b82170c2e5855b0ae216842958581045a092c190827f018207ec09081bf0a7904de116824b11a503460688137093e134412a83d303130e845bf80d7100504de24f86c081a3127c393408584522632041c813003e146c04286ad104613f41ea84e704be0f7c09a8821158a11b41d0841f0f2e2dfc1fe8173049e035406885bf0b82172c2ba89830b4207bc570837306da020c00183c508f204da05ac3a107f9021628d86ad07a6097c26883a116fe035c3f7401f810a007c05a83d30d3a095c0c440b5803e029c37a40858f92007e1e9808504aa02d400f80a7033e06261ef8188833f095439483dd03130e4c200408587a602d428d8293014e007c55984010b7e260c5ab80d104c226b41b1819f01060214055813508f611e427385c1041216842a583a108da1e5c1278b6b01820db40c484b917e90a4e00f882280070a5414980028a37029c38640b5803e029c35683d30cfe0f7c20085cb0b02148428d846d0d21007e294852f003e1a6c26885390f79007e24f852f0a520f7c29384d1016a007c3fe853981ae0f4c432401f87be071c00f87f8816b1aec1e980b48a5f149c29483df07aa10042e5858104ae2adc293852907be0f5420085cb0b02134413e86a68a53029c37a8527014e127c268867f0e4e1c040e3897f05d715fc2cc82ea8a4f134440980a70a4e1ab41ea84010b7e260c3f789bd0e19149e1ef870c8a47093c2ac452184aa06fc5a8451b8d822fb436145198316145e2f883fc841320845f68822814f029c0cec05d0019063e0ce8208814f0fbc19580a7031d145640c84fd1035141e33a864308ee19da279c7970382073c3e744e988ee2082224c1d109d2072c3c440c985c2112202ec05d14ca11b402e88e3019211bc234428187420a0224dc3d50935115e157845108ad134e23b8bd2878314a429585a10b860f041fe446987a6041c321867717da19d222bc4cb088910c633c833b0cdd0e3e0b08c2c86bf058c269821e86131ca404087e285ab28dc22b4215854a0c22064c33106de303c23480c9075610c4157821509c9032602e8193019206ce271828e819301740c98a5f14de0dbc237846d11c60b540bd82670366092427981f30a0e03241c742d580b2198c1fa835f173e0b5444b8945175a072427e874c8a231a74040867e8a1f0f7c2978c3289f30e7c34c41b983721392279cb5f049113c64de87be89bb0d1419e87da89ab0ba416e888480bb11b402e449f82d62b12074c25701d107de1d083fd03ee158c2e540e9838a127a02ec05d01d2196c250c5030ce903a6237805d01d2112c1fa835d094212b641084fd1045128613b8aa9092103a602e85010a06214402e850307ea0d742258277155202f4074449f963230ca24ec3f51629126e19d8bec89330e843584491813a0e54455448f8fda0a443f5448d868a20821cac3950e19122e32683350c9d11f612c82550fc511661298804885b07440e287e0883707145f043ed87ba19da1cac0810f910d061a0876c82530ebc0948b4286cf0cf417842d587ea106a103c20705aa0b1c5ea42d5922a0b844344207920a242c16a886682970e8434041078cea0cec33540b58496084a02ec0b506ce017205ac107016a01741f684c709a2052c4658001071e0e541d5899d11da081c328410780ba122c15484d1020d106e1af866312f106860d088e686c70f7c5c340b588fa118402e84c708fa2d0c1b1802f08b226741fa8183091a01dc00083e5053e230c472886b120e2374216841b0169123603b835888b30ebc02e84c7165611641b1c3af098e0fb41c78363185511f623e805d07da131c4ee814b071d122e13b805c88fb0eac1fa807707ca0d64491446181f211660778c2a80d311840348318860f0f7c38d4061868a0cf440c405d80c219dc236806100ee0f74335847d00c201dc22c846d091a0c1c1b7825907ba060c2df840509e2122c0ca805c891b018403b848d08b10c1e1b78307091b11b41ee866b091a15fc2cc847d960a19d210ac30f14620e4202ec05d01f601bc10a405d88fa1854328822700b911f6401847d0c2d123612c8a190c09122e33a84770c8511f6125845d84b216fc2e58b010b0204c222cc0610cb5) (q (ReplayFast.packedGroup 6 0x2bc05a8143089202bc0a1849c836f0f7c1ea81b7080104e60e5824d184102be0ce80b50d8600240ec80af06662b14242844f096d02be004826303b20f7c05a83d5080226b457983630b7e11cc25d807b17fa2c7c1968ac50662113c0b284430272283c057868486431b7c27e86dc85ab0b543cf85030f6d0b5628084fd0f3907d639f84fd0e81068631785010c7105be5548008816b02d40ce4139880a260c5ab88cf019e2cb2060c33d0c2902d60048aa905aa050c1ea80c103420a041ef80b50a02140c0b7813907f902d61ea80b48343030416a814307aa00240ec81f5158a12142278b1f096e0ccc1d2870d0a0206841fe41f5801207641ea83df064214045628485089e2c7c25b847d03e90c861ef800903b20f545628485089e2c7c25b86a903e9030616a81430b7e260c060828104b60f7c4de8321100613f43f94321801209b40398bbf079605fa060c5c10ab60b540a1800903b203041968ac5090a113c58f84b706660c8428081f90e0d0c862d0857106421c22060c5bf130600241ef89bd018214041968804818316fc4c183df137a00240ec85c10b420cb4562848507422c7c24780c085ab0b5436c432d83b22b14242844f02c606d4059c0b3096d0b561ef88b5074e050c3af428185021404281872e85031c4c27e871484b714042818850816b096c19d80b484b70f5424c812107f906ce582872683470c8c2b88c0682d3075c004415b87be0aea0a1ca670011030e19d872681430cec00f85511511007e1ea85990aee2a32004c01f11c6002200cc33b067a191a004c0090e8e002400c801f0142034435183a1032e1bec52d80c281a313f43f040a1801202843a640c38f860f7c50040a180120f7405080d101862b1422784cb043a050c34c40c3958a113c26580c302870eac15782d48187007c0cb800901a20f741ea83f509720ff42df85c1130615c42d084d104c6050c54f80cf01860c843dd40c3958a113c198823314be06cc21e80590186111c3a240d1867a190a050c01f0032002412d84b903be11b45628169155e0a3c26584e3000213b4493400987a6007c47180090142034435e866f003e08241d0850f032e1c82068c0a10012007c0ad81a3015a03420d1c009014219da0adc05d0f61028622580a10012210a050c01f11c6002400f80a101a3065c36f40a18142002400f81390d86097c06880d714b6201209cc33b10a1028600f81df141a007c0ef800904b6028436183df08fa28040ef8a5f100902864fe86de8013006427e800910820284004826109ce007c140813902b605cc0cb867d0dfe0e84291415b80ba065c371413980ba09841ee832d02e604e41d08ac50716070458e80810a1e14d42ab81a3034a056c239845707c90e2e500864e827304d430186a502722c72196c68f0f1a0aee1d08a008503296c00f40a1801200641ee84fd003e028435d83a114b61ff450081970e3d0286004801f04b61ae423681df14be2fa413084e707420284199816983be2b14066828f089e132c00384e313ba12dc15d8390827304e429840a181421bfc371814b849e040e11481eb02e60f1a050cb7f01ae1fe2004c01f032e0024050805d003e006413084fd020e040c3038681015a1a4a081c1e314be200c14086dc81430e2c1d5801f001200640cb84fd0d8213ac04f84fd008a296c0b482a900d6028408183f902960f74196898307422b721c5c00909d6027c41583f506ae13ac198891f120e0a445dc432d953e200a16ac2d507210026004819c83330cd419e8664818726741c58a028013007c09781df04ca09a414780cd04b6138c26d8009000e030c19680a107220aec0cc4429866a0cf4318425b8756096a09cc26109ce2bba00cc0190fae04e4214805d0032007c278871a827310a400c8139013a30f4335451b83b6297a214c429003213cc00f442980321f5c00c851b085213ac597451b803e00640ef8be909f3297c35c871b0ff20e841e98ba689e7238c42144f187de2d3c5db89fc874b0f7439442c189e21a720d9c4cf046622bc4ff41a18d060e9438c4103915a0684493401982062e7c00f82c1020606cc562844f06620fd402c835900321d9a268c6f1064219ea0d9c1df036624aa25cc3a109f111f61d0839f0d6d11e61fa83a10d690b06081882b02060fd41ab892282df0e843654103803e05bc19e83ab0582096c08186048583040c0db416f8896007c1d5819d0582028c12d809f00e62efc1548923126a296c470816f178202ec4768875139a23fa12dc35303be2c7c152825a8897238c00f444986760cf430342b18562196a184c3090ced10de21b8b8c82772bb409d413184b204c2212c5031725088627f822085270f6c149441f89e60fde051844886830d0461441078896041a1c9c05f08490a1e209828686e70e6458441af81de06ba09bc25d026d0cfe02e805085270f4c4d9425b88b6308a115c25715bd082e1ce8baa826f037410540d584aa096412b86fa814f095412b86f8803f029c00f80d5026e0fdc1fc85010d72210c13b84d10e3628043fc413784b6029e00f83350ece04dc05380d5003e0a4c1fb83f90a02140c35c822b10850a4e09b825b814e03543eb86b90e360954122c3df04830e840fdc3d303f504de00f833b014e03541d5813707ee0fe4280824104561ca4428822d140213ec40280cf13fe) (ReplayFast.packedGroup 6 0x61c0c68015073a0f6c1ea82b107fa16fc4c1870d0282196a0c6c1d7018a061c36c81b3001201441ea818d036e0cf431241b7873a0f6c1fe8b7f0b7e097c4c182710c75063613589a103ba063406641b38012014406c80dd019e1c0426489a1046611fc4e7821e830f031408d81870e1a056c3f7414b84721392062c46d018a0032081c0dd09861502062c3b908da06dc0978009158a03342098af513ba307406282511046139c1ea814b0366093c3f781030f9106ce0d9856903f9052e3cc87f102961f2a1dcc46d036e0034048cac5082609bc04882bb818a0332048c09107f104be134812f001906de236800d08da0aec00483d5103a0e741dc83ef036e056c3f943ef8dfa03740a18b39155506de5f385330ace06da1b4c4c306d10ee6004846d057620741ea832d0da60ee43e883cb84be124a1dcc3d505ff2f9c1d385308577002452d82ab073a042c00681df051e138c46280dd01b21b42155c05103be297c36d815b0ea907f63c584c301ba27da0dbc1370fdd06ce09b878a815f2e6c39682bb101100de0048037015e0f2c0db8439036506de01b8439001200dc05783b907aa076c1e583d5036e16fc4c182ff091226840fe82ab174a0fba1e5c43907950fbe3738afd0f210f2e1ea83cb0af215fc4c18599068e1c8c57e811b10010f2e56284c5090613dc1288ab685ff0bfc55b43b988da01cc1fa838b86ba041c49141b38af215fc4c18599036e0f6c5cb81b2836f0c740db434787b6305a160c33b039a2ec2144c41f15b102be05780a3001a0fd4057833d08da028c58a4141872a0502143c00900a109c658682c084a7037406c8610815f0f5405781db87b60f2a057c009015e207401b800907ea076c338839d041e0d74083847112f2116c26c8be2841f0a1c56241db806e047e0c3826b14ce2a4c02289cb03222f8c124820f14b102be08f83d5001202bc40e83db073a0ffc2e1852b00e6192c06e8142815f299408f80370012076c57b83d500ce0e741ed83ff0b7e260c31d80af0c15076e57b8670823f00dc20780370012094c0ed8b3507aa047c039863d015e184a0edc225006e09c431281db0511094e01b83d50012094c40e80730c7a02bc59a861284a70fd428d81dd04660d740838954823f19c428d881c81fb08b4125823b16b6072c3c94037806e08b401b811f01fa002413d80a3002a0cf457c85cb0b02094c11d81cb0e81094e01b80fd001209ec0518015073a047c129822d0849094e236878281ab035455b40fd823e00dc00480fd049608b41ea884f07b60e7422c88a681fb002401b811f04a60f5442783db073a0ffc2df85cb130616045cb8629068e0e2c60e80fd01990e2e1a386eb045a08ec0e6832d0e5d0d1e3f182ed84aa2ada129c0730c5107f60fe8807174e1caa0dbcb051099047e08f8036829f096453b8473127612ec1ee83f5114e26e411281bd09ca2c7c1dc411f87ba08b412c83d50496053a01bc03707aa002402883db073a0ffc2e080438b420e2a01bc1b7006e208c0048073109e299c1ce88510f621f8c12780a0806f06dc1ea800907ba00dc021811f067620741ce83fb0b7e10141a3411f9006209453184c301ba17dc2858540821b2cfc2df4043806e0f740db83d50012010c0808083104220741ce83fb0b7e10145f787c907de3072021c3d504a500de1ee81b707aa002421e8a5b08920cec5828bed0b7e170c202852b006e0e7453187bf183a2a440678225023d00de19d83d517da1f7c0ea8c1d1522043401b804305da2002224ca5b07aa200c12e8449109910f61ee83d50012296c21e833b160a2fb42df8983080a112c0ce8a6314ce1bb2225c33b07aa2fb41ee800914ce1f044de86f6887b0f54401825d087a11261ce84c30c8910f61ea872b03fa2e9a1fcc26f07f2052221bc9dd18390fe608083ef81fa171a0dbc3d5001206dc560881d07970e741ff83c78b820e9e2d08aaa87170f54555434794c61fba129c81d033a1c320dbc3d50012077c14689fd14be094408588cb0eee307c06e86d0833b098c60f417183be297a0b4c3db109d02be12f8c1e801302bc35c80af0012067455481690a02140c424846d0f56022c116817104a61ffc0fc815b0ab61c842bd8bf3160619ba0b8c3a1158a121419681630cde115c21b883107822cca0b4c009015e05a40ce8aa90a2a206c23684e707a61e541d0824f036e1fb412e822902b607ac38583c704e605c452c8248836f05a4057819d00122aa428a846d065a00320cec1b70339094e12c82530ffd0ab61d08424836f002455480af036e002403982ad17e60e2c12582410e421eac424808b07be07341a3424187ba0902156c0af036e00245f9838b074e092c11682ad07420f741e988a6855b0e2c39087ff07be0ab21d3c32d00110e2e12c82570e4106de0b480af102505a605786b9032e067405784f3015e00240b481d5036e0f7427e871f14be0aec3fe41b78012075405784f882430cec090850110a105be0b7850309fa1aca0b7c6cb0a021ac2057c0af0339050e114811e816b074439f40af815e0fbc5e18008815f02bc05a867e815f05bc05a86c3015e02d427e8689015e140405a81690d5902be05a83d5015e050c0db844907be10042e5858100ba181434888e90d5906de05a868b016a02bc0db85cb0b02098c0a180730d121a445d286ac8287))))) (q (q (q (ReplayFast.packedGroup 6 0x116207ac101157601441b08399005205a41ee83d306622df41b6815d0b3e16840678127024610142d585c107060fec153833306160f92014c1690202032c03881ab0b7208040288abd005200d407a84db168508061ee839906c2080410483d315da11ac24681e084132bb432d42018732085c1ee83d304f6096412589b908d60a220aec0cb02b905a60b48101040209c4028420182d204041b0839907b60f4c10481e193120fea0b4c10102d22c1c55d81e10c3505a60b48aed104505a6125827b00a20e640b483d3042e11ac14482010fc5022606585c701120912080c10108fa06a4576881c88fb0404079847d15da1fba23ec36107320f4c576882314c609be2fa85a106d9040639c810104de03cc0d4818d100109be07881a90fbd04061cc836102020f4c1b6814f154d04061b0839907a603cc078836d0b52158c0fc87be81e703c4080826f046a03cc0f885c681e3307407880eb0b8d0a16531828504f9118e10f845b82c606b222cca630ca1115e31b83450c6910760738280853316fc4c18af10fdd08e63d98b050f5105d624382391745055e20284ef003a038c06f84bf02ea021c28f85050b9a0a640ab841c8897039c11543a587be0e920b6c16d0369112631183ba87cb08241f28a63091511061e9837306c2286a21ec8d512920dec4a6443b8d8e1404357442594ee191456585e7156908461cc8210863b0f6c18e43ff808605ba097c887025e25645e48bc682d30f740b443f9859e25ca1f7c85107b30d1433b43cb8a2218121e3c0370d7d0ee603a80508757087433442fb85f61b0a1d3c46b001106960e081a4870b1ca423b872685e30d141784343984a1852048c39f06860ff200cc0190121087619a821c86d318f42808648821b11ac086434781ce2192196c9dd0552276a183cb69027506e61d581b8860301dc5bd42ff88ee2a3a16bc7d905221f4a155c3450fc10a360f2828911fd0a1e2cc83fc8503130c53185af13ed09c64ec8abc84cb14041ee81c504aa0934008424581e21722121c35316a903b60768b26827f090c26a813e84870b5c17182e51111090644c896f05a2223a081c1030b5e118a081c3e1020508e65628441036908361a980be83fb2964511416583d61d5a047cac501521214047816517f907ee0b981bf0abe153c0c5408d846a023409940f581ea07761d7813283b7092c11041b788ee071c4a541b398160e420c6caa7150e07e20c4c9cb1341061e24489a0829f165c2a8414b8d2a130c34f41498906090a0a0c1bf003504fe4b0897705be226209bc17b04da0e12097c88712b2220a062c43b133a06d201bc037021a010c21c830702360024097839d015e04dc02f846d045204fc38586f30dc603142968142827f00dc086804308720c1c08d8009025e0e74057815b026f1fb437f822d09f504be21c812e821b083c0214083808610e40418009021600dc086812f8ff6056c38e410d919602be06e80d90dfd024626e86408107010c59a83d3001200dc04181db102a1c7412b824481070f4c021811f050e0e7408d8107078e0eea021c0371086010c0418037012202bc0588259073a0f740fd40b1806e204a057c0370086020c0488009102a096412040a78afe166445a40918a021452041c08304d22ddc146800d13ba02c40a44083808600dc0048a5b0106024427e871f0ffa098c1b44091806e0f4c0ce8347021a1bfa041c3dd0e3a21143fd84fd137a260c2df88b480870f4c02180370ee9010e021846d0a0200dc00480a7010602bc555820b0b3e159409b87ed01220ac2053c0430a0200dc053812f14b60bfc385412f85fe1bfc55581370ad616a2053c501006e002415588148087010c01b800903b6211a021c04304b20f74562844f0496029c1ce822d114d029e00480510742053a021c0370012010c04183470b82168405340af88da04ba053c009006e2aac041c05117d22052021c043033a1b5a021c4e700a2205438e81df08da075c14687a90fb2099412781890ff500de00480370106010c0578439001200dc0418043015e140c426820b014e200c0ad80c2814f0f5410589a10912029c24980c2815f09ec18081210415010e04183d50012010c232843902362b1451d8483089e13d427b83d904a202bc09f8333096e06f40a0822d049609fa0a0c3a70af504fe1ce8186815f09ec0578397029502be3918a011001010e01b846d015e020c28083d50012213c1ed839d008617041fe8209155602442d488050ac607e2057c03701061404004846d015e0e741168c310e5102be02887b5015e08b419687e7037e04fc062c24d04aa234a041c037001203140a0818d08720c04041820a831b0504062826913fa2d1c5bb8bb708e2052422f8249041a29620a0c0c5028206341ea800903661c4c387833b07b60e745d441b387be05040c683d5001206cc19d8af5175220720d9c0c5028220840c6c11f14e200320a0c0c5006e002411f8141031a20a419d820a831b002401b823f07aa063419d833d08621cbc53383cb0fd106360048037047e0e845cd818787aa2ea20a0c009006e031411f83d502820bfc1404141806e002411f83a117360f540c3814109ce04d45f385310b420d8453e8508830f061c0a0caab0b3e159452d81370281061e06c826316fd050638284fd0e0d03160a0843901890506062805f0012) (ReplayFast.packedGroup 6 0x23405fc46b046e03dc1db8453158a29bc21f84b3042902d60d6846708a206e201cc0390083004408982a314e629bc52d8267015611ac258810f02ce015402040ab953a0042046c011046e2dcc01cc08d002208dc1cb8a6f066202a405b80bb026603e401c830b1729028611b81dc811b02341d7892a811b00445e5802900220234050811f173602ac3be8011023e296c40180e705021e0a055c3d506760fec2e085710b420c941e2836c81431b7412780a1046e2a44367408d8052004408f8b9b0db204d452d808d049e01d413d87fb108e08dc0f58a9102010236008811f00ea1dd420e87508083243c43a8931019223b201ac4530485007e26583af055e04a4187401180221d7a00ec33b0345004600e801f07be004412580c107aa00d400a8041158a069c265822504562b24067857f16861664157842908010106060824b003a007c12b83df002201041ea8b0508020cf431b40418b9601045854035818200740088035076e007c1ef80c107aa04d41cc837306c216fc2e085a110b2306414940418b961604125801d003e00441448393016a02ac31c403588520a4a00ec01f07be004400e80a9009600d41d780f9011a06c40998225008202fc1ea824b159215fc2cc8208817f092c3c687ab0f420f4c1cf8afe806b0074198801f04ae0f7c00880c107aa092c05f822702ba09f4453857f072e0e7c2cc87a5006a08e205fc0110152012c05f83b7011a1e3a05fc0c100220804008801f0182092c1ea80a9009600741fa8b89176201ec0de80bf026205a41ab40c18022007439b401f82fa004600f80fb018200441ea824d07be049456281a7099608941158ac9019e15fc5a18599055e0664200412582720f5412682c10ce903ee06080290d9a004400f8125047615fc2cc80fb0362182c05286de824b08940d3860b07861b7207dc0110052030407d86cd027e04940d388ee827f089c36840c1803e004406083d5049a0f7c054804b00d6024c1d78133044a0104564857f0b32100419a8766818302a4025801100d6007c01480c0824f0f7413740c181260cc41d7813300821b5414888768083136c1d6401f803a00440ab801f049a030402040c3808e2ffa060c331075e0f7c1fa8ac5034e113c265822504562b24067857f1686166415782b506b2112402a813f0ec90106420824d039a0f4c12b83df020e26ea00fc3af049a01ac0548093009604cc1128235159215ec2ad81f90ea1004600f8131049a007400883d50582010400a83310726243c2be82d70fca0edc01a404187aa004e1b0839913120dca008c01f026200743b8825707be093400e833100260e4c02083d3002101060e586328027044c051890f11c202a40aa81530026012c43a80410a26265c14d82db0525007e00e80290262030c39183db00520f4c00f83931716030412681450801007e00e8029003e15f404786ce81871c741b985cb0b02148413e81270de5007e061804708e2268422f8a59049209d41cc801f0aa22a9c37a4157803a061a0a2c9bb0b8208f44ea413d82c61092027c36516cd00d6054804b06a60c2c18980350962013a098c02907ea048e06580df87e60cac59e401d88d601d409180df003a00a420c841f0832079404e83951175037e00e879708d6048c014801d1566037c4108345186d037e00e88210b7e260c0988123003a01d4014882315c201f403f83950b7e10142778a9508ea109c4c18b570b82156c09e87ef049e07ac06f8b01097e0c6a098c029003a1c32091c01d01db01d432d40ab84ae092c2df85cb08ba16043168131050608940de80ab16ea18aa00ec01d005203b409186e5028a11ac0ab41458b9616040bb825708d605120bbc5cb0b02092c20d83930dc1048e2358029003a03b409186e502af0f7c6138c36824703b400e80290b961604091846b003a092c05ac257016a0a0a0a2c7af03a22db2091c6eb04960f4c1ee8259106a11ac37440ed803a01d4014860d07be095c1e980ed0c72048c12585cb0b020a0c2358419051103b61e983df01da048e200846b08ad03b612b83df049616fc2e5845d130610142c0862d028a22e45648283044a066c23582470c55038e25f8302803b06bc0ca815708d60f7c12b88e90af2260c0a2807d080600742bf8599080a093459081cb07a62ec441a82ab10a201c45e684bb01da048c07181770409065623581af04ae01d420c828903ca06b45a884c50af215fc4a689830b32100c06781b1002a10f41bd83b706820eea0abc07508d606bc0ab81cd0c4d055e1e9825707be09345a88bb10af216044c18405080605141398bcd117212ec28384270cea06540388475092e055c076865084e70f6433c42718b320dca137c259114d06be235802900ea0d0c30a81cb049a0f4c5c78265035e06c4394426585260052122c3850de9085e131825f0fa108361ea836684131004100c3350f4507860678b7e830f00a438d417d80521b92096c983080a04b45ab416982361e3a0aec2270895049e0c386fe809f013c10640ed846a295c13680ed0015048e20083451005040640a87d91796275c4224029887200a207ac21704e62df4065807902fa2e02014c123020200a44ec8abd00a203d40b483d315da049c19e82b10fae09943d3412786c20e641ee83d303c1048e080802913b22af40288abf02d20d841cc83d304de)) (q (ReplayFast.packedGroup 6 0xd400d806d008601c400f8321011e13f40448345003601b402181ad003e00d41e983a102b6082c055850f0eb201440688233016a0d7c3b780cf133d023e01a801b00da010c038801f0642006c0368043035a02240c1801f006a1e0c1e983a102b6098c40180c70466297c02881e3016a0d7c49681e080db01b4047407180e204ea047c01f003603c2044c01f003600d431384fd0c5101b600f803503cd017e12781c1079100de2358042803f007c02f801b08d6010c0cf80b0803f006c01b846d006a03d42358331158a0fd41d2806d0a02210c10e8b91003e20da036c01b00be00dc236803501ea11ac1d28331158a0fd4409821d17221d6c00fc01f01bd01ae11a821a80bf075c01bc46d003600dc02f85010e99017e03587c9006f006c01b805f0a021ec202fc06b0f2e00de035805f003600d40e08173006e01b4280846b0116010c00486bd002a084419e83db0a2e2d62036c03702e6017c0e0824f00d6006c23583d3008600243558ac115ea0cf428c403780be006c01a80370a0211ac5628465089e01b439489d9031a2afc402406d849e0f7c61980ad01d2260c11385bf0ffe024405983b7106100de0b9805f0382093c035801b006a11ac1e9806d011e0f7401b89d9157a062c2a8859905620222047c81b0e2a0cf44ec8abd04c901b60b981c1049e30cc4ea853080d7006c235805f006a01ac004805100da0cf4149406d80861ae202fc01b006a01b423580430152023c049846d13b2068455f8abd00be00540c682b1052502a601a8aed060d01b600d8035173211ac021806d01262b142368413089e02a40598279172206445c040b3846a2b6c27240a98086024c01a83b70152140432c821d0cad02a61d5866e812700d430085010c11023e01a836880db006c2358043006a1814035c237017e069c02886230525017e01a86550a02192a00dc393087201b4035805f0036140c01a83f5013a02f4047846f020e2d82047c503017a00d404e81e507ee22a2036c03500361284035c05f003601ac21c803507ea20841a2809d072a03241ae846f03ca0a24454406b80be00d432d405f94e20e4c01a801b009f078c506404b868a0cf438f401b841e10e400d40378e1a1e5c05688128037006c01a849f023611ac158801507a61c3409c804e803710e400d8035093e017c236811b002a190c3288615028218d200dc439006a127c00a811b08da017c00d86f50f7e05643c2401b806a127c00a846b023611b40e2801b0e021e3c05687f880370f6c113801b006e0f4c38d857f067a0e64143403784962d4a01ac037011e00d401b8a6f00d602dc0494037806e012c11f804b006a00dc235804317961afa025c11f006b01b401a804b04b501b601a84ad0097012c036808f80ea0022036c04b075e02a407780f900da012c01a808e8153131c0d98bfe811f01cc061404b806e00d420b80ea806b012c2358035011e002201ac035009611ac0218037011e10ea025c04b074e012c49e8035035201a613c81fc809711ac01b803507ea010c21d8123006e00d40758043024210ea01ac037006a11ac24f83c6806b01a401b846b02362b14198816b01520c7402580350ec202cc3fd821d0fed02ce1258ac501660944235816b079a089c0fc85610ab616642bd827f037a055c1998b9507f903ae01b881c80d309dc23583f1137e26d44f9806901d62cf2044c13907f9013e1ed829907f900de01b804f00ea047c021808901e31a2427e868a8113013c08f837507ea022409140d181a21d32027c03701e2013c03a83fe818f0f4c249404f809e00dc0398045018d03c601b8073009e011406382d50066032c1ba836507a20fd41f980f301e2140c280880b01fe1fa2078c24f07a60e641b0882106da13f42d28a8b0fa1031e21c8189018e140c40181550df2063437440c787a61f241ba813910421e5c1b081c302e6093c1b6814f031500de1ba83f5006e047c5f48123019a031c177403788d600dc02180f1033e11ac05880f1806e013c1ba83f501e2048c090c5010196057c3f1850108da1d6407fc18d0f6103c623580a900960a9401a818f07a61d741cc836106da16942ca80ff064500de235812101e202c408d846b006e05543534157958a113c24184b6824311ac19880a9009603c408d80350ebe05541ed81210ff105560fc855d15e1048610e87f481e3013c21c846d02361b4c37286cf049607ec0fc86d0816713145a640b181621ab2027c04f00ea02cc13a8c1b081e05fc023842281672bac0ec848702ea2b1421980b2809f299c02785030a0203c403a884902420a4a078c04f0a02055404786c2809f05540278a67011e1ab2027c15501e2299c1ba83f502de011401980cb009d055603a804281e303c421b415380ea0512093c12d16ea08940934145814204fe041868682730e6440e413189d21f22050c0730021024e04980a0803f114400f412987321102048c3d30121049627e84d2821b13fc0db41018226043207dc257042d00de08980368087044c02140838226020a07bc3d303ed032605184908183140c10940ab87a60f02046c503106901062378010807308dc099400b982a262c0054011811a00e400880bf0081023601c8bcb002100e60558039011a0f7c0088237152201d43338a7314de09440de873f0e821cc417f8736811b05f401cc0390022) (ReplayFast.packedGroup 6 0x9400d801108da006404283db0012006c008838107a6096404586dc8033010400d801108da002400d801107020f4c0258019010a0f6c004801b00220e0400f84010b7e101418f8b9c8033002400d8011070200643864025803e0074004801b00220e04394401d8082005c1e9801b002211b4042801d00362cec01280610052200a030c025003a028c004801b002205ec13681370492041c4518b8908e601ec029816118550096042801d00362cec13183db002200240128803068a1b24193840106c626b426084bd0fda16fc03f807d08ea260c5ab80e1010a006c04840258012006c008801d003201840bd826d010a0f6c20085bf071e06ea00ec06d003a095c04283db003e022c428401d80360044004801f003a0064411401d810a006c0088009063e007c00d881b0fe60cf41a3401983a628b200bc0350c0a006c008846d002e006c00880090702185400d8011001211bc1e98085003a0a1412583db020e10045c785bf037a049c328401780360044540865a80130064004801f011a005a004c009003e00dc00b4009803e005c0218075011e024c004833f0512190c00482ab07a600943e44093803e005c0218075011e005c1ce80090036190c15583bb0b96160422687c8802f002400b869d010b006c00880a1067d005e00b801b02a60024049806d010a17fa049c0090126010434e4093811e006c0a9800907a6041c1fa835d003e027c48f80930f9200a43f04093803e141a047c0090125021600486970496007c351825907a60f7400d8399137211b4346402987ba09640454009801202140808019001200a40518085003e0c040214085810a007c01b8008810b02141ee801b001222d42df85cb080a16045f7844d104100a600480b1003200a400f8009011b044c0218075016900a600f8009008601d400f8009010a098400d8507117217ec2c0844d0cb50026004801781561a1a004c08507ba002402086ad08d60292004c0290d0e028c0048015010a006c008808f0b9616040468016811f006c1b9401787a6005c0a64029811e00d400c80710032023c01a801b015a06140148096815b007c234408f8032006c0a9808f08da006c0148604811f02141ee80ad010a0f74047824b044219d2056c0410c02076c30340a9803e10ba042c0850146006405480ad022602d6134832c815b02b405480b1803e00da056c0850152007c1d08851003e006c1a283bb0b9616041768822810b021400f80a90086006403a8070810b007c054804300ea007c05483ed003e198412a83d3010902ae57680188153007c05480410d8502a600d8145003202a42368029001902a600d8145009d02161258084814b076c3604019806a0062042c01b08550066042846b00310216042801b027d02160368019803202143934087868a020a042c087068a006400d80a9067e004405583dd014a1b8433d83d3116a0bdc2e086ef0ab61b84127867b14b6021437640ab803602a419f8011010e0d1400c801f0dd61a0c1d0824f077617042e5855b0b02035438a8a5b010a1c1a054c087068a0a4a052c3d3002d0236125841a810f007c5cc80190c2e183c00d861914fe17e42cc8087067e004445a85fc810f006400f8b990c2e183c00d80870c31006604680190fc1020e00d8b168033006404180a5011a0f4c00d834504c60f7c1b1808b00360cfc00883df072a0f2c1d08a0114b61efa00cc0a50106023400c804107a60dd41a2826307be006c5798c1f0116052c34b8a5f08de078a052c08d0127007c3f1408d8106006c61985370bf2260c2df83df011a22d400f82fa811b006c0088373067d020e321801d011a19d419f801f08ee027c31a81c30105023600e867500360f7c043ca7f04e217e2041c1e311f5007600f86768033007404380090036020c046826300321a6c0088a810fb60f7c3e383d3011500660048051003602942df898316ae006413183d506c601f403f89ad15e6109c27383df026a12f409680e106fa28ac18a8091800604a2046c01b07be007c3ee87e90fce0f5458285bf13062bc43e18a5b07be007c07d87d10117092c0464087801230cc4c185bf00360834043898106e62112043c01b041a007c424808b05e10076004867100360f7c09a801f0122192432386410032139c1318b0507aa0d8c57989ad0b7e12f42608475130604b45ab80e501c20df45158317010e147c28285cd052e0072048c0090ce2006c12f80910126023c1e980a9167602ac1cc8124815708c432940a9803e006c1cc8ab501ce296c32a409387be007c049866f03b619b2049c3df07aa024c24d86268127007c218867904960302048c01b0106007c30486070936180a047c01f0cc2197c32c849b0c7901b600d846d0021007e01a801e80270f4c00d8012803f007c00d806d0022025a036c46d003f013c00f801b072601b2027c3f5009d02261ca865a8083006c020406d88de0a32033c01b1169002600d800900ba004200fc067003e07545064067841e006c1fa838b0832007a027c01b0715007e033811f0036007c041846f041e013a00fc20f00360fd408f801f0cce041c1ae809d079622f200fc01b08de004400f40358036054a00fc01b079605e200dc01f09fa140c01a801b1045007e0368501003e006c01a84ac80db007c00d8850806b01b401a801b008611bc00f81f4806b))) (q (q (ReplayFast.packedGroup 6 0x4c272405780ae004e11b801314d2015202bc05700b7099c145405788a2114c1478c0f03c5015652d810a807f00fc3b3403b888600ec1f382be80a729a400b404f848a03645fb404d928e005a025c4df0819012619b8766808f0c440238766805b081c3b34027861a00b43b34023825e1d9a00ec2910ecd001615b84130009003e00b800f154629a411780010029001615c8005000e2982007c097002e0d54206801d002e0d54011800f09be136425b8bf103be076413c846508da0aea00fc0d901ae1d5200ec04d09be005c025801d1546277200ec04b002e0d5400784b703b211ac02683b1053a2a8c343841102e2028c024846515b6046c00e89a5144200b400f875b0ede1da401386d4809b012c53a80168097119400b8ac5089e025c1da80b28093046400b403d879e1022007c0170952103425384ab001d007e4068717003e20b2007c04909520ec427184d9001e273c235829d0ece00f410f81ff0ea501262548411076227ac27184d909020ed42368473037a003c20a89cf08d60a740a48687009200b402c8023007a087c02b8005000e06040f98249051e09e2024c1bd0ed21d143b78735020606fc3fa8a5f0eb5011e023804b009201344484037806e02bc3fd400b8146002a026c04b059a227a025c04700920b8c165889280930b9c17283f8808f09044b782e905a625c2021c2f90bd101064938871022e231a01ec525025600b601684471682259a01bc0af01ae1c7201ac3b5002d00b6223802d05b60b0c449402d91120b3c4ad4029881a005a013cb970a66142c29585310b4203641f18361073615041eb836b070604742608291052a271200dc00100350096012882f10f500964a082df05a624fa00fc39b045a30c200dca690ce1006606c80dd0e09004e52e801680230c14571400b80020144004c3af1542005a001c00100a20dbc000805108c22d0c0658c2b056a303a000c0031532002c009801700220ed4206834b053e00f453d800306ea00245628bd913b212cc25784a91766032c087805b018a0ddc0888055025e00041bc8049115a23044688a291225004e236800b802e0ed4206832f0016004c001804713b2043c5df81e902d9004e00b83b514da29e40268c0f0662009a005c017076a10341978017076a08d4536800b000609b402381e9158d002e53c806f000e002a008c3b3005900261368ac508ca12140b1844f099a01ac0598053088a0edc6064003800600f400b4003800600243a5801900070044001827b14f6064400940198012004400180190e4a2c34298846d0a960024553873c8023000c0088643004a29ec3f1827b16de2d8c3f04011800609ec00b8011003613ac1f0801f038a2dbc014834f119a02741c280bd116d00a62f0810d06662334205401f802209ec30b834f119a2dbc086401b8006005c008827b0036071453d8b6f069e233404e8309048a22da00dca7b0c31004613d801b00222dbc1a788cd021a19d200dc27b010207145b78b24802309ec0088a7b00d100464f3867680070044001801b003e08bc012c0090e95007e1188a5903220924128822f001211ac236823109ce006405f877302ca1cf43b583d70672017a00dc1e700050066004867280070044001846b00ee0a240f284eb013a027c0988089116d000e008801909d6000c236807900c6004e23283b5158a113c0598012800700241f084e70e22205c32e87cd026a098c040836107ae2f64236805b0f36093c0e0817314a6062c0f781ed0a9215344c185550a3a168c0a381a5062a0dc4072847b000500660088017019606445b784eb0cb60ed41a78a6d119a004c04e8395046a002c0378289026222da009ca5917050046008823114b20644124826b03ce08bc009401780121de2009c0090f0100464118a7b103e002600f8011008611ac01a801b002200241ee8013014e1132004c0370022004c11680170082002402e824b003e010c00d802500320bac00d8b310051010600f872f055a186201bc013002208b400f801b00a20f6c45a85cb0b0208ec31481d10f0500a600f801b01fa195200cc01f07dd005e00d801107be0ef4009c013002e040400840178032007c00880430226005c1cb839d077200a423c81ad09960abc4ee83908053007c00880870085005e00980170022007c021803500e1005e36c80190ef6006c00b8263003e00440218009068a0eec2df8983127206b41e9813d0ea5006601a86248027007c008804308d6004c00c80a300520cfc00883a10022005c3cb8821049e0f7403385c30a56171428685c10a96123400d81cf09462dc4252842108ea0f4c3f7825d045207ac0a1864501ee036c06980e28053004c00b8011003608643f7401d89c6087a009c0190146004400f8043001200740098051004b054404a8105099e118c2718afb0355007600c801f0022010c08980a3001209b400b80cd13ba07c400e8051099e116c111401d8da6006c1e9819c8033007c00880ed0085005e008801f006e005c054801f0022020c02140178022007c021846b003e005c01a8272802f007c008804300ea005c008801f0cc2195411480190ce2065c0ad86188033004400d839d01ba0eec1d185c2802f00d400f8a5b0cc10046008846b0039004600880170146025c00c401d80221a2400c801b0566005a00cc0170146013a008c017003a) (ReplayFast.packedGroup 5 0x13c01f8506805b01dc043807f00ba235a012c02f000e012c2d385cf096d002e0148007808a02e40378007011e01e40128ba100150096003807900de02e40228067004a01fc02f8908800f01140038065082600f40168075056d00b60038065082602e40378063008a1154016400780a6011403780b9000e2e8426f800a800f0f4403780b9008a01a401683870572001c1b2406f80de011414f407790c2217c03b8862804b00940334081838e1872012c9250102242a008c04b005200442198053002a0dfc51982fd0015004604d8025012208dc008846f012d026e151800a812f012c5b94025896a00a200bc025002d01b60368016807700ec00b40138026005a023c047002d00ae0158016807b00f400b40218042005a04ac3bf002d024e5d7801681232a1400b408f87ce005a03cc407002d01d61d4801680e70fa400b407187d6005a037c34d002d01a620480168067005c05c840c806300c4019889b00ee2282019c07f00f225ea018c96b111601744b140238762005a006c30f0045002e019886d122601a44844003814600c40078003002e002c197840d1536138c145400b8146005c0058003001900c600b828f09c6028c0058003081a0cbc00640038146005c001868714ca064c037828f0062138c20483e700a22c441cd88c080c70d5400b404d80960a3a022c351002d00ce031808100e22412012c08f092a01d4012804b051e011415284e3009a103415b80b909c2008a012c81d01220d441a6808f092a01cc0258045017200cc15b802b004a07343d6409180ea277c047829f107a0124035408f801e2132025c00f00a6012a046c86700ee21ba045c08d011601e403b8880811b253c43f807f12a5022e43e805d12a1021e46d807911b101ae00e89068097005c0358113008a0cc405d80b705520afc025802680fb00d4343406b802e1a1c1da80bb0051019e437807d10d90186033806b1216018448a406b80ee01ac48240679222241c033891c80fb01f4433406390d2018c433400180020142032c065010d0226051842d0105021e19483188063027404d8031175d02164808871022a231a036c3b1054500fe01f885c8037006c48a892500c6242a00dc01b00da01f4482401b9226019c484400b8016006a041c7630c3e07243a1408185be1d9a03fc2e10ecd01f616e876680f70ce43b3407985b61d9a03bc2d90ecd01c6169876680db0b443b3406b859a1d9a034c2c90ecd019e163876680c70b143b3406185861d9a02fc2e90ecd01761738766802730bc009405781762f12012c767053a0092015c4070711004e02b802b0762004c023c30f008e0d241524013871a)) (q (ReplayFast.packedGroup 4 0x6445f40078016023c00a89dd000a001c1bf84d7001a011c0058b108033022400586750102020a009c00500d100460048686801b0a84002801a80130014004800d00660002006c23700260044004800c802708dc00c4011803a003c11b8a6f0266004c0088454803b00741798090803b10d400482bd007100660098132802f005c028400b800a002a006c4e514d60a8c0064007805200162718007000a0ca400380750055001e26f806d004600640138525005a001c03e401980da008c03a804300c1001e0458115011a21aa002c007007a008c03a8a6b003e00c40258045004601d401e85b3006a1a1c036803f003201c400240198116045410f80370032012400e88848033006440380d70e55007e0108031009601140118075007a00d4343806d005e29ac2d9821f006e0134012801e809b0054129807b00d5012e01185250079011603a804500462e8401e4031806200f2022c03d00da008c03a803f005a01e4002403f807a01d4021403d89be001c036802300c1001e0038023001e0d6a018c07500462e82017c02f006a01d401182a9057100be026803d005e01b426f8026803f022c016821f0062007c10186d0807b00d40118058805f00bc03a80350516296c134810a805f016c04a80750046024c0078007006a1a1c02c809f010a) (q (ReplayFast.packedGroup 1 0x1c4129800507362312001c0030003002c04780010016003c003803b0d0e0014047807100e60aa45b4810913f20ae404c802900ae0bd40da8041009e) (ReplayFast.packedGroup 0 0x4c0478017011e0004004807100aa000c52d80008007002c00180010022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17922 : (runProg 6 (evenMask 217) (s17922,get4 s17922 0) p17922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h62 h80 h84 h103 h106 h124 h126 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u17 := (R (R (R (R Z4281 u20 20) u39 39) u84 84) u103 103)
  have u81 := (R (R (R (R Z4282 u20 20) u39 39) u84 84) u103 103)
  have u33 := (R (R (R (R Z4283 u20 20) u39 39) u84 84) u103 103)
  have u97 := (R (R (R (R Z4284 u20 20) u39 39) u84 84) u103 103)
  have u78 := (R (R (R (R (R Z5080 u14 14) u20 20) u39 39) u84 84) u103 103)
  have u42 := (R (R (R (R (R Z5390 u20 20) u39 39) u84 84) u103 103) u106 106)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u122 := (R (R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126) u128 128)
  have u118 := (R (R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126) u128 128)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u54 := (R u118 Z2734 118)
  have u58 := (R u122 Z2946 122)
  have u121 := (R u126 (R u124 (R u122 Z2973 122) 124) 126)
  have u90 := (R u126 (R u124 (R u122 Z2985 122) 124) 126)
  have u26 := (R (R (R (R (R Z5344 u20 20) u39 39) u84 84) u90 90) u103 103)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have u82 := (R (R (R (R (R Z933 u66 66) u81 81) u84 84) u90 90) u114 114)
  have good : Claims4 f s17922 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5681 u39 39) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1369,(R Z2459 u16 16),Z4740⟩,⟨⟨Z308,Z6833,Z308,Z308⟩,(R Z1629 u16 16),Z2817,Z4933⟩,⟨⟨Z555,(R (R Z7440 u16 16) u80 80),Z555,Z555⟩,Z1861,Z3274,(R (R Z5250 u39 39) u103 103)⟩,⟨(R Z1091 u81 81),Z2210,Z3619,(R (R Z5411 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5728 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1411,(R u49 Z2576 49),(R (R Z4789 u20 20) u84 84)⟩,⟨⟨(R Z352 u103 103),Z6872,(R Z352 u103 103),(R Z352 u103 103)⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2859,Z4975⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R (R Z7466 u16 16) u80 80),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,(R Z1945 u54 54),Z3385,Z5284⟩,⟨Z1167,(R u42 Z2255 42),Z3708,Z5464⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5792 u39 39) u103 103),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u29 Z1483 29),(R u113 Z2616 113),Z4817⟩,⟨⟨Z406,(R (R Z7298 u16 16) u80 80),Z406,Z406⟩,Z1818,Z3016,(R (R Z5032 u39 39) u103 103)⟩,⟨⟨(R Z746 u16 16),Z7645,(R Z746 u16 16),(R Z746 u16 16)⟩,Z2047,Z3498,(R (R Z5326 u20 20) u84 84)⟩,⟨Z1204,(R u45 Z2302 45),Z3759,Z5526⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z6771,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,(R u29 Z1568 29),(R u113 Z2719 113),Z4858⟩,⟨⟨Z525,(R (R (R (R Z7410 u16 16) u80 80) u82 82) u128 128),Z525,Z525⟩,Z1834,(R u124 (R u122 Z3093 122) 124),Z5208⟩,⟨⟨Z979,Z7742,Z979,Z979⟩,(R u45 (R u42 Z2084 42) 45),Z3569,(R (R Z5367 u20 20) u84 84)⟩,⟨(R Z1248 u84 84),(R u45 Z2394 45),Z3826,(R (R Z5562 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5697,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1381,(R (R (R Z2484 u80 80) u110 110) u128 128),Z4750⟩,⟨⟨Z328,Z6842,Z328,Z328⟩,(R (R Z1653 u80 80) u94 94),Z2828,(R (R Z4948 u20 20) u84 84)⟩,⟨⟨Z560,(R (R Z7446 u16 16) u80 80),Z560,Z560⟩,Z1865,Z3325,Z5258⟩,⟨(R Z1117 u54 54),Z2220,Z3642,Z5427⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5749,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u26 Z1416 26),(R u49 Z2587 49),(R (R Z4798 u20 20) u84 84)⟩,⟨⟨Z363,(R (R Z7070 u16 16) u80 80),Z363,Z363⟩,(R (R Z1787 u33 33) u39 39),(R u118 Z2869 118),Z5002⟩,⟨⟨Z599,(R (R Z7472 u16 16) u80 80),Z599,Z599⟩,(R u70 Z1954 70),Z3433,(R (R Z5291 u39 39) u103 103)⟩,⟨Z1180,(R u124 Z2274 124),Z3715,Z5475⟩⟩,⟨⟨⟨(R Z167 u20 20),Z5813,(R Z167 u20 20),(R Z167 u20 20)⟩,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R Z2652 u20 20) u60 60),Z4825⟩,⟨⟨(R u65 Z446 65),(R (R Z7305 u16 16) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1822,(R u124 Z3032 124),Z5047⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z7672 u128 128),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,Z2067,Z3527,(R (R Z5334 u20 20) u84 84)⟩,⟨Z1211,(R u45 Z2310 45),Z3763,(R (R Z5534 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6784 u16 16) u80 80),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u93 Z1582 93),(R u126 (R u118 Z2769 118) 126),Z4867⟩,⟨⟨Z536,(R (R Z7419 u16 16) u80 80),Z536,Z536⟩,Z1838,(R u45 (R u29 Z3125 29) 45),Z5218⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R Z7753 u128 128),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,(R (R u42 Z2157 42) u58 58),Z3578,(R (R Z5376 u20 20) u84 84)⟩,⟨(R Z1253 u84 84),(R u109 Z2411 109),Z3861,Z5583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5716,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1393,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z4772⟩,⟨⟨Z334,Z6849,Z334,Z334⟩,(R u42 Z1723 42),(R Z2837 u103 103),(R (R Z4958 u39 39) u103 103)⟩,⟨⟨Z564,(R (R Z7453 u16 16) u80 80),Z564,Z564⟩,Z1869,Z3351,Z5263⟩,⟨(R u118 (R u70 Z1131 70) 118),Z2239,Z3649,Z5448⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5760,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1445,(R u113 Z2602 113),Z4803⟩,⟨⟨(R u70 Z382 70),(R (R Z7080 u16 16) u80 80),(R u70 Z382 70),(R u70 Z382 70)⟩,Z1800,(R u118 Z2879 118),Z5008⟩,⟨⟨Z611,(R (R (R Z7478 u16 16) u80 80) u128 128),Z611,Z611⟩,(R u118 (R u70 Z1969 70) 118),Z3462,(R (R Z5313 u20 20) u84 84)⟩,⟨Z1193,(R u124 Z2285 124),Z3729,(R (R Z5487 u39 39) u103 103)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R (R Z5834 u39 39) u103 103),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,Z1553,(R u124 Z2662 124),(R (R Z4841 u39 39) u103 103)⟩,⟨⟨Z513,Z7336,Z513,Z513⟩,Z1826,Z3044,(R (R Z5196 u20 20) u84 84)⟩,⟨⟨(R Z776 u77 77),Z7691,(R Z776 u77 77),(R Z776 u77 77)⟩,Z2074,Z3533,(R (R Z5354 u20 20) u84 84)⟩,⟨Z1221,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3783,Z5541⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z6789 u16 16) u80 80),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,(R u93 Z1592 93),(R u118 (R Z2783 u114 114) 118),(R (R Z4877 u39 39) u103 103)⟩,⟨⟨Z543,(R (R Z7424 u16 16) u80 80),Z543,Z543⟩,Z1849,Z3235,Z5225⟩,⟨⟨Z1042,Z7770,Z1042,Z1042⟩,(R (R u42 (R Z2161 u10 10) 42) u58 58),Z3591,(R (R Z5384 u20 20) u84 84)⟩,⟨(R u93 Z1292 93),(R u109 Z2424 109),Z3880,Z5657⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5721,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1407,(R u49 Z2526 49),Z4783⟩,⟨⟨(R Z348 u103 103),Z6857,(R Z348 u103 103),(R Z348 u103 103)⟩,(R u42 Z1732 42),Z2847,Z4969⟩,⟨⟨Z575,(R (R Z7459 u16 16) u80 80),Z575,Z575⟩,(R (R Z1920 u97 97) u103 103),Z3357,Z5276⟩,⟨Z1155,(R u42 Z2243 42),Z3677,Z5458⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5775,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1460 u84 84) u90 90),(R u113 Z2612 113),Z4812⟩,⟨⟨(R u70 Z392 70),Z7116,(R u70 Z392 70),(R u70 Z392 70)⟩,(R (R Z1813 u97 97) u103 103),(R u49 Z2913 49),(R (R Z5021 u39 39) u103 103)⟩,⟨⟨Z724,Z7567,Z724,Z724⟩,Z2043,Z3467,(R (R (R (R Z5319 u20 20) u39 39) u84 84) u103 103)⟩,⟨Z1199,(R Z2290 u106 106),Z3739,Z5521⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),(R Z6651 u128 128),(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,(R u29 Z1557 29),(R Z2705 u54 54),Z4850⟩,⟨⟨Z519,Z7356,Z519,Z519⟩,Z1830,(R u124 (R u122 Z3081 122) 124),(R (R (R (R Z5200 u20 20) u39 39) u84 84) u103 103)⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z7734,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,(R Z2078 u103 103),Z3563,(R (R Z5362 u20 20) u84 84)⟩,⟨Z1237,Z2382,Z3800,Z5553⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z6820,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,Z1604,Z2802,Z4900⟩,⟨⟨Z547,(R (R Z7428 u16 16) u80 80),Z547,Z547⟩,Z1853,(R (R Z3260 u125 125) u128 128),Z5231⟩,⟨⟨(R Z1065 u17 17),(R Z7802 u128 128),(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z2198,Z3614,(R (R (R (R Z5392 u20 20) u39 39) u84 84) u103 103)⟩,⟨(R (R u26 (R Z1330 u10 10) 26) u58 58),Z2452,Z3885,(R (R Z5672 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5683 u39 39) u103 103),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1370,(R Z2460 u16 16),Z4742⟩,⟨⟨Z314,Z6839,Z314,Z314⟩,(R Z1630 u16 16),Z2818,Z4936⟩,⟨⟨Z556,(R (R Z7442 u16 16) u80 80),Z556,Z556⟩,Z1862,Z3284,Z5252⟩,⟨Z1095,Z2211,Z3620,(R (R Z5414 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5731 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1412,(R u49 Z2578 49),(R (R Z4790 u20 20) u84 84)⟩,⟨⟨Z353,(R Z6873 u128 128),Z353,Z353⟩,(R (R (R (R Z1762 u66 66) u97 97) u106 106) u114 114),(R Z2864 u54 54),Z4978⟩,⟨⟨(R u74 Z593 74),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u74 Z593 74),(R u74 Z593 74)⟩,(R (R Z1947 u6 6) u54 54),Z3388,(R (R Z5286 u39 39) u103 103)⟩,⟨Z1169,(R u42 Z2257 42),Z3710,(R (R Z5465 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5795 u39 39) u103 103),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u93 Z1489 93),(R u113 Z2617 113),(R (R Z4818 u39 39) u103 103)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z7299 u16 16) u80 80),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1819,Z3018,(R (R Z5035 u39 39) u103 103)⟩,⟨⟨(R Z747 u16 16),Z7653,(R Z747 u16 16),(R Z747 u16 16)⟩,Z2048,Z3505,(R (R Z5329 u20 20) u84 84)⟩,⟨Z1205,(R u45 Z2303 45),Z3760,Z5531⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z6773,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,(R u29 Z1569 29),(R u113 Z2720 113),Z4859⟩,⟨⟨Z529,(R (R Z7411 u16 16) u80 80),Z529,Z529⟩,Z1835,(R u124 (R u122 Z3094 122) 124),Z5213⟩,⟨⟨Z980,Z7746,Z980,Z980⟩,(R u109 Z2122 109),Z3570,(R (R Z5369 u20 20) u84 84)⟩,⟨(R Z1250 u84 84),(R u45 Z2395 45),Z3829,(R (R Z5565 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z5704,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1383,(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R Z4768 u20 20) u84 84)⟩,⟨⟨Z329,Z6846,Z329,Z329⟩,(R (R (R Z1655 u80 80) u94 94) u128 128),Z2831,(R (R Z4951 u20 20) u84 84)⟩,⟨⟨Z561,(R (R Z7447 u16 16) u80 80),Z561,Z561⟩,Z1866,Z3333,Z5259⟩,⟨(R (R Z1119 u6 6) u54 54),Z2224,Z3644,Z5443⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5753 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1419,(R u49 Z2588 49),Z4799⟩,⟨⟨Z372,(R (R Z7074 u16 16) u80 80),Z372,Z372⟩,(R (R Z1788 u33 33) u39 39),(R u118 Z2870 118),Z5003⟩,⟨⟨Z600,(R (R (R Z7473 u16 16) u80 80) u128 128),Z600,Z600⟩,(R u118 (R u70 Z1960 70) 118),Z3434,Z5299⟩,⟨Z1181,(R u124 Z2276 124),Z3716,Z5480⟩⟩,⟨⟨⟨Z172,(R (R Z5823 u39 39) u103 103),Z172,Z172⟩,(R u29 (R u26 Z1501 26) 29),(R (R Z2653 u20 20) u60 60),Z4838⟩,⟨⟨(R u78 (R u74 Z486 74) 78),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,Z1823,(R u124 Z3033 124),Z5053⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z7684 u128 128),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,Z2070,Z3528,(R (R Z5335 u20 20) u84 84)⟩,⟨Z1215,(R u45 Z2312 45),Z3764,Z5536⟩⟩,⟨⟨⟨(R u78 (R u70 Z275 70) 78),(R (R Z6785 u16 16) u80 80),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,(R u93 Z1583 93),(R u126 (R u118 Z2774 118) 126),(R (R Z4868 u39 39) u103 103)⟩,⟨⟨Z539,(R (R Z7421 u16 16) u80 80),Z539,Z539⟩,Z1845,Z3211,Z5221⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z7757,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R u42 (R Z2158 u10 10) 42),Z3579,(R (R Z5377 u20 20) u84 84)⟩,⟨(R u29 (R u26 Z1255 26) 29),(R u109 Z2412 109),Z3866,Z5653⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z5717 u39 39) u103 103),Z88,Z88⟩,Z1394,(R u113 Z2511 113),Z4773⟩,⟨⟨Z340,Z6850,Z340,Z340⟩,(R u42 Z1729 42),(R Z2838 u103 103),Z4962⟩,⟨⟨Z565,(R (R Z7454 u16 16) u80 80),Z565,Z565⟩,Z1870,Z3352,Z5264⟩,⟨(R u118 (R u70 Z1137 70) 118),Z2240,Z3651,Z5453⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5762 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u124 Z1446 124),(R u113 Z2603 113),Z4804⟩,⟨⟨(R u70 Z383 70),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u70 Z383 70),(R u70 Z383 70)⟩,Z1801,(R u118 Z2882 118),Z5011⟩,⟨⟨(R Z616 u80 80),(R (R Z7484 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,Z2030,Z3463,(R (R Z5316 u20 20) u84 84)⟩,⟨Z1195,Z2286,Z3733,Z5495⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5859,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u29 Z1554 29),(R u124 Z2671 124),Z4845⟩,⟨⟨Z515,Z7341,Z515,Z515⟩,Z1827,Z3045,(R (R Z5197 u20 20) u84 84)⟩,⟨⟨(R u26 Z900 26),Z7706,(R u26 Z900 26),(R u26 Z900 26)⟩,Z2075,Z3534,(R (R (R (R Z5355 u20 20) u39 39) u84 84) u103 103)⟩,⟨Z1229,(R u45 (R u42 Z2330 42) 45),Z3793,Z5545⟩⟩,⟨⟨⟨(R u78 (R u70 Z287 70) 78),(R (R Z6791 u16 16) u80 80),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,(R u93 Z1593 93),Z2787,(R (R Z4878 u39 39) u103 103)⟩,⟨⟨Z544,(R (R Z7425 u16 16) u80 80),Z544,Z544⟩,Z1850,Z3237,Z5226⟩,⟨⟨(R u29 Z1044 29),Z7776,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R u42 (R Z2162 u10 10) 42) u58 58),Z3595,(R (R Z5385 u20 20) u84 84)⟩,⟨(R (R (R Z1304 u81 81) u90 90) u121 121),(R Z2433 u103 103),Z3881,Z5662⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5724,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1408,(R u49 Z2532 49),(R (R Z4784 u20 20) u84 84)⟩,⟨⟨(R Z349 u103 103),Z6861,(R Z349 u103 103),(R Z349 u103 103)⟩,(R Z1735 u33 33),Z2848,Z4970⟩,⟨⟨Z585,(R (R Z7461 u16 16) u80 80),Z585,Z585⟩,Z1924,Z3359,(R (R Z5277 u39 39) u103 103)⟩,⟨Z1158,(R u42 Z2246 42),Z3679,Z5459⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5785,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 Z1468 29),(R u113 Z2613 113),Z4814⟩,⟨⟨(R u70 Z395 70),(R Z7117 u128 128),(R u70 Z395 70),(R u70 Z395 70)⟩,(R (R Z1814 u97 97) u103 103),Z2999,Z5025⟩,⟨⟨Z741,Z7576,Z741,Z741⟩,Z2044,Z3488,(R (R Z5321 u20 20) u84 84)⟩,⟨Z1200,(R u45 Z2297 45),Z3741,Z5522⟩⟩,⟨⟨⟨Z194,(R (R Z6733 u16 16) u80 80),Z194,Z194⟩,(R u29 Z1565 29),(R u118 (R u113 Z2708 113) 118),(R (R Z4851 u39 39) u103 103)⟩,⟨⟨Z520,Z7371,Z520,Z520⟩,Z1831,(R u124 (R u122 Z3082 122) 124),(R (R Z5202 u20 20) u84 84)⟩,⟨⟨Z936,Z7735,Z936,Z936⟩,(R Z2079 u103 103),Z3564,(R (R Z5363 u20 20) u84 84)⟩,⟨Z1241,(R u45 Z2383 45),Z3803,Z5555⟩⟩,⟨⟨⟨Z300,Z6822,Z300,Z300⟩,Z1606,Z2805,Z4923⟩,⟨⟨Z548,(R (R Z7430 u16 16) u80 80),Z548,Z548⟩,Z1854,(R (R Z3261 u125 125) u128 128),Z5234⟩,⟨⟨(R u93 Z1070 93),Z7806,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2199,Z3615,(R (R (R (R Z5393 u20 20) u39 39) u84 84) u103 103)⟩,⟨(R (R u26 (R Z1333 u10 10) 26) u58 58),Z2456,Z3886,Z5674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5686 u39 39) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1376,(R Z2461 u16 16),(R (R Z4743 u39 39) u103 103)⟩,⟨⟨Z317,Z6840,Z317,Z317⟩,(R Z1631 u16 16),Z2820,(R (R Z4942 u20 20) u84 84)⟩,⟨⟨Z557,(R (R Z7444 u16 16) u80 80),Z557,Z557⟩,Z1863,Z3319,Z5254⟩,⟨Z1096,Z2212,Z3632,(R (R Z5423 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5739,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1413,(R u49 Z2579 49),(R (R (R (R Z4791 u20 20) u39 39) u84 84) u103 103)⟩,⟨⟨Z359,Z7056,Z359,Z359⟩,(R (R (R (R Z1763 u66 66) u97 97) u106 106) u114 114),(R Z2866 u54 54),Z4993⟩,⟨⟨(R u74 Z594 74),(R (R Z7468 u16 16) u80 80),(R u74 Z594 74),(R u74 Z594 74)⟩,(R (R Z1948 u6 6) u54 54),Z3395,(R (R Z5287 u39 39) u103 103)⟩,⟨Z1172,Z2260,Z3712,Z5467⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5803,(R Z165 u20 20),(R Z165 u20 20)⟩,(R u93 Z1490 93),Z2626,Z4820⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z7300 u16 16) u80 80),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,Z1820,(R u124 Z3030 124),Z5043⟩,⟨⟨(R Z748 u16 16),Z7660,(R Z748 u16 16),(R Z748 u16 16)⟩,Z2050,Z3506,(R (R Z5330 u20 20) u84 84)⟩,⟨Z1209,(R u45 Z2306 45),Z3761,Z5532⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z6781 u16 16) u80 80),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,(R u93 Z1580 93),(R u126 (R u118 Z2762 118) 126),(R (R Z4860 u39 39) u103 103)⟩,⟨⟨Z530,(R (R Z7415 u16 16) u80 80),Z530,Z530⟩,Z1836,(R (R u124 Z3103 124) u128 128),(R (R Z5214 u39 39) u103 103)⟩,⟨⟨Z981,(R Z7747 u128 128),Z981,Z981⟩,(R (R (R Z2133 u97 97) u106 106) u121 121),Z3572,(R (R Z5373 u20 20) u84 84)⟩,⟨Z1251,(R u45 Z2398 45),Z3830,Z5573⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5708,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1389,(R (R (R Z2487 u80 80) u110 110) u128 128),Z4769⟩,⟨⟨Z331,(R Z6847 u128 128),Z331,Z331⟩,(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z2834 u103 103),Z4952⟩,⟨⟨Z562,(R (R Z7451 u16 16) u80 80),Z562,Z562⟩,Z1867,Z3335,(R (R Z5260 u39 39) u103 103)⟩,⟨(R u70 Z1124 70),Z2235,Z3645,Z5445⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5755,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u26 Z1425 26),(R u49 Z2590 49),Z4801⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R Z7075 u16 16) u80 80),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,(R Z1789 u33 33),Z2872,(R (R Z5004 u39 39) u103 103)⟩,⟨⟨(R u74 Z605 74),(R (R Z7475 u16 16) u80 80),(R u74 Z605 74),(R u74 Z605 74)⟩,(R u70 Z1963 70),Z3437,Z5302⟩,⟨Z1190,Z2277,Z3719,(R (R Z5482 u39 39) u103 103)⟩⟩,⟨⟨⟨Z176,(R (R Z5824 u39 39) u103 103),Z176,Z176⟩,(R u29 Z1502 29),(R (R Z2654 u20 20) u60 60),Z4839⟩,⟨⟨(R (R (R u74 (R Z509 u66 66) 74) u90 90) u106 106),Z7320,(R (R (R u74 (R Z509 u66 66) 74) u90 90) u106 106),(R (R (R u74 (R Z509 u66 66) 74) u90 90) u106 106)⟩,Z1824,(R u124 Z3034 124),(R (R Z5193 u20 20) u84 84)⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z7687 u128 128),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,Z2071,Z3530,(R (R Z5339 u20 20) u84 84)⟩,⟨Z1216,(R u109 Z2318 109),Z3767,Z5537⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z6786 u16 16) u80 80),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u93 Z1590 93),(R u126 (R u118 Z2775 118) 126),Z4872⟩,⟨⟨Z541,(R (R (R Z7422 u16 16) u80 80) u128 128),Z541,Z541⟩,Z1847,Z3216,Z5223⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R Z7758 u128 128),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,(R (R u42 (R Z2159 u10 10) 42) u58 58),Z3585,(R (R Z5378 u20 20) u84 84)⟩,⟨(R u29 (R u26 Z1260 26) 29),(R u109 Z2420 109),Z3868,Z5654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5719,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1396,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R Z4776 u39 39) u103 103)⟩,⟨⟨Z343,(R Z6855 u128 128),Z343,Z343⟩,(R u42 Z1730 42),Z2840,Z4967⟩,⟨⟨Z573,(R (R Z7455 u16 16) u80 80),Z573,Z573⟩,(R u45 Z1879 45),Z3353,Z5267⟩,⟨Z1148,Z2241,Z3672,Z5455⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5764 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u124 Z1449 124),(R u113 Z2604 113),(R (R Z4805 u39 39) u103 103)⟩,⟨⟨Z386,Z7095,Z386,Z386⟩,Z1811,Z2885,Z5017⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z7485 u16 16) u80 80) u128 128),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z2041,Z3464,(R (R Z5317 u20 20) u84 84)⟩,⟨Z1197,(R u124 Z2287 124),Z3735,Z5498⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z6341 u16 16) u80 80),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u29 Z1555 29),(R (R Z2677 u84 84) u114 114),Z4848⟩,⟨⟨Z517,(R Z7342 u128 128),Z517,Z517⟩,Z1828,(R Z3051 u121 121),(R (R Z5198 u20 20) u84 84)⟩,⟨⟨(R u26 Z901 26),(R Z7711 u128 128),(R u26 Z901 26),(R u26 Z901 26)⟩,Z2076,Z3536,(R (R Z5357 u20 20) u84 84)⟩,⟨Z1235,(R u45 Z2331 45),Z3794,Z5550⟩⟩,⟨⟨⟨(R u78 (R u70 Z288 70) 78),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,(R u93 Z1594 93),Z2789,(R (R Z4879 u39 39) u103 103)⟩,⟨⟨Z545,(R (R Z7426 u16 16) u80 80),Z545,Z545⟩,Z1851,(R (R Z3258 u125 125) u128 128),(R (R Z5227 u39 39) u103 103)⟩,⟨⟨(R u29 Z1050 29),(R Z7786 u128 128),(R u29 Z1050 29),(R u29 Z1050 29)⟩,Z2189,Z3596,(R (R Z5389 u20 20) u84 84)⟩,⟨(R u26 Z1309 26),Z2435,Z3882,(R (R Z5664 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z5726 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1409,(R (R Z2548 u54 54) u58 58),(R (R Z4785 u20 20) u84 84)⟩,⟨⟨(R Z350 u103 103),(R Z6862 u128 128),(R Z350 u103 103),(R Z350 u103 103)⟩,(R (R (R Z1759 u97 97) u106 106) u114 114),Z2850,(R (R Z4971 u39 39) u103 103)⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R (R Z7462 u16 16) u80 80),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,Z1925,Z3370,Z5279⟩,⟨Z1161,Z2249,Z3691,Z5460⟩⟩,⟨⟨⟨Z141,(R (R Z5790 u39 39) u103 103),Z141,Z141⟩,(R u29 Z1474 29),(R u113 Z2614 113),Z4815⟩,⟨⟨Z398,(R Z7151 u128 128),Z398,Z398⟩,(R Z1815 u97 97),Z3011,Z5028⟩,⟨⟨Z742,Z7641,Z742,Z742⟩,Z2045,Z3489,(R (R Z5322 u20 20) u84 84)⟩,⟨Z1201,(R u45 Z2298 45),Z3756,Z5523⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z6764 u16 16) u80 80),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u29 Z1566 29),(R u118 (R u113 Z2713 113) 118),Z4854⟩,⟨⟨Z522,(R (R (R Z7403 u16 16) u80 80) u82 82),Z522,Z522⟩,Z1832,(R u124 Z3087 124),(R (R Z5204 u20 20) u84 84)⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R Z7740 u128 128),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,(R Z2080 u103 103),Z3566,(R (R Z5364 u20 20) u84 84)⟩,⟨Z1242,(R u45 Z2385 45),Z3818,Z5558⟩⟩,⟨⟨⟨Z302,Z6829,Z302,Z302⟩,Z1624,(R Z2810 u39 39),Z4928⟩,⟨⟨Z550,(R (R Z7432 u16 16) u80 80),Z550,Z550⟩,Z1856,Z3272,Z5247⟩,⟨⟨(R u93 Z1082 93),(R Z7807 u128 128),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2205,Z3617,(R (R Z5404 u20 20) u84 84)⟩,⟨Z1360,(R Z2457 u16 16),Z4734,Z5676⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5694,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1380,Z2466,Z4747⟩,⟨⟨(R Z323 u39 39),Z6841,(R Z323 u39 39),(R Z323 u39 39)⟩,(R Z1632 u16 16),Z2822,(R (R (R (R Z4944 u20 20) u39 39) u84 84) u103 103)⟩,⟨⟨Z559,(R (R Z7445 u16 16) u80 80),Z559,Z559⟩,Z1864,Z3320,Z5257⟩,⟨Z1106,Z2217,Z3633,Z5425⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5742,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u26 Z1414 26),(R u49 Z2586 49),(R (R Z4795 u20 20) u84 84)⟩,⟨⟨Z360,(R (R Z7069 u16 16) u80 80),Z360,Z360⟩,Z1765,(R u118 Z2867 118),(R (R Z4994 u39 39) u103 103)⟩,⟨⟨(R u74 Z595 74),(R (R Z7470 u16 16) u80 80),(R u74 Z595 74),(R u74 Z595 74)⟩,(R (R Z1950 u6 6) u54 54),Z3422,(R (R Z5288 u39 39) u103 103)⟩,⟨Z1177,(R Z2267 u60 60),Z3713,(R (R Z5473 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5806,(R Z166 u20 20),(R Z166 u20 20)⟩,(R u93 Z1493 93),(R Z2651 u20 20),Z4822⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z7303 u16 16) u80 80),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,Z1821,(R u124 Z3031 124),Z5046⟩,⟨⟨Z750,Z7671,Z750,Z750⟩,(R Z2055 u39 39),Z3524,(R (R Z5331 u20 20) u84 84)⟩,⟨Z1210,(R u45 Z2308 45),Z3762,Z5533⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6783 u16 16) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 Z1581 93),(R u126 (R u118 Z2768 118) 126),Z4864⟩,⟨⟨Z531,(R (R Z7416 u16 16) u80 80),Z531,Z531⟩,Z1837,(R u45 (R u29 Z3121 29) 45),Z5216⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z7748,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,(R u42 Z2138 42),Z3575,(R (R (R (R Z5374 u20 20) u39 39) u84 84) u103 103)⟩,⟨(R Z1252 u84 84),(R u109 Z2409 109),Z3854,Z5576⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5709 u39 39) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1390,(R u49 Z2490 49),Z4770⟩,⟨⟨Z332,Z6848,Z332,Z332⟩,(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z2836 u103 103),Z4957⟩,⟨⟨Z563,(R (R (R Z7452 u16 16) u80 80) u128 128),Z563,Z563⟩,Z1868,Z3339,Z5262⟩,⟨(R u118 Z1125 118),Z2238,Z3647,(R (R Z5446 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5757,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1438 u20 20) u60 60),(R u49 Z2591 49),Z4802⟩,⟨⟨(R u70 Z380 70),(R (R Z7078 u16 16) u80 80),(R u70 Z380 70),(R u70 Z380 70)⟩,Z1799,(R u118 Z2878 118),Z5006⟩,⟨⟨(R u74 Z606 74),(R (R Z7477 u16 16) u80 80),(R u74 Z606 74),(R u74 Z606 74)⟩,(R u118 (R u70 Z1966 70) 118),Z3460,Z5309⟩,⟨Z1192,(R u124 Z2278 124),Z3722,(R (R Z5484 u39 39) u103 103)⟩⟩,⟨⟨⟨Z185,(R (R Z5827 u39 39) u103 103),Z185,Z185⟩,(R u29 (R u26 Z1505 26) 29),(R u124 Z2659 124),Z4840⟩,⟨⟨Z512,Z7332,Z512,Z512⟩,Z1825,(R u124 Z3035 124),(R (R Z5194 u20 20) u84 84)⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z7689,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,Z2073,Z3531,(R (R Z5353 u20 20) u84 84)⟩,⟨Z1217,(R u109 Z2319 109),Z3773,Z5538⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z6787 u16 16) u80 80),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,(R u93 Z1591 93),(R u126 (R u118 Z2780 118) 126),Z4875⟩,⟨⟨Z542,(R (R Z7423 u16 16) u80 80),Z542,Z542⟩,Z1848,Z3234,Z5224⟩,⟨⟨(R Z988 u81 81),Z7769,(R Z988 u81 81),(R Z988 u81 81)⟩,(R (R u42 (R Z2160 u10 10) 42) u58 58),Z3589,(R (R Z5381 u20 20) u84 84)⟩,⟨(R u29 (R u26 Z1261 26) 29),(R u109 Z2421 109),Z3875,(R (R Z5655 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5720,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1400,(R u49 Z2525 49),Z4780⟩,⟨⟨Z347,Z6856,Z347,Z347⟩,Z1731,Z2846,Z4968⟩,⟨⟨Z574,(R (R Z7457 u16 16) u80 80),Z574,Z574⟩,(R u45 Z1880 45),Z3355,Z5268⟩,⟨Z1154,Z2242,Z3675,(R (R Z5456 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5767 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u124 Z1458 124),(R u113 Z2605 113),Z4809⟩,⟨⟨(R u70 Z391 70),Z7114,(R u70 Z391 70),(R u70 Z391 70)⟩,(R (R Z1812 u97 97) u103 103),(R Z2891 u128 128),Z5020⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z7488 u16 16) u80 80) u128 128),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,Z2042,Z3465,(R (R Z5318 u20 20) u84 84)⟩,⟨Z1198,(R u124 Z2288 124),Z3737,Z5505⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z6343 u16 16) u80 80),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R u29 Z1556 29),Z2681,Z4849⟩,⟨⟨Z518,Z7354,Z518,Z518⟩,Z1829,(R u124 (R u122 Z3080 122) 124),(R (R Z5199 u20 20) u84 84)⟩,⟨⟨Z902,Z7733,Z902,Z902⟩,(R Z2077 u103 103),Z3540,(R (R Z5358 u20 20) u84 84)⟩,⟨Z1236,(R u45 (R u42 Z2334 42) 45),Z3799,(R (R Z5551 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u78 (R u70 Z293 70) 78),Z6819,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,(R u93 Z1595 93),Z2796,(R (R Z4882 u39 39) u103 103)⟩,⟨⟨Z546,(R (R Z7427 u16 16) u80 80),Z546,Z546⟩,Z1852,(R (R Z3259 u125 125) u128 128),Z5229⟩,⟨⟨(R u29 Z1051 29),Z7797,(R u29 Z1051 29),(R u29 Z1051 29)⟩,Z2197,Z3613,(R (R (R (R Z5391 u20 20) u39 39) u84 84) u103 103)⟩,⟨(R u26 (R Z1328 u10 10) 26),Z2443,Z3883,Z5666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z5727 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1410,Z2575,(R (R Z4788 u20 20) u84 84)⟩,⟨⟨(R Z351 u103 103),Z6863,(R Z351 u103 103),(R Z351 u103 103)⟩,(R (R (R Z1760 u66 66) u97 97) u106 106),Z2857,Z4973⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R (R Z7464 u16 16) u80 80),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,Z1935,Z3384,Z5281⟩,⟨Z1164,(R u42 Z2253 42),Z3707,Z5463⟩⟩,⟨⟨⟨Z159,(R (R Z5791 u39 39) u103 103),Z159,Z159⟩,(R u29 Z1477 29),(R u113 Z2615 113),Z4816⟩,⟨⟨(R Z404 u80 80),(R (R Z7295 u16 16) u80 80),(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1817 u97 97) u103 103),Z3012,(R (R Z5030 u39 39) u103 103)⟩,⟨⟨(R Z745 u16 16),Z7643,(R Z745 u16 16),(R Z745 u16 16)⟩,Z2046,Z3495,(R (R Z5323 u20 20) u84 84)⟩,⟨Z1203,(R u45 Z2299 45),Z3758,(R (R Z5524 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z218 u6 6),Z6769,(R Z218 u6 6),(R Z218 u6 6)⟩,(R u29 Z1567 29),(R u118 (R u113 Z2714 113) 118),Z4855⟩,⟨⟨Z524,(R (R (R Z7409 u16 16) u80 80) u82 82),Z524,Z524⟩,Z1833,(R u124 (R u122 Z3092 122) 124),(R (R Z5207 u20 20) u84 84)⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z7741,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,Z2082,Z3568,(R (R (R (R Z5365 u20 20) u39 39) u84 84) u103 103)⟩,⟨Z1247,(R u45 Z2386 45),Z3823,(R (R Z5560 u39 39) u103 103)⟩⟩,⟨⟨⟨Z305,Z6831,Z305,Z305⟩,(R Z1627 u16 16),Z2815,(R (R Z4929 u39 39) u103 103)⟩,⟨⟨Z551,(R (R (R Z7433 u16 16) u80 80) u128 128),Z551,Z551⟩,Z1860,Z3273,Z5249⟩,⟨(R u93 Z1083 93),Z2209,Z3618,(R (R Z5407 u20 20) u84 84)⟩,⟨Z1368,(R Z2458 u16 16),Z4737,Z5679⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17922 ok17922)
